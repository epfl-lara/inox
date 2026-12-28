/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Drop
public import Inox.Steps.Arith
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Steps of the rule `fold`: identities of bit vectors, reals, and integers

The constructors of arithmetic make `a + 0`, `0 + a` and `a - 0` of bit vectors and `a * 1` and
`1 * a` into `a`, `a * 0` and `0 * a` into `0`, and `-0` into `0`, and `a + 0` and `0 + a` of reals
into `a` (`foldId`). Arithmetic of bit vectors takes the remainder of its result by the power of
two of their width, and arithmetic of reals makes its result a fraction in lowest terms, so the
value of `a` must already be so (`CanonBV`, `CanonR`): that of a variable that the facts say is of
the type, that of a literal that is, and, for bit vectors, that of arithmetic (`cbv`, `cr`).
`foldIdMore` also accepts `x - x = 0` (for typed/shaped bit vectors, reals, and integers),
`x - 0 = x` and `0 - x = -x` for integers, and `a / 1 = a` for integers and canonical bit vectors
(where `1` denotes `+1`, i.e. unsigned or width at least `2`).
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
  | .FractionLiteral _ _ | .Plus _ _ | .Minus _ _ | .Times _ _ | .Division _ _ => true
  | .UMinus a => cr Fs a
  | _ => false

def isBV (k : Int) : Expr → Bool
  | .BVLiteral _ _ x => x == k
  | _ => false

def isIntVal (k : Int) : Expr → Bool
  | .IntegerLiteral i => i == k
  | _ => false

/-- A bit-vector literal `1` whose signed/unsigned interpretation is `+1` (unsigned, or signed of
width at least `2`, since signed 1-bit `1` denotes `-1`). -/
def isBVDivOne : Expr → Bool
  | .BVLiteral s w 1 => !s || decide (2 ≤ w)
  | _ => false

/-- Expressions whose successful evaluations are bit vectors of signedness `s` and width `w`. -/
def bvOf (Fs : List Fact) (s : Bool) (w : Int) : Expr → Bool
  | .Variable x => Fs.any fun f => match f with
    | .typed y (.BVType s' w') => y == x && s' == s && w' == w
    | _ => false
  | .BVLiteral s' w' _ => s' == s && w' == w
  | .Plus a b | .Minus a b | .Times a b | .Division a b => bvOf Fs s w a || bvOf Fs s w b
  | .UMinus a => bvOf Fs s w a
  | _ => false

/-- Expressions whose successful evaluations are real values with positive denominator. -/
def realShaped (Fs : List Fact) : Expr → Bool
  | .Variable x => realTyped Fs x
  | .FractionLiteral _ _ => true
  | .Plus a b | .Minus a b | .Times a b | .Division a b => realShaped Fs a || realShaped Fs b
  | .UMinus a => realShaped Fs a
  | _ => false

def isRealZero : Expr → Bool
  | .FractionLiteral 0 1 => true
  | _ => false

def isRealOne : Expr → Bool
  | .FractionLiteral 1 1 => true
  | _ => false

/-- Extra bit-vector and real `fold` identities (Real `* 1`, `* 0`, `- 0`, `0 -`, `/ 1`, `- 0`,
and double negation `-(-x)` / BV `0 - x`). -/
def foldIdExt (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Minus a b =>
    (isRealZero b && cr Fs a && exprEq 1000 a t') ||
    (isRealZero a && cr Fs b && exprEq 1000 (.UMinus b) t') ||
    (isBV 0 a && exprEq 1000 (.UMinus b) t')
  | .Times a b =>
    (isRealOne b && cr Fs a && exprEq 1000 a t') ||
    (isRealOne a && cr Fs b && exprEq 1000 b t') ||
    (isRealZero b && exprEq 1000 b t') ||
    (isRealZero a && exprEq 1000 a t')
  | .Division a b =>
    isRealOne b && cr Fs a && exprEq 1000 a t'
  | .UMinus a =>
    (isRealZero a && exprEq 1000 a t') ||
    (match a with | .UMinus x => (cbv Fs x || cr Fs x) && exprEq 1000 x t' | _ => false)
  | _ => false

/-- Additional arithmetic identities for `fold`: `x - x = 0` (BV, Real, Int), Int `x - 0 = x`,
`0 - x = -x`, and `a / 1 = a` (Int, canonical BV). -/
def foldIdMore (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Minus a b =>
    (match t' with
      | .BVLiteral s w 0 => bvOf Fs s w a && exprEq 1000 a b
      | .FractionLiteral 0 1 => realShaped Fs a && exprEq 1000 a b
      | .IntegerLiteral 0 => Arith.intShaped Fs a && exprEq 1000 a b
      | _ => false) ||
    (isIntVal 0 b && exprEq 1000 a t') ||
    (isIntVal 0 a && exprEq 1000 (.UMinus b) t')
  | .Division a b =>
    (isIntVal 1 b && exprEq 1000 a t') ||
    (isBVDivOne b && cbv Fs a && exprEq 1000 a t')
  | _ => false

def foldIdCore (Fs : List Fact) (t t' : Expr) : Bool :=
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

/-- Whether `e` is a fraction literal `0/d` (`d ≠ 0`) denoting real zero. -/
def isRealZeroLit : Expr → Bool
  | .FractionLiteral n d => n == 0 && d != 0
  | _ => false

/-- Whether `e` is a fraction literal `n/d` (`n = d`, `d ≠ 0`) denoting real one. -/
def isRealOneLit : Expr → Bool
  | .FractionLiteral n d => n == d && d != 0
  | _ => false

/-- Real identities with unreduced zero (`0/d`, `d ≠ 0`) or one (`d/d`, `d ≠ 0`) fraction
literals. -/
def foldIdFrac (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Plus a b =>
    (isRealZeroLit b && cr Fs a && exprEq 1000 a t') ||
    (isRealZeroLit a && cr Fs b && exprEq 1000 b t')
  | .Minus a b =>
    (isRealZeroLit b && cr Fs a && exprEq 1000 a t') ||
    (isRealZeroLit a && cr Fs b && exprEq 1000 (.UMinus b) t')
  | .Times a b =>
    (isRealOneLit b && cr Fs a && exprEq 1000 a t') ||
    (isRealOneLit a && cr Fs b && exprEq 1000 b t') ||
    (isRealZeroLit b && exprEq 1000 (.FractionLiteral 0 1) t') ||
    (isRealZeroLit a && exprEq 1000 (.FractionLiteral 0 1) t')
  | .Division a b =>
    isRealOneLit b && cr Fs a && exprEq 1000 a t'
  | .UMinus a =>
    isRealZeroLit a && exprEq 1000 (.FractionLiteral 0 1) t'
  | _ => false

/-- `fold` of an identity of bit vectors, reals, or integers. -/
def foldId (Fs : List Fact) (t t' : Expr) : Bool :=
  foldIdCore Fs t t' || foldIdExt Fs t t' || foldIdMore Fs t t' || foldIdFrac Fs t t'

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

theorem real_one : real 1 1 = .Ok (.RealV 1 1) := by
  have hg : gcd (abs 1) (abs 1) = 1 := by
    rw [abs_nat]
    simpa using gcd_nat 1 1
  exact real_canon ⟨by omega, hg⟩

theorem real_zero_mul {d : Int} (hd : d ≠ 0) : real 0 d = .Ok (.RealV 0 1) := by
  have hg : gcd (abs 0) (abs d) = (d.natAbs : Int) := by
    rw [abs_nat, abs_nat, gcd_nat]; simp
  unfold real
  simp only [hd, ↓reduceDIte, hg]
  have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hs : (if d < 0 then (-1 : Int) else 1) * (d / (d.natAbs : Int)) = 1 := by
    by_cases hneg : d < 0
    · simp only [hneg, ↓reduceIte]
      have hdn : d = -(d.natAbs : Int) := by omega
      rw [hdn]; simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [Int.neg_ediv_of_dvd (Int.dvd_refl _), Int.ediv_self (by omega)]
      omega
    · simp only [hneg, ↓reduceIte]
      have hdn : d = (d.natAbs : Int) := by omega
      rw [hdn]; simp only [Int.natAbs_natCast]
      rw [Int.ediv_self (by omega), Int.one_mul]
  have hz : (0 : Int) / (d.natAbs : Int) = 0 := Int.zero_ediv _
  simp [hs, hz]

theorem real_self {d : Int} (hd : d ≠ 0) : real d d = .Ok (.RealV 1 1) := by
  have hg : gcd (abs d) (abs d) = (d.natAbs : Int) := by
    rw [abs_nat, gcd_nat]; simp
  unfold real
  simp only [hd, ↓reduceDIte, hg]
  have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hs : (if d < 0 then (-1 : Int) else 1) * (d / (d.natAbs : Int)) = 1 := by
    by_cases hneg : d < 0
    · simp only [hneg, ↓reduceIte]
      have hdn : d = -(d.natAbs : Int) := by omega
      rw [hdn]; simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [Int.neg_ediv_of_dvd (Int.dvd_refl _), Int.ediv_self (by omega)]
      omega
    · simp only [hneg, ↓reduceIte]
      have hdn : d = (d.natAbs : Int) := by omega
      rw [hdn]; simp only [Int.natAbs_natCast]
      rw [Int.ediv_self (by omega), Int.one_mul]
  simp [hs]

theorem real_isCanon {n d : Int} {v : Value} (h : real n d = .Ok v) : CanonR v := by
  unfold real at h
  split at h
  · cases h
  · next hd =>
    cases h
    simp only [CanonR]
    have hdpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    let gN := Nat.gcd n.natAbs d.natAbs
    have hgpos : 0 < gN := Nat.gcd_pos_of_pos_right n.natAbs hdpos
    have hg_eq : gcd (abs n) (abs d) = (gN : Int) := by
      rw [abs_nat, abs_nat, gcd_nat]
    have hpos_div : 0 < d.natAbs / gN :=
      Nat.div_pos (Nat.gcd_le_right _ hdpos) hgpos
    have hd_nat : (if _h : d < 0 then (0 : Int) - 1 else 1) * (d / (gN : Int)) =
        ((d.natAbs / gN : Nat) : Int) := by
      by_cases hneg : d < 0
      · simp only [hneg, ↓reduceDIte]
        have hdn : d = -(d.natAbs : Int) := by omega
        rw [hdn]; simp only [Int.natAbs_neg, Int.natAbs_natCast]
        rw [@Int.neg_ediv_of_dvd (d.natAbs : Int) (gN : Int)
          (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _))]
        have hneg1 : (0 : Int) - 1 = -1 := by omega
        rw [hneg1, Int.neg_mul, Int.one_mul, Int.neg_neg]
        rfl
      · simp only [hneg, ↓reduceDIte]
        have hdn : d = (d.natAbs : Int) := by omega
        rw [hdn]; simp only [Int.natAbs_natCast]; rw [Int.one_mul]; rfl
    have hn_nat : ((if _h : d < 0 then (0 : Int) - 1 else 1) * (n / (gN : Int))).natAbs =
        n.natAbs / gN := by
      have hn_abs : (n / (gN : Int)).natAbs = n.natAbs / gN := by
        by_cases hn : 0 ≤ n
        · have hnn : n = (n.natAbs : Int) := by omega
          rw [hnn]; simp only [Int.natAbs_natCast]; rfl
        · have hnn : n = -(n.natAbs : Int) := by omega
          rw [hnn]; simp only [Int.natAbs_neg, Int.natAbs_natCast]
          rw [@Int.neg_ediv_of_dvd (n.natAbs : Int) (gN : Int)
            (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)), Int.natAbs_neg]
          rfl
      by_cases hneg : d < 0
      · simp only [hneg, ↓reduceDIte]
        rw [show (0 - 1 : Int) * (n / (gN : Int)) = -(n / (gN : Int)) by omega,
          Int.natAbs_neg, hn_abs]
      · simp only [hneg, ↓reduceDIte, Int.one_mul, hn_abs]
    rw [hg_eq, hd_nat]
    refine ⟨by omega, ?_⟩
    rw [abs_nat, abs_nat, gcd_nat, hn_nat, Int.natAbs_natCast]
    exact_mod_cast Nat.gcd_div_gcd_div_gcd_of_pos_right hdpos

theorem bv_neg_neg {s : Bool} {w x : Int} (hx : 0 ≤ x ∧ x < pow2 w) :
    bv s w (0 - ((0 - x) % pow2 w)) = .BVV s w x := by
  have hp := pow2_pos w
  rw [bv, Int.sub_emod 0 ((0 - x) % pow2 w), Int.emod_emod, ← Int.sub_emod,
    show (0 : Int) - (0 - x) = x by omega, Int.emod_eq_of_lt hx.1 hx.2]

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem cbv_canon {Fs : List Fact} {fuel : Int} {env : Env}
    (hFs : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) {a : Expr} (ha : cbv Fs a = true) {v : Value}
    (hv : fevalA As noGraph O P fuel env a = .Ok v) : CanonBV v := by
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

private theorem cr_canon_aux {Fs : List Fact} {fuel : Int} {env : Env}
    (hFs : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) : ∀ (n : Nat) {a : Expr} {v : Value},
    sizeOf a ≤ n → cr Fs a = true → fevalA As noGraph O P fuel env a = .Ok v → CanonR v
  | 0, a, _, hn, _, _ => by cases a <;> simp at hn
  | n + 1, a, v, hn, ha, hv => by
    cases a with
    | Variable x =>
      simp only [cr] at ha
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
    | FractionLiteral _ _ =>
      simp only [fevalA] at hv; exact real_isCanon hv
    | Plus a b =>
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv
          dsimp only at hv
          unfold arith_plus at hv
          split at hv
          · split at hv <;> cases hv; trivial
          · split at hv
            · exact real_isCanon hv
            · cases hv
          · split at hv
            · split at hv <;> cases hv; trivial
            · cases hv
          · cases hv
    | Minus a b =>
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv
          dsimp only at hv
          unfold arith_minus at hv
          split at hv
          · split at hv <;> cases hv; trivial
          · split at hv
            · exact real_isCanon hv
            · cases hv
          · split at hv
            · split at hv <;> cases hv; trivial
            · cases hv
          · cases hv
    | Times a b =>
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv
          dsimp only at hv
          unfold arith_times at hv
          split at hv
          · split at hv <;> cases hv; trivial
          · split at hv
            · exact real_isCanon hv
            · cases hv
          · split at hv
            · split at hv <;> cases hv; trivial
            · cases hv
          · cases hv
    | Division a b =>
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv
          dsimp only at hv
          unfold arith_div at hv
          split at hv
          · split at hv
            · split at hv <;> cases hv; trivial
            · cases hv
          · split at hv
            · split at hv
              · cases hv
              · exact real_isCanon hv
            · cases hv
          · split at hv
            · split at hv
              · dsimp only at hv; split at hv <;> (try split at hv) <;> cases hv <;> trivial
              · cases hv
            · cases hv
          · cases hv
    | UMinus a =>
      simp only [cr] at ha
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        dsimp only at hv
        have hc := cr_canon_aux hFs n (by simp at hn; omega) ha hva
        unfold arith_neg at hv
        split at hv
        · cases hv; trivial
        · next n d =>
          cases hv
          simp only [CanonR] at hc ⊢
          refine ⟨hc.1, ?_⟩
          rw [abs_nat, abs_nat, show ((0 : Int) - n).natAbs = n.natAbs by omega]
          rw [abs_nat, abs_nat] at hc
          exact hc.2
        · cases hv; trivial
        · cases hv
    | _ => simp [cr] at ha

theorem cr_canon {Fs : List Fact} {fuel : Int} {env : Env}
    (hFs : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) : ∀ {a : Expr} {v : Value},
    cr Fs a = true → fevalA As noGraph O P fuel env a = .Ok v → CanonR v :=
  fun ha hv => cr_canon_aux hFs (sizeOf _) (Nat.le_refl _) ha hv

theorem cr_bv_canon {Fs : List Fact} {fuel : Int} {env : Env}
    (hFs : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) : ∀ {a : Expr} {v : Value},
    cr Fs a = true → fevalA As noGraph O P fuel env a = .Ok v → CanonBV v
  | a, v, ha, hv => by
    cases a with
    | Variable x =>
      simp only [cr] at ha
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
          trivial
      · cases hfx
    | FractionLiteral _ _ =>
      simp only [fevalA] at hv
      unfold real at hv
      split at hv <;> cases hv; trivial
    | Plus a b =>
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv; dsimp only at hv
          unfold arith_plus at hv
          split at hv <;> (try split at hv) <;> (try split at hv) <;> (try cases hv) <;> first
            | trivial
            | exact bv_isCanon _ _ _
            | (unfold real at hv; split at hv <;> cases hv; trivial)
    | Minus a b =>
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv; dsimp only at hv
          unfold arith_minus at hv
          split at hv <;> (try split at hv) <;> (try split at hv) <;> (try cases hv) <;> first
            | trivial
            | exact bv_isCanon _ _ _
            | (unfold real at hv; split at hv <;> cases hv; trivial)
    | Times a b =>
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv; dsimp only at hv
          unfold arith_times at hv
          split at hv <;> (try split at hv) <;> (try split at hv) <;> (try cases hv) <;> first
            | trivial
            | exact bv_isCanon _ _ _
            | (unfold real at hv; split at hv <;> cases hv; trivial)
    | Division a b =>
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv; dsimp only at hv
          unfold arith_div at hv
          dsimp only at hv
          split at hv <;> (try split at hv) <;> (try split at hv) <;> (try split at hv) <;>
            (try split at hv) <;> (try cases hv) <;> first
            | trivial
            | exact bv_isCanon _ _ _
            | (unfold real at hv; split at hv <;> cases hv; trivial)
    | UMinus a =>
      simp only [cr] at ha
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv; dsimp only at hv
        unfold arith_neg at hv
        split at hv <;> cases hv <;> first | trivial | exact bv_isCanon _ _ _
    | _ => simp [cr] at ha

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

theorem isRealOne_eq {e : Expr} (h : isRealOne e = true) : e = .FractionLiteral 1 1 := by
  unfold isRealOne at h
  split at h
  · rfl
  · cases h

private theorem foldIdCore_refines {As : Asm} {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : foldIdCore Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v hFs hv
  unfold foldIdCore at h
  split at h
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((⟨⟨hb, ha⟩, he⟩ | ⟨⟨ha, hb⟩, he⟩) | ⟨⟨hb, ha⟩, he⟩) | ⟨⟨ha, hb⟩, he⟩
    · obtain ⟨s, w, rfl⟩ := isBV_eq hb
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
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
      cases hvb : fevalA As noGraph O P fuel env b with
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
      cases hva : fevalA As noGraph O P fuel env a with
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
      cases hvb : fevalA As noGraph O P fuel env b with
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
    cases hva : fevalA As noGraph O P fuel env a with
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
      cases hva : fevalA As noGraph O P fuel env a with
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
      cases hvb : fevalA As noGraph O P fuel env b with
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
      cases hva : fevalA As noGraph O P fuel env a with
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
      cases hvb : fevalA As noGraph O P fuel env b with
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

theorem foldIdExt_refines {As : Asm} {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : foldIdExt Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v hFs hv
  unfold foldIdExt at h
  split at h
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (⟨⟨hb, ha⟩, he⟩ | ⟨⟨ha, hb⟩, he⟩) | ⟨ha, he⟩
    · have hb' := isRealZero_eq hb; subst hb'
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA, real_zero] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        have hc := cr_canon hFs ha hva
        cases va with
        | RealV n d =>
          simp only [arith_minus, CanonR] at hv hc
          simp only [Int.mul_one, Int.zero_mul, Int.sub_zero] at hv
          rw [real_canon ⟨hc.1, hc.2⟩] at hv; cases hv; rfl
        | _ => simp only [arith_minus] at hv; cases hv
    · have ha' := isRealZero_eq ha; subst ha'
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA, real_zero] at hv ⊢
      cases hbv : fevalA As noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        have hc := cr_canon hFs hb hbv
        cases vb with
        | RealV n d =>
          simp only [arith_minus, arith_neg, CanonR] at hv hc ⊢
          have hcn : CanonR (.RealV (0 - n) d) := by
            refine ⟨hc.1, ?_⟩
            rw [abs_nat, abs_nat, show ((0 : Int) - n).natAbs = n.natAbs by omega]
            rw [abs_nat, abs_nat] at hc; exact hc.2
          simp only [Int.zero_mul, Int.one_mul, Int.mul_one] at hv
          rw [real_canon hcn] at hv; cases hv; rfl
        | _ => simp only [arith_minus] at hv; cases hv
    · obtain ⟨s, w, rfl⟩ := isBV_eq ha
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA] at hv ⊢
      cases hbv : fevalA As noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb with
        | BVV tb vb' y =>
          simp only [arith_minus, arith_neg] at hv ⊢
          split at hv <;> cases hv
          · next hs =>
            simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            simp
        | _ => simp only [arith_minus] at hv; cases hv
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((⟨⟨hb, ha⟩, he⟩ | ⟨⟨ha, hb⟩, he⟩) | ⟨hb, he⟩) | ⟨ha, he⟩
    · have hb' := isRealOne_eq hb; subst hb'
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA, real_one] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        have hc := cr_canon hFs ha hva
        cases va with
        | RealV n d =>
          simp only [arith_times, CanonR] at hv hc
          simp only [Int.mul_one] at hv
          rw [real_canon ⟨hc.1, hc.2⟩] at hv; cases hv; rfl
        | _ => simp only [arith_times] at hv; cases hv
    · have ha' := isRealOne_eq ha; subst ha'
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA, real_one] at hv
      cases hbv : fevalA As noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        have hc := cr_canon hFs hb hbv
        cases vb with
        | RealV n d =>
          simp only [arith_times, CanonR] at hv hc
          simp only [Int.one_mul] at hv
          rw [real_canon ⟨hc.1, hc.2⟩] at hv; cases hv; rfl
        | _ => simp only [arith_times] at hv; cases hv
    · have hb' := isRealZero_eq hb; subst hb'
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA, real_zero] at hv ⊢
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases va with
        | RealV n d =>
          simp only [arith_times, Int.mul_zero, Int.mul_one] at hv
          by_cases hd : d = 0
          · simp only [real, hd, ↓reduceDIte] at hv; cases hv
          · rw [real_zero_mul hd] at hv; cases hv; rfl
        | _ => simp only [arith_times] at hv; cases hv
    · have ha' := isRealZero_eq ha; subst ha'
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA, real_zero] at hv ⊢
      cases hbv : fevalA As noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb with
        | RealV n d =>
          simp only [arith_times, Int.zero_mul, Int.one_mul] at hv
          by_cases hd : d = 0
          · simp only [real, hd, ↓reduceDIte] at hv; cases hv
          · rw [real_zero_mul hd] at hv; cases hv; rfl
        | _ => simp only [arith_times] at hv; cases hv
  · next a b =>
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hb, ha⟩, he⟩
    have hb' := isRealOne_eq hb; subst hb'
    rw [← exprEq_eq _ _ _ he]
    simp only [fevalA, real_one] at hv
    cases hva : fevalA As noGraph O P fuel env a with
    | Stuck => rw [hva] at hv; cases hv
    | OutOfFuel => rw [hva] at hv; cases hv
    | Ok va =>
      rw [hva] at hv
      have hc := cr_canon hFs ha hva
      cases va with
      | RealV n d =>
        simp only [arith_div, CanonR] at hv hc
        simp only [show (1 : Int) ≠ 0 by decide, ↓reduceDIte, Int.mul_one] at hv
        rw [real_canon ⟨hc.1, hc.2⟩] at hv; cases hv; rfl
      | _ => simp only [arith_div] at hv; cases hv
  · next a =>
    rcases Bool.or_eq_true_iff.mp h with h0 | hnn
    · simp only [Bool.and_eq_true] at h0
      have ha' := isRealZero_eq h0.1; subst ha'
      rw [← exprEq_eq _ _ _ h0.2]
      simp only [fevalA, real_zero, arith_neg, Int.sub_zero] at hv ⊢
      exact hv
    · split at hnn
      · next x =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hnn
        rw [← exprEq_eq _ _ _ hnn.2]
        simp only [fevalA] at hv
        cases hxv : fevalA As noGraph O P fuel env x with
        | Stuck => rw [hxv] at hv; cases hv
        | OutOfFuel => rw [hxv] at hv; cases hv
        | Ok vx =>
          rw [hxv] at hv
          rcases hnn.1 with hbv | hcr
          · have hcx := cbv_canon hFs hbv hxv
            cases vx with
            | IntV i =>
              simp only [arith_neg] at hv
              cases hv; have h0 : (0 : Int) - (0 - i) = i := by omega
              rw [h0]
            | RealV n d =>
              simp only [arith_neg] at hv
              cases hv; have h0 : (0 : Int) - (0 - n) = n := by omega
              rw [h0]
            | BVV s w ix =>
              simp only [CanonBV] at hcx
              simp only [bv, arith_neg] at hv
              cases hv
              rw [← bv_neg_neg hcx, bv]
            | _ => simp only [arith_neg] at hv; cases hv
          · have hcx := cr_bv_canon hFs hcr hxv
            cases vx with
            | IntV i =>
              simp only [arith_neg] at hv
              cases hv; have h0 : (0 : Int) - (0 - i) = i := by omega
              rw [h0]
            | RealV n d =>
              simp only [arith_neg] at hv
              cases hv; have h0 : (0 : Int) - (0 - n) = n := by omega
              rw [h0]
            | BVV s w ix =>
              simp only [CanonBV] at hcx
              simp only [bv, arith_neg] at hv
              cases hv
              rw [← bv_neg_neg hcx, bv]
            | _ => simp only [arith_neg] at hv; cases hv
      · cases hnn
  · cases h

theorem isIntVal_eq {k : Int} {e : Expr} (h : isIntVal k e = true) : e = .IntegerLiteral k := by
  unfold isIntVal at h
  split at h
  · next i => simp at h; subst h; rfl
  · cases h

theorem isBVDivOne_eq {e : Expr} (h : isBVDivOne e = true) :
    ∃ s w, (!s || decide (2 ≤ w)) = true ∧ e = .BVLiteral s w 1 := by
  unfold isBVDivOne at h
  split at h
  · next s w => exact ⟨s, w, h, rfl⟩
  · cases h

theorem tdiv_one (i : Int) : tdiv i 1 = i := by
  unfold tdiv
  split <;> omega

theorem bv_int_one {s : Bool} {w : Int} (h : (!s || decide (2 ≤ w)) = true) :
    bv_int s w 1 = 1 := by
  unfold bv_int
  by_cases hs : s = true
  · subst hs
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
    simp only [↓reduceDIte, twos]
    have hw : (1 : Nat) ≤ (w - 1).toNat := by omega
    have h1 : (2 : Nat) ^ 1 ≤ 2 ^ (w - 1).toNat := Nat.pow_le_pow_right (by omega) hw
    have hp : (2 : Int) ≤ pow2 (w - 1) := by
      rw [pow2_toNat (w - 1).toNat (w - 1) rfl (by omega)]
      simpa [Int.natCast_pow] using Int.ofNat_le.mpr h1
    have hn : ¬ pow2 (w - 1) ≤ 1 := by omega
    simp [hn]
  · simp [hs]

theorem bv_bv_int {s : Bool} {w x : Int} (hx : 0 ≤ x ∧ x < pow2 w) :
    bv s w (bv_int s w x) = .BVV s w x := by
  unfold bv_int
  by_cases hs : s = true
  · subst hs
    simp only [↓reduceDIte, twos]
    split
    · rw [bv, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod,
        Int.emod_eq_of_lt hx.1 hx.2]
    · exact bv_canon hx
  · simp only [hs]
    exact bv_canon hx

theorem real_ok_shape {n d : Int} {v : Value} (h : real n d = .Ok v) :
    ∃ a b, v = .RealV a b ∧ 0 < b := by
  have hc := real_isCanon h
  unfold real at h
  split at h
  · cases h
  · cases h; exact ⟨_, _, rfl, hc.1⟩

private theorem arith_div_bv_left {s : Bool} {w x : Int} {vb v : Value}
    (h : arith_div (.BVV s w x) vb = .Ok v) : ∃ z, v = .BVV s w z := by
  cases vb with
  | BVV t u y =>
    simp only [arith_div] at h
    split at h
    · split at h
      · split at h <;> (cases h; exact ⟨_, rfl⟩)
      · cases h; exact ⟨_, rfl⟩
    · cases h
  | _ => simp [arith_div] at h

private theorem arith_div_bv_right {s : Bool} {w y : Int} {va v : Value}
    (h : arith_div va (.BVV s w y) = .Ok v) : ∃ z, v = .BVV s w z := by
  cases va with
  | BVV t u x =>
    simp only [arith_div] at h
    split at h
    · next hs =>
      simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      split at h
      · split at h <;> (cases h; exact ⟨_, rfl⟩)
      · cases h; exact ⟨_, rfl⟩
    · cases h
  | _ => simp [arith_div] at h

theorem bvOf_bv {As : Asm} {O : Oracle} {P : Program} {Fs : List Fact} {fuel : Int} {env : Env}
    (hFs : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) {s : Bool} {w : Int} :
    ∀ {a : Expr} {v : Value}, bvOf Fs s w a = true →
      fevalA As noGraph O P fuel env a = .Ok v → ∃ x : Int, v = .BVV s w x
  | a, _, ha, hv => by
    cases a with
    | Variable x =>
      simp only [bvOf] at ha
      obtain ⟨f, hf, hfx⟩ := List.any_eq_true.mp ha
      split at hfx
      · next y s' w' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hfx
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hfx
        obtain ⟨w'', hl, ho⟩ := hFs _ hf
        simp only [fevalA] at hv
        rw [hl] at hv
        cases hv
        cases ho with
        | bv _ => exact ⟨_, rfl⟩
      · cases hfx
    | BVLiteral s' w' _ =>
      simp only [bvOf, Bool.and_eq_true, beq_iff_eq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, rfl⟩
    | Plus a b =>
      simp only [bvOf, Bool.or_eq_true] at ha
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv
          rcases ha with ha | ha
          · obtain ⟨_, rfl⟩ := bvOf_bv hFs ha hva
            cases vb with
            | BVV t u yb =>
              simp only [arith_plus] at hv
              split at hv
              · cases hv; exact ⟨_, rfl⟩
              · cases hv
            | _ => simp [arith_plus] at hv
          · obtain ⟨_, rfl⟩ := bvOf_bv hFs ha hvb
            cases va with
            | BVV t u ya =>
              simp only [arith_plus] at hv
              split at hv
              · next hs =>
                simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                cases hv; exact ⟨_, rfl⟩
              · cases hv
            | _ => simp [arith_plus] at hv
    | Minus a b =>
      simp only [bvOf, Bool.or_eq_true] at ha
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv
          rcases ha with ha | ha
          · obtain ⟨_, rfl⟩ := bvOf_bv hFs ha hva
            cases vb with
            | BVV t u yb =>
              simp only [arith_minus] at hv
              split at hv
              · cases hv; exact ⟨_, rfl⟩
              · cases hv
            | _ => simp [arith_minus] at hv
          · obtain ⟨_, rfl⟩ := bvOf_bv hFs ha hvb
            cases va with
            | BVV t u ya =>
              simp only [arith_minus] at hv
              split at hv
              · next hs =>
                simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                cases hv; exact ⟨_, rfl⟩
              · cases hv
            | _ => simp [arith_minus] at hv
    | Times a b =>
      simp only [bvOf, Bool.or_eq_true] at ha
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv
          rcases ha with ha | ha
          · obtain ⟨_, rfl⟩ := bvOf_bv hFs ha hva
            cases vb with
            | BVV t u yb =>
              simp only [arith_times] at hv
              split at hv
              · cases hv; exact ⟨_, rfl⟩
              · cases hv
            | _ => simp [arith_times] at hv
          · obtain ⟨_, rfl⟩ := bvOf_bv hFs ha hvb
            cases va with
            | BVV t u ya =>
              simp only [arith_times] at hv
              split at hv
              · next hs =>
                simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                cases hv; exact ⟨_, rfl⟩
              · cases hv
            | _ => simp [arith_times] at hv
    | Division a b =>
      simp only [bvOf, Bool.or_eq_true] at ha
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv
          rcases ha with ha | ha
          · obtain ⟨_, rfl⟩ := bvOf_bv hFs ha hva
            exact arith_div_bv_left hv
          · obtain ⟨_, rfl⟩ := bvOf_bv hFs ha hvb
            exact arith_div_bv_right hv
    | UMinus a =>
      simp only [bvOf] at ha
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        obtain ⟨_, rfl⟩ := bvOf_bv hFs ha hva
        simp only [arith_neg, Result.Ok.injEq] at hv
        cases hv; exact ⟨_, rfl⟩
    | _ => simp [bvOf] at ha

theorem realShaped_real {As : Asm} {O : Oracle} {P : Program} {Fs : List Fact} {fuel : Int}
    {env : Env} (hFs : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) :
    ∀ {a : Expr} {v : Value}, realShaped Fs a = true →
      fevalA As noGraph O P fuel env a = .Ok v → ∃ n d : Int, v = .RealV n d ∧ 0 < d
  | a, _, ha, hv => by
    cases a with
    | Variable x =>
      simp only [realShaped] at ha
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
          exact ⟨q.num, q.den, rfl, by exact_mod_cast q.den_pos⟩
      · cases hfx
    | FractionLiteral _ _ =>
      simp only [fevalA] at hv
      exact real_ok_shape hv
    | Plus a b =>
      simp only [realShaped, Bool.or_eq_true] at ha
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv
          rcases ha with ha | ha
          · obtain ⟨_, _, rfl, -⟩ := realShaped_real hFs ha hva
            cases vb with
            | RealV _ _ => simp only [arith_plus] at hv; exact real_ok_shape hv
            | _ => simp [arith_plus] at hv
          · obtain ⟨_, _, rfl, -⟩ := realShaped_real hFs ha hvb
            cases va with
            | RealV _ _ => simp only [arith_plus] at hv; exact real_ok_shape hv
            | _ => simp [arith_plus] at hv
    | Minus a b =>
      simp only [realShaped, Bool.or_eq_true] at ha
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv
          rcases ha with ha | ha
          · obtain ⟨_, _, rfl, -⟩ := realShaped_real hFs ha hva
            cases vb with
            | RealV _ _ => simp only [arith_minus] at hv; exact real_ok_shape hv
            | _ => simp [arith_minus] at hv
          · obtain ⟨_, _, rfl, -⟩ := realShaped_real hFs ha hvb
            cases va with
            | RealV _ _ => simp only [arith_minus] at hv; exact real_ok_shape hv
            | _ => simp [arith_minus] at hv
    | Times a b =>
      simp only [realShaped, Bool.or_eq_true] at ha
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv
          rcases ha with ha | ha
          · obtain ⟨_, _, rfl, -⟩ := realShaped_real hFs ha hva
            cases vb with
            | RealV _ _ => simp only [arith_times] at hv; exact real_ok_shape hv
            | _ => simp [arith_times] at hv
          · obtain ⟨_, _, rfl, -⟩ := realShaped_real hFs ha hvb
            cases va with
            | RealV _ _ => simp only [arith_times] at hv; exact real_ok_shape hv
            | _ => simp [arith_times] at hv
    | Division a b =>
      simp only [realShaped, Bool.or_eq_true] at ha
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases hvb : fevalA As noGraph O P fuel env b with
        | Stuck => rw [hvb] at hv; cases hv
        | OutOfFuel => rw [hvb] at hv; cases hv
        | Ok vb =>
          rw [hvb] at hv
          rcases ha with ha | ha
          · obtain ⟨_, _, rfl, -⟩ := realShaped_real hFs ha hva
            cases vb with
            | RealV _ _ =>
              simp only [arith_div] at hv
              split at hv
              · cases hv
              · exact real_ok_shape hv
            | _ => simp [arith_div] at hv
          · obtain ⟨_, _, rfl, -⟩ := realShaped_real hFs ha hvb
            cases va with
            | RealV _ _ =>
              simp only [arith_div] at hv
              split at hv
              · cases hv
              · exact real_ok_shape hv
            | _ => simp [arith_div] at hv
    | UMinus a =>
      simp only [realShaped] at ha
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        obtain ⟨n, d, rfl, hd⟩ := realShaped_real hFs ha hva
        simp only [arith_neg, Result.Ok.injEq] at hv
        subst hv
        exact ⟨0 - n, d, rfl, hd⟩
    | _ => simp [realShaped] at ha

theorem foldIdMore_refines {As : Asm} {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : foldIdMore Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v hFs hv
  unfold foldIdMore at h
  split at h
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (hm | ⟨hb, he⟩) | ⟨ha, he⟩
    · split at hm
      · next s w =>
        simp only [Bool.and_eq_true] at hm
        have hab := exprEq_eq _ _ _ hm.2; subst hab
        simp only [fevalA] at hv ⊢
        cases hva : fevalA As noGraph O P fuel env a with
        | Stuck => rw [hva] at hv; cases hv
        | OutOfFuel => rw [hva] at hv; cases hv
        | Ok va =>
          rw [hva] at hv
          obtain ⟨_, rfl⟩ := bvOf_bv hFs hm.1 hva
          simp [arith_minus, bv, same_bv] at hv
          cases hv; rfl
      · simp only [Bool.and_eq_true] at hm
        have hab := exprEq_eq _ _ _ hm.2; subst hab
        simp only [fevalA] at hv ⊢
        cases hva : fevalA As noGraph O P fuel env a with
        | Stuck => rw [hva] at hv; cases hv
        | OutOfFuel => rw [hva] at hv; cases hv
        | Ok va =>
          rw [hva] at hv
          obtain ⟨_, d, rfl, hd⟩ := realShaped_real hFs hm.1 hva
          simp only [arith_minus, Int.sub_self] at hv
          rw [real_zero_mul (Int.mul_ne_zero (by omega) (by omega))] at hv
          cases hv
          exact real_zero
      · simp only [Bool.and_eq_true] at hm
        have hab := exprEq_eq _ _ _ hm.2; subst hab
        simp only [fevalA] at hv ⊢
        cases hva : fevalA As noGraph O P fuel env a with
        | Stuck => rw [hva] at hv; cases hv
        | OutOfFuel => rw [hva] at hv; cases hv
        | Ok va =>
          rw [hva] at hv
          obtain ⟨_, rfl⟩ := Arith.intShaped_int hFs hm.1 hva
          simp [arith_minus] at hv
          cases hv; rfl
      · cases hm
    · have hb' := isIntVal_eq hb; subst hb'
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases va <;> simp [arith_minus] at hv
        cases hv; rfl
    · have ha' := isIntVal_eq ha; subst ha'
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA] at hv ⊢
      cases hbv : fevalA As noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb <;> simp [arith_minus, arith_neg] at hv ⊢
        exact hv
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hb, he⟩ | ⟨⟨hb, ha⟩, he⟩
    · have hb' := isIntVal_eq hb; subst hb'
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        cases va <;> simp [arith_div] at hv
        cases hv; rfl
    · obtain ⟨s, w, hsw, rfl⟩ := isBVDivOne_eq hb
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA] at hv
      cases hva : fevalA As noGraph O P fuel env a with
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
      | Ok va =>
        rw [hva] at hv
        have hc := cbv_canon hFs ha hva
        cases va with
        | BVV t u x =>
          simp only [arith_div] at hv
          split at hv
          · next hs =>
            simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            simp only [CanonBV] at hc
            rw [bv_int_one hsw] at hv
            simp only [show (1 : Int) ≠ 0 by decide, ↓reduceDIte, tdiv_one, bv_bv_int hc] at hv
            cases hv; rfl
          · cases hv
        | _ => simp [arith_div] at hv
  · cases h

private theorem eq1000_refl (e : Expr) : exprEq 1000 e e = true := Inox.exprBeq_refl e

theorem isRealZeroLit_eq {e : Expr} (h : isRealZeroLit e = true) :
    ∃ d, e = .FractionLiteral 0 d ∧ real 0 d = .Ok (.RealV 0 1) := by
  unfold isRealZeroLit at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨rfl, hd⟩ := h
    exact ⟨_, rfl, real_zero_mul hd⟩
  · cases h

theorem isRealOneLit_eq {e : Expr} (h : isRealOneLit e = true) :
    ∃ d, e = .FractionLiteral d d ∧ real d d = .Ok (.RealV 1 1) := by
  unfold isRealOneLit at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨rfl, hd⟩ := h
    exact ⟨_, rfl, real_self hd⟩
  · cases h

theorem foldIdFrac_refines {As : Asm} {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : foldIdFrac Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v hFs hv
  have h0r : ∀ d, real 0 d = .Ok (.RealV 0 1) → real 0 d = real 0 1 := fun d hd => by
    rw [hd, real_zero]
  have h1r : ∀ d, real d d = .Ok (.RealV 1 1) → real d d = real 1 1 := fun d hd => by
    rw [hd, real_one]
  unfold foldIdFrac at h
  split at h
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨hb, ha⟩, he⟩ | ⟨⟨ha, hb⟩, he⟩
    · obtain ⟨d, rfl, hd⟩ := isRealZeroLit_eq hb
      have hv' : fevalA As noGraph O P fuel env (.Plus a (.FractionLiteral 0 1)) = .Ok v := by
        simp only [fevalA] at hv ⊢; rwa [← h0r d hd]
      exact foldIdCore_refines (t := .Plus a (.FractionLiteral 0 1))
        (by simp [foldIdCore, isRealZero, ha, he]) fuel env v hFs hv'
    · obtain ⟨d, rfl, hd⟩ := isRealZeroLit_eq ha
      have hv' : fevalA As noGraph O P fuel env (.Plus (.FractionLiteral 0 1) b) = .Ok v := by
        simp only [fevalA] at hv ⊢; rwa [← h0r d hd]
      exact foldIdCore_refines (t := .Plus (.FractionLiteral 0 1) b)
        (by simp [foldIdCore, isRealZero, hb, he]) fuel env v hFs hv'
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨hb, ha⟩, he⟩ | ⟨⟨ha, hb⟩, he⟩
    · obtain ⟨d, rfl, hd⟩ := isRealZeroLit_eq hb
      have hv' : fevalA As noGraph O P fuel env (.Minus a (.FractionLiteral 0 1)) = .Ok v := by
        simp only [fevalA] at hv ⊢; rwa [← h0r d hd]
      exact foldIdExt_refines (t := .Minus a (.FractionLiteral 0 1))
        (by simp [foldIdExt, isRealZero, ha, he]) fuel env v hFs hv'
    · obtain ⟨d, rfl, hd⟩ := isRealZeroLit_eq ha
      have hv' : fevalA As noGraph O P fuel env (.Minus (.FractionLiteral 0 1) b) = .Ok v := by
        simp only [fevalA] at hv ⊢; rwa [← h0r d hd]
      exact foldIdExt_refines (t := .Minus (.FractionLiteral 0 1) b)
        (by simp [foldIdExt, isRealZero, hb, he]) fuel env v hFs hv'
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((⟨⟨hb, ha⟩, he⟩ | ⟨⟨ha, hb⟩, he⟩) | ⟨hb, he⟩) | ⟨ha, he⟩
    · obtain ⟨d, rfl, hd⟩ := isRealOneLit_eq hb
      have hv' : fevalA As noGraph O P fuel env (.Times a (.FractionLiteral 1 1)) = .Ok v := by
        simp only [fevalA] at hv ⊢; rwa [← h1r d hd]
      exact foldIdExt_refines (t := .Times a (.FractionLiteral 1 1))
        (by simp [foldIdExt, isRealOne, ha, he]) fuel env v hFs hv'
    · obtain ⟨d, rfl, hd⟩ := isRealOneLit_eq ha
      have hv' : fevalA As noGraph O P fuel env (.Times (.FractionLiteral 1 1) b) = .Ok v := by
        simp only [fevalA] at hv ⊢; rwa [← h1r d hd]
      exact foldIdExt_refines (t := .Times (.FractionLiteral 1 1) b)
        (by simp [foldIdExt, isRealOne, hb, he]) fuel env v hFs hv'
    · obtain ⟨d, rfl, hd⟩ := isRealZeroLit_eq hb
      rw [← exprEq_eq _ _ _ he]
      have hv' : fevalA As noGraph O P fuel env (.Times a (.FractionLiteral 0 1)) = .Ok v := by
        simp only [fevalA] at hv ⊢; rwa [← h0r d hd]
      exact foldIdExt_refines (t := .Times a (.FractionLiteral 0 1)) (t' := .FractionLiteral 0 1)
        (by simp [foldIdExt, isRealZero, eq1000_refl]) fuel env v hFs hv'
    · obtain ⟨d, rfl, hd⟩ := isRealZeroLit_eq ha
      rw [← exprEq_eq _ _ _ he]
      have hv' : fevalA As noGraph O P fuel env (.Times (.FractionLiteral 0 1) b) = .Ok v := by
        simp only [fevalA] at hv ⊢; rwa [← h0r d hd]
      exact foldIdExt_refines (t := .Times (.FractionLiteral 0 1) b) (t' := .FractionLiteral 0 1)
        (by simp [foldIdExt, isRealZero, eq1000_refl]) fuel env v hFs hv'
  · next a b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hb, ha⟩, he⟩ := h
    obtain ⟨d, rfl, hd⟩ := isRealOneLit_eq hb
    have hv' : fevalA As noGraph O P fuel env (.Division a (.FractionLiteral 1 1)) = .Ok v := by
      simp only [fevalA] at hv ⊢; rwa [← h1r d hd]
    exact foldIdExt_refines (t := .Division a (.FractionLiteral 1 1))
      (by simp [foldIdExt, isRealOne, ha, he]) fuel env v hFs hv'
  · next a =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨ha, he⟩ := h
    obtain ⟨d, rfl, hd⟩ := isRealZeroLit_eq ha
    rw [← exprEq_eq _ _ _ he]
    have hv' : fevalA As noGraph O P fuel env (.UMinus (.FractionLiteral 0 1)) = .Ok v := by
      simp only [fevalA] at hv ⊢; rwa [← h0r d hd]
    exact foldIdExt_refines (t := .UMinus (.FractionLiteral 0 1)) (t' := .FractionLiteral 0 1)
      (by simp [foldIdExt, isRealZero, eq1000_refl]) fuel env v hFs hv'
  · cases h

theorem foldId_refines {As : Asm} {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : foldId Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  simp only [foldId, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact foldIdCore_refines h
  · exact foldIdExt_refines h
  · exact foldIdMore_refines h
  · exact foldIdFrac_refines h

end Inox.Steps.FoldId
