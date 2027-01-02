/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Eval
public import Inox.Lowered.ShapeSound
public import Inox.Lowered.EqKinds
public import Inox.Lowered.FpRange
public import Inox.Lowered.FpToInt
public import Inox.Lowered.FpCanon
public import Inox.FLocal
public import Inox.Lowered.CheckSound
public import Inox.Lowered.KnownEval
public import Inox.Lowered.Lets
public import Inox.Lowered.Total
public import Inox.Lowered.FoldSound
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

variable {Gs : Graph}

section Evaluation
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}

/-- The stored types of a map don't matter to what it is lowered to. -/
theorem vk_mmap_none {K : CMap} {A B : Option Ty} {k w : LK} {v v' : Value}
    (ht : tabAtB A k = false) (h : VK K C (.mmap A B k w) v v' CT) :
    VK K C (.mmap none none k w) v v' CT := by
  obtain ⟨u, r, h⟩ := vk_rep.mp h
  refine vk_rep.mpr ⟨u, r, ?_⟩
  have hn : tabAt A k = none := by simp [tabAt, ht]
  cases u <;> cases v' <;> first | exact h |
    exact ⟨K.keyTag_none _, (mapLooks_none rfl).mpr ((mapLooks_none hn).mp h.2)⟩

/-- A proposition is only of the kind of any value, or of the results of lemmas, where it has a
lowering. -/
theorem vk_prop_any {T : Id → List Ty → Option (Id × List LK)} {K : CMap} {k : LK}
    {p : Expr} {env : Env} {v' : Value} (h : Has T Cd k (.PropV p env))
    (hR : VK K C k (.PropV p env) v' CT) : k = .any ∨ k = .truth := by
  cases h with
  | any _ => exact .inl rfl
  | truth _ _ => exact .inr rfl
  | prim h => simp [IsPrim] at h
  | code _ => cases hR
  | fn _ => obtain ⟨_, _, h, _⟩ := hR; cases h

/-- A value that `v1` stands for is of the kind of `v1`, and relates to what `v1` relates to. -/
theorem sameV_back {K : CMap} {T : Id → List Ty → Option (Id × List LK)} {k : LK}
    {v v1 v' : Value} (h : SameV k v v1) (hk : Has T Cd k v1) (hR : VK K C k v1 v' CT) :
    Has T Cd k v ∧ VK K C k v v' CT := by
  rcases h with rfl | ⟨rfl, ⟨p, e, rfl⟩, p1, e1, rfl⟩
  · exact ⟨hk, hR⟩
  · refine ⟨.any _, ?_⟩
    cases vk_any.mp hR with
    | prim h => simp [IsPrim] at h
    | prop => exact vk_any.mpr (.prop _ _ _ _)
    | @kind k _ _ hk _ h => cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk <;> first
        | cases vk_data.mp h
        | exact (h : False).elim

/-- The truth of an operand of a proposition, which is a proposition or has a primitive value,
from what the lowering keeps of its value and of its truth. -/
theorem operand_truth {A : Asm} {a a' : Expr} {n : Nat} {Bf : Int} {env env' : Env}
    {K : CMap} {T : Id → List Ty → Option (Id × List LK)}
    (h1 : ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value), fevalA A Gs O Ps fuel env a = .Ok v →
      Has T Cd (propK a) v ∧ ∃ v' : Value, VK K C (propK a) v v' CT ∧
        ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) Bf) ∧
          ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' a' = .Ok v')
    (h2 : Inox.FMono.propForm a = true → ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool),
      ftruthA A Gs O Ps fuel env a = .Ok r →
        ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) Bf) ∧
          ∀ fuel' : Int, max fuel B' ≤ fuel' → ftruth G O P fuel' env' a' = .Ok r) :
    ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool), ftruthA A Gs O Ps fuel env a = .Ok r →
      ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) Bf) ∧
        ∀ fuel' : Int, max fuel B' ≤ fuel' → ftruth G O P fuel' env' a' = .Ok r := by
  intro fuel hfn r hr
  by_cases hf : Inox.FMono.propForm a = true
  · exact h2 hf fuel hfn r hr
  · have hf' : Inox.FMono.propForm a = false := by simpa using hf
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf'] at hr
    cases hv : fevalA A Gs O Ps fuel env a with
    | Ok v =>
      obtain ⟨hk, v', hR, B', bd, e⟩ := h1 fuel hfn v hv
      rw [hv] at hr
      simp only [propK, hf', Bool.false_eq_true, ite_false] at hk hR
      cases hk with
      | prim hp =>
      rw [hR.2] at e
      cases v <;> simp [Inox.FMono.leafT, IsPrim] at hr hp
      subst hr
      exact ⟨B', bd, fun f hf => Inox.FMono.ftruth_of_bool (e f hf)⟩
    | Stuck => rw [hv] at hr; cases hr
    | OutOfFuel => rw [hv] at hr; cases hr

/-- What `TypedRef` accepts is true where the refinement is and the typing symbol of the result holds of the
value `w` of the variable. -/
theorem typedRef_eval {f : Id} {θ : List Ty} {y : Id} {p q : Expr} {w : Value} {env : Env} {B : Int}
    (h : TypedRef S f θ y p q) (hty : ∀ t, S.rtyp f θ = some t → ∃ gt, G t = some gt ∧ gt [w] = .Ok (.BoolV true))
    (hy : ∀ f', feval G O P f' env (.Variable y) = .Ok w) (hB : 0 < B)
    (hp : ∀ f', B ≤ f' → feval G O P f' env p = .Ok (.BoolV true)) :
    ∀ f', B ≤ f' → feval G O P f' env q = .Ok (.BoolV true) := by
  rcases h with rfl | ⟨t, tps, ps, ht, rfl, h⟩
  · exact hp
  intro f' hf'
  obtain ⟨gt, hgt, hgtv⟩ := hty t ht
  have et : feval G O P f' env (.FunctionInvocation t tps [.Variable y]) = .Ok (.BoolV true) := by
    have hy' := hy f'
    simp only [fevalA, feval_listA] at hy' ⊢
    simp only [hy']
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
    exact hgtv
  have hps : feval_and G O P f' env ps = .Ok (.BoolV true) := by
    rcases h with rfl | rfl
    · simpa only [fevalA] using hp f' hf'
    · rw [feval_andA]
      simp only [feval_boolA, hp f' hf', dite_true]
      simp [feval_andA]
  simp only [fevalA]
  rw [feval_andA]
  simp only [feval_boolA, et, dite_true]
  exact hps

/-- A comparison of floating-point numbers evaluates its operands in order, then compares them. -/
theorem fevalA_cmp {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (c : FpCmp) (a b : Expr) :
    fevalA A G O P fuel env (c.expr a b) = (match fevalA A G O P fuel env a with
      | .Ok va => (match fevalA A G O P fuel env b with
        | .Ok vb => c.sem va vb
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel) := by
  cases c <;> simp only [FpCmp.expr, FpCmp.sem, fevalA] <;>
    cases fevalA A G O P fuel env a <;> (cases fevalA A G O P fuel env b) <;> rfl

/-- A test of a class of floating-point numbers evaluates its operand, then tests it. -/
theorem fevalA_cls {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (c : FPClass) (a : Expr) :
    fevalA A G O P fuel env (fpClassExpr c a) = (match fevalA A G O P fuel env a with
      | .Ok va => fp_class c va
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel) := by
  cases c <;> simp only [fpClassExpr, fevalA] <;> cases fevalA A G O P fuel env a <;> rfl

theorem fp_rel_bool {rel : FPRel} {a b v : Value} (h : fp_rel rel a b = .Ok v) :
    ∃ r, v = .BoolV r := by
  unfold fp_rel at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨_, rfl⟩) | cases h

theorem fpCmp_bool {c : FpCmp} {a b v : Value} (h : c.sem a b = .Ok v) : ∃ r, v = .BoolV r := by
  cases c <;> simp only [FpCmp.sem] at h <;> exact fp_rel_bool h

theorem fp_class_bool {c : FPClass} {a v : Value} (h : fp_class c a = .Ok v) :
    ∃ r, v = .BoolV r := by
  unfold fp_class at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨_, rfl⟩) | cases h

theorem feval_rmA_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {r : Expr} {m : RoundingMode} (h : feval_rmA A G O P fuel env r = .Ok m) :
    fevalA A G O P fuel env r = .Ok (.RoundingModeV m) := by
  rw [feval_rmA] at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h
  · cases h

theorem fp_binary_ok {op : FPOp} {m : RoundingMode} {a b v : Value}
    (h : fp_binary op m a b = .Ok v) :
    ∃ e s x y, a = .FPV e s x ∧ b = .FPV e s y ∧ v = .FPV e s (fp_op op m e s x y) := by
  unfold fp_binary at h
  split at h
  · split at h
    · split at h
      · next hes =>
        obtain ⟨rfl, rfl⟩ := hes
        cases h
        exact ⟨_, _, _, _, rfl, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem fevalA_un_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {u : FpU} {a : Expr} {v : Value} (h : fevalA A G O P fuel env (u.expr a) = .Ok v) :
    ∃ e s x, fevalA A G O P fuel env a = .Ok (.FPV e s x) ∧ v = .FPV e s (u.op e s x) := by
  cases u <;> simp only [FpU.expr, fevalA] at h <;> split at h <;> (try split at h) <;>
    first | (cases h; exact ⟨_, _, _, ‹_›, rfl⟩) | cases h

theorem fevalA_bin_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {o : FpB} {a b : Expr} {v : Value} (h : fevalA A G O P fuel env (o.expr a b) = .Ok v) :
    ∃ va vb, fevalA A G O P fuel env a = .Ok va ∧ fevalA A G O P fuel env b = .Ok vb ∧
      fp_binary o.op .RNE va vb = .Ok v := by
  cases o <;> simp only [FpB.expr, fevalA] at h <;> split at h <;> (try split at h) <;>
    first | exact ⟨_, _, ‹_›, ‹_›, h⟩ | cases h

theorem fevalA_run_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {u : FpRU} {r a : Expr} {v : Value} (h : fevalA A G O P fuel env (u.expr r a) = .Ok v) :
    ∃ m e s x, fevalA A G O P fuel env r = .Ok (.RoundingModeV m) ∧
      fevalA A G O P fuel env a = .Ok (.FPV e s x) ∧ v = .FPV e s (u.op m e s x) := by
  cases u <;> simp only [FpRU.expr, fevalA] at h <;> split at h <;> (try split at h) <;>
    (try split at h) <;>
    first | (cases h; exact ⟨_, _, _, _, feval_rmA_ok ‹_›, ‹_›, rfl⟩) | cases h

theorem fevalA_rbin_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {o : FpRB} {r a b : Expr} {v : Value} (h : fevalA A G O P fuel env (o.expr r a b) = .Ok v) :
    ∃ m va vb, fevalA A G O P fuel env r = .Ok (.RoundingModeV m) ∧
      fevalA A G O P fuel env a = .Ok va ∧ fevalA A G O P fuel env b = .Ok vb ∧
      fp_binary o.op m va vb = .Ok v := by
  cases o <;> simp only [FpRB.expr, fevalA] at h <;> split at h <;> (try split at h) <;>
    (try split at h) <;>
    first | exact ⟨_, _, _, feval_rmA_ok ‹_›, ‹_›, ‹_›, h⟩ | cases h

theorem fevalA_fma_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {r a b c : Expr} {v : Value} (h : fevalA A G O P fuel env (.FPFMA r a b c) = .Ok v) :
    ∃ m e s x y z, fevalA A G O P fuel env r = .Ok (.RoundingModeV m) ∧
      fevalA A G O P fuel env a = .Ok (.FPV e s x) ∧ fevalA A G O P fuel env b = .Ok (.FPV e s y) ∧
      fevalA A G O P fuel env c = .Ok (.FPV e s z) ∧ v = .FPV e s (fp_fma m e s x y z) := by
  simp only [fevalA] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i hes
       obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hes
       cases h
       exact ⟨_, _, _, _, _, _, feval_rmA_ok ‹_›, ‹_›, ‹_›, ‹_›, rfl⟩)

theorem fevalA_cast_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e s : Int} {r a : Expr} {v : Value} (h : fevalA A G O P fuel env (.FPCast e s r a) = .Ok v) :
    ∃ m va x, fevalA A G O P fuel env r = .Ok (.RoundingModeV m) ∧
      fevalA A G O P fuel env a = .Ok va ∧ fp_cast m e s va = .Ok x ∧ v = .FPV e s x := by
  simp only [fevalA] at h
  split at h <;> (try split at h) <;> (try split at h) <;>
    first | (cases h; exact ⟨_, _, _, feval_rmA_ok ‹_›, ‹_›, ‹_›, rfl⟩) | cases h

theorem fevalA_fromBits_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} {e s : Int} {a : Expr} {v : Value}
    (h : fevalA A G O P fuel env (.FPFromBinary e s a) = .Ok v) :
    ∃ sg x, fevalA A G O P fuel env a = .Ok (.BVV sg (e + s) x) ∧
      v = .FPV e s (fp_canonical e s x) := by
  simp only [fevalA] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i hw
       subst hw
       cases h
       exact ⟨_, _, ‹_›, rfl⟩)

theorem fevalA_toReal_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} {a : Expr} {v : Value} (h : fevalA A G O P fuel env (.FPToReal a) = .Ok v) :
    ∃ e s x, fevalA A G O P fuel env a = .Ok (.FPV e s x) ∧ fpToReal e s x = .Ok v := by
  simp only [fevalA] at h
  split at h
  · split at h
    · refine ⟨_, _, _, ‹_›, ?_⟩
      unfold fpToReal
      split at h
      · cases h
      · rw [ite_eq_right ‹_›]
        split
        rename_i n d heq
        rw [heq] at h
        exact h
    · cases h
  · cases h
  · cases h

section
open FpRange FpToInt

/-- The bounds of the saturation, converted to the format, are `+∞` or the upper bound, and `-∞`
or the lower bound. -/
theorem fpToBv_bounds {sg : Bool} {w e s : Int} (he : 1 ≤ e) (hs : 2 ≤ s) (hb1 : 1 ≤ fp_bias e)
    (hw : 1 ≤ w) :
    bv_int true (w + 2) (fpToBvHi sg w % pow2 (w + 2)) = fpToBvHi sg w ∧
    bv_int true (w + 2) (fpToBvLo sg w % pow2 (w + 2)) = fpToBvLo sg w ∧
    HiOk e s (fp_of_rat .RTP e s (.Rat (fpToBvHi sg w) 1)) (fpToBvHi sg w) ∧
    LoOk e s (fp_of_rat .RTN e s (.Rat (fpToBvLo sg w) 1)) (fpToBvLo sg w) ∧
    fpToBvLo sg w < fpToBvHi sg w := by
  have p1 := pow2_sub_one (n := w + 2) (by omega)
  have p2 := pow2_sub_one (n := w + 1) (by omega)
  have p3 := pow2_sub_one (n := w) (by omega)
  have q := pow2_pos (w - 1)
  simp only [show w + 2 - 1 = w + 1 by omega, show w + 1 - 1 = w by omega] at p1 p2
  have hP := pow2_pos (w + 2)
  unfold bv_int twos
  cases sg
  · simp only [fpToBvHi, fpToBvLo, Bool.false_eq_true, ite_false, dite_true]
    refine ⟨?_, ?_, hiOk_pow he hs hb1 (by omega), loOk_zero he hs, by omega⟩
    · rw [Int.emod_eq_of_lt (by omega) (by omega), show w + 2 - 1 = w + 1 by omega]
      rw [dite_eq_right (by omega)]
    · simp; intro h; have := pow2_pos (w + 2 - 1); omega
  · simp only [fpToBvHi, fpToBvLo, ite_true, dite_true]
    refine ⟨?_, ?_, hiOk_pow he hs hb1 (by omega), ?_, by omega⟩
    · rw [Int.emod_eq_of_lt (by omega) (by omega), show w + 2 - 1 = w + 1 by omega]
      rw [dite_eq_right (by omega)]
    · have : (0 - pow2 (w - 1)) % pow2 (w + 2) = pow2 (w + 2) - pow2 (w - 1) := by
        rw [show (0 : Int) - pow2 (w - 1) = (pow2 (w + 2) - pow2 (w - 1)) + (-1) * pow2 (w + 2) by omega,
          Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [this, show w + 2 - 1 = w + 1 by omega, dite_eq_left (by omega)]; omega
    · rw [show (0 : Int) - pow2 (w - 1) = -pow2 (w - 1) by omega]
      exact loOk_pow he hs hb1 (by omega)

theorem fevalA_toBv_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {w : Int} {sg : Bool} {r a : Expr} {v : Value}
    (h : fevalA A G O P fuel env (.FPToBV w sg r a) = .Ok v) :
    ∃ m e s x, fevalA A G O P fuel env r = .Ok (.RoundingModeV m) ∧
      fevalA A G O P fuel env a = .Ok (.FPV e s x) ∧
      v = bv sg w (fp_to_int m e s x (fpToBvLo sg w) (fpToBvHi sg w - 1)) := by
  simp only [fevalA] at h
  split at h
  · rename_i m hm
    split at h
    · split at h
      · cases h
        refine ⟨m, _, _, _, ?_, ‹_›, ?_⟩
        · unfold feval_rmA at hm; split at hm
          · split at hm
            · cases hm; assumption
            · cases hm
          · cases hm
          · cases hm
        · cases sg <;> simp [fpToBvLo, fpToBvHi]
      · cases h
    · cases h
    · cases h
  · cases h
  · cases h

/-- The conversion of a floating-point number to a bit-vector evaluates as Inox prints it, guarded
by its saturation, where the integers of `s` bits are numbers of the format. -/
theorem fevalA_toBvEnc {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {w e s : Int} {sg : Bool} {r a : Expr} {v : Value}
    (hes : 1 ≤ e ∧ 2 ≤ s ∧ s - 1 ≤ fp_bias e ∧ 1 ≤ w)
    (hfmt : ∀ e' s' x, fevalA A G O P fuel env a = .Ok (.FPV e' s' x) → e' = e ∧ s' = s)
    (h : fevalA A G O P fuel env (.FPToBV w sg r a) = .Ok v) :
    fevalA A G O P fuel env (fpToBvEnc w sg e s r a) = .Ok v := by
  obtain ⟨he, hs, hb, hw⟩ := hes
  obtain ⟨m, e0, s0, x, hr, ha, rfl⟩ := fevalA_toBv_ok h
  obtain ⟨rfl, rfl⟩ := hfmt _ _ _ ha
  obtain ⟨bh, bl, hH, hL, hlh⟩ := fpToBv_bounds (sg := sg) (w := w) he hs (by omega) hw
  have hrm : feval_rmA A G O P fuel env r = .Ok m := by simp only [feval_rmA, hr]
  have hP : feval_rmA A G O P fuel env (rmExpr .RTP) = .Ok .RTP := by
    simp only [feval_rmA, rmExpr, fevalA]
  have hN : feval_rmA A G O P fuel env (rmExpr .RTN) = .Ok .RTN := by
    simp only [feval_rmA, rmExpr, fevalA]
  unfold fpToBvEnc
  simp only [feval_boolA, fevalA, ha, hrm, hP, hN, fp_class, fp_cast, bh, bl]
  generalize fp_of_rat .RTP e0 s0 (.Rat (fpToBvHi sg w) 1) = HB at hH ⊢
  generalize fp_of_rat .RTN e0 s0 (.Rat (fpToBvLo sg w) 1) = LB at hL ⊢
  by_cases hn : fp_nan e0 s0 x = true
  · simp only [hn, dite_true]
    unfold fp_to_int; simp [hn, bv]
  · simp only [hn, Bool.false_eq_true, dite_false]
    simp only [fp_rel, and_self, dite_true]
    simp only [Bool.not_eq_true] at hn
    have hRn : fp_nan e0 s0 (fp_round_integral m e0 s0 x) = false := by
      by_cases hi : fp_inf e0 s0 x = true
      · rw [rti_inf hn hi]; exact hn
      · exact (rti_exact he hs hb hn (by simpa using hi)).1
    simp only [hH.1, hL.1, hRn, Bool.false_eq_true, or_self, dite_false]
    by_cases g1 : fp_cmp e0 s0 HB (fp_round_integral m e0 s0 x) ≤ 0
    · simp only [g1, decide_true, dite_true]
      rw [guard_hi he hs hb hn hlh hH g1]; rfl
    · simp only [g1, decide_false, Bool.false_eq_true, dite_false]
      by_cases g2 : fp_cmp e0 s0 (fp_round_integral m e0 s0 x) LB < 0
      · simp only [g2, decide_true, dite_true]
        rw [guard_lo he hs hb hn hL g2]; rfl
      · simp only [g2, decide_false, Bool.false_eq_true, dite_false]
        cases sg <;> simp [fpToBvLo, fpToBvHi]

end

theorem bvBits_ok {w x : Int} (hw : 0 < w) (h : 0 ≤ x ∧ x < 2 ^ w.toNat) :
    bvBits w x = .Ok (.BVV false w x) := by
  unfold bvBits; rw [ite_eq_left ⟨hw, h⟩]

theorem bv_mod_range {w x : Int} (hw : 0 < w) : 0 ≤ x % pow2 w ∧ x % pow2 w < 2 ^ w.toNat := by
  have hp := FpRange.pow2_pos w
  rw [← FpRange.pow2_eq_pow w.toNat w rfl (by omega)]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩

theorem bv_has {T : Id → List Ty → Option (Id × List LK)} {sg : Bool} {w : Int} {v : Value}
    (h : Has T Cd (.bv sg w) v) : ∃ x, v = .BVV sg w x ∧ 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat := by
  cases h; exact ⟨_, rfl, ‹_›⟩

/-- The integer of a signed bit-vector as Inox prints it (`signedInt`) is that of the signed
bit-vector. -/
theorem feval_signedInt {A : Asm} {fuel : Int} {env : Env} {a' : Expr} {w x : Int}
    (hw : 0 < w) (hx : 0 ≤ x ∧ x < 2 ^ w.toNat)
    (h : fevalA A G O P fuel env a' = .Ok (.BVV false w x)) :
    fevalA A G O P fuel env (signedInt a' w) = .Ok (.IntV (bv_int true w x)) := by
  have hp := pow2_eq_pow w
  have hp1 := FpRange.pow2_sub_one (n := w) (by omega)
  have hq := FpRange.pow2_pos (w - 1)
  have h0 : twos w 0 = 0 := by
    unfold twos; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [signedInt, fevalA, feval_boolA, h, arith_lt, arith_minus, same_bv, bv_int, h0,
    decide_true, Bool.and_self, dite_true]
  unfold twos
  by_cases hc : pow2 (w - 1) ≤ x
  · rw [dite_eq_left_of_eq_true (eq_true hc)]
    simp only [show x - pow2 w < 0 by omega, decide_true, dite_true, Bool.false_eq_true, dite_false,
      ← hp]
  · rw [dite_eq_right_of_eq_false (eq_false hc)]
    simp only [show ¬ x < 0 by omega, decide_false, Bool.false_eq_true, dite_false]

/-- Where the signed view of its unsigned bits is stuck, so is the integer of a signed bit-vector
as Inox prints it. -/
theorem signedInt_stuck {A : Asm} {fuel : Int} {env : Env} {a' : Expr} {w : Int}
    (h : fevalA A G O P fuel env (.BVUnsignedToSigned a') = .Stuck) :
    fevalA A G O P fuel env (signedInt a' w) = .Stuck := by
  simp only [signedInt, fevalA, feval_boolA]
  simp only [fevalA] at h
  rw [h]

/-- Where the integer of a signed bit-vector as Inox prints it has a value, so has its operand. -/
theorem signedInt_ok {A : Asm} {fuel : Int} {env : Env} {a' : Expr} {w : Int} {v : Value}
    (h : fevalA A G O P fuel env (signedInt a' w) = .Ok v) :
    ∃ u, fevalA A G O P fuel env a' = .Ok u := by
  cases hu : fevalA A G O P fuel env a' with
  | Ok u => exact ⟨u, rfl⟩
  | Stuck => simp [signedInt, fevalA, feval_boolA, hu] at h
  | OutOfFuel => simp [signedInt, fevalA, feval_boolA, hu] at h

theorem fpToReal_prim {e s x : Int} {v : Value} (h : fpToReal e s x = .Ok v) : IsPrim v = true := by
  unfold fpToReal at h
  split at h
  · cases h
  · split at h
    exact real_prim h

/-! ### Reduced fractions -/

theorem sem_gcd_nat (m k : Nat) :
    Inox.Semantics.gcd (m : Int) (k : Int) = (Nat.gcd m k : Int) := by
  induction k using Nat.strongRecOn generalizing m with
  | _ k ih =>
    rw [Inox.Semantics.gcd]
    split
    · next h =>
      have : k = 0 := by omega
      subst this; simp
    · next h =>
      have hk : 0 < k := by omega
      rw [← Int.natCast_emod, ih (m % k) (Nat.mod_lt _ hk) k]
      congr 1
      rw [Nat.gcd_comm m k, Nat.gcd_rec k m]
      exact Nat.gcd_comm _ _

theorem sem_abs_nat (x : Int) : Inox.Semantics.abs x = (x.natAbs : Int) := by
  unfold Inox.Semantics.abs; split <;> omega

theorem natAbs_div_dvd {n : Int} {g : Nat} (hg : (g : Int) ∣ n) :
    (n / (g : Int)).natAbs = n.natAbs / g := by
  obtain ⟨c, rfl⟩ := hg
  rcases Nat.eq_zero_or_pos g with h0 | h0
  · subst h0; simp
  · rw [Int.mul_ediv_cancel_left _ (by omega), Int.natAbs_mul, Int.natAbs_natCast,
      Nat.mul_div_cancel_left _ h0]

theorem mem_take_chars {c : Int} : ∀ {xs : List Int} {n : Int}, c ∈ take n xs → c ∈ xs
  | [], n, h => by simp [take] at h
  | x :: xs, n, h => by
    simp only [take] at h
    split at h
    · cases h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .head _
      · exact .tail _ (mem_take_chars h)

theorem mem_drop_chars {c : Int} : ∀ {xs : List Int} {n : Int}, c ∈ drop n xs → c ∈ xs
  | [], n, h => by simp [drop] at h
  | x :: xs, n, h => by
    simp only [drop] at h
    split at h
    · exact h
    · exact .tail _ (mem_drop_chars h)

theorem mem_append_chars {c : Int} : ∀ {xs ys : List Int}, c ∈ append_chars xs ys →
    c ∈ xs ∨ c ∈ ys
  | [], ys, h => by unfold append_chars at h; exact .inr h
  | x :: xs, ys, h => by
    unfold append_chars at h
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl (.head _)
    · exact (mem_append_chars h).imp (.tail _) id

/-- The characters of a string of the kind of strings are those of SMT-LIB. -/
theorem str_bounded {T : Id → List Ty → Option (Id × List LK)} {xs : List Int}
    (h : Has T Cd .str (.StringV xs)) : ∀ c ∈ xs, 0 ≤ c ∧ c < 196608 := by
  cases h; assumption

/-- The real numbers that the semantics makes are reduced fractions of positive denominators. -/
theorem real_rat {T : Id → List Ty → Option (Id × List LK)} {n d : Int} {v : Value}
    (h : real n d = .Ok v) : Has T Cd .real v := by
  unfold real at h
  split at h
  · cases h
  · next hd =>
    simp only [sem_abs_nat, sem_gcd_nat] at h
    cases h
    have hG : 0 < Nat.gcd n.natAbs d.natAbs := Nat.gcd_pos_of_pos_right _ (by omega)
    have hdn : ((Nat.gcd n.natAbs d.natAbs : Nat) : Int) ∣ n :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hdd : ((Nat.gcd n.natAbs d.natAbs : Nat) : Int) ∣ d :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    have hn := natAbs_div_dvd hdn
    have hdv := natAbs_div_dvd hdd
    have hc := Nat.coprime_div_gcd_div_gcd (m := n.natAbs) (n := d.natAbs) hG
    have hpos : 0 < d.natAbs / Nat.gcd n.natAbs d.natAbs :=
      Nat.div_pos (Nat.gcd_le_right _ (by omega)) hG
    have hs : ∀ (s x : Int), (s = 1 ∨ s = -1) → (s * x).natAbs = x.natAbs := by
      intro s x hs; rcases hs with rfl | rfl <;> simp
    have hs1 : ((if _h : d < 0 then (0 : Int) - 1 else 1) = 1 ∨
        (if _h : d < 0 then (0 : Int) - 1 else 1) = -1) := by split <;> simp
    have hd' : ((if _h : d < 0 then (0 : Int) - 1 else 1) *
        (d / ((Nat.gcd n.natAbs d.natAbs : Nat) : Int))) =
        ((d.natAbs / Nat.gcd n.natAbs d.natAbs : Nat) : Int) := by
      rw [← hdv]
      split <;> rename_i hlt
      · have : d / ((Nat.gcd n.natAbs d.natAbs : Nat) : Int) < 0 :=
          Int.ediv_neg_of_neg_of_pos hlt (by omega)
        omega
      · have : 0 ≤ d / ((Nat.gcd n.natAbs d.natAbs : Nat) : Int) :=
          Int.ediv_nonneg (by omega) (by omega)
        omega
    refine .real ⟨?_, ?_⟩
    · rw [hd']; omega
    · rw [sem_abs_nat, hs _ _ hs1, hn, hd', sem_gcd_nat, hc]
      rfl

/-- A reduced fraction of a positive denominator is its own normal form. -/
theorem real_self {n d : Int} (hd : 0 < d) (hg : Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1) :
    real n d = .Ok (.RealV n d) := by
  have had : Inox.Semantics.abs d = d := by rw [sem_abs_nat]; omega
  simp only [real, dite_eq_right (show ¬ d = 0 by omega), had, hg, dite_eq_right (show ¬ d < 0 by omega),
    Int.ediv_one, Int.one_mul]

theorem real_self_div {d : Int} (hd : d ≠ 0) : real d d = .Ok (.RealV 1 1) := by
  have hg : Inox.Semantics.gcd (Inox.Semantics.abs d) (Inox.Semantics.abs d) =
      (d.natAbs : Int) := by
    rw [sem_abs_nat, sem_gcd_nat, Nat.gcd_self]
  simp only [real, dite_eq_right hd, hg]
  by_cases hn : d < 0
  · have : (d.natAbs : Int) = -d := by omega
    rw [dite_eq_left hn, this, Int.ediv_neg, Int.ediv_self hd]; rfl
  · have : (d.natAbs : Int) = d := by omega
    rw [dite_eq_right hn, this, Int.ediv_self hd]; rfl

theorem real_zero_div {d : Int} (hd : d ≠ 0) : real 0 d = .Ok (.RealV 0 1) := by
  have hg : Inox.Semantics.gcd (Inox.Semantics.abs 0) (Inox.Semantics.abs d) =
      (d.natAbs : Int) := by
    rw [sem_abs_nat, sem_abs_nat, sem_gcd_nat]; simp
  simp only [real, dite_eq_right hd, hg, Int.zero_ediv, Int.mul_zero]
  by_cases hn : d < 0
  · have : (d.natAbs : Int) = -d := by omega
    rw [dite_eq_left hn, this, Int.ediv_neg, Int.ediv_self hd]; rfl
  · have : (d.natAbs : Int) = d := by omega
    rw [dite_eq_right hn, this, Int.ediv_self hd]; rfl

/-- A sum, difference, product or quotient of the input evaluates to a reduced fraction of a
positive denominator where its operands evaluate to some. -/
theorem fevalA_ratBin {T : Id → List Ty → Option (Id × List LK)} {A : Asm} {G : Graph}
    {O : Oracle} {P : Program} {fuel : Int} {env : Env} {e a b : Expr}
    (ho : ratBinOf e = some (a, b)) {v : Value} (hv : fevalA A G O P fuel env e = .Ok v) :
    ∃ va vb, fevalA A G O P fuel env a = .Ok va ∧ fevalA A G O P fuel env b = .Ok vb ∧
      (Has T Cd .real va → Has T Cd .real vb → Has T Cd .real v) := by
  have hr : ∀ {va vb : Value}, (arith_plus va vb = .Ok v ∨ arith_minus va vb = .Ok v ∨
      arith_times va vb = .Ok v ∨ arith_div va vb = .Ok v) →
      Has T Cd .real va → Has T Cd .real vb → Has T Cd .real v := by
    intro va vb h ha hb
    cases ha
    cases hb
    simp only [arith_plus, arith_minus, arith_times, arith_div] at h
    rcases h with h | h | h | h
    · exact real_rat h
    · exact real_rat h
    · exact real_rat h
    · split at h
      · cases h
      · exact real_rat h
  cases e <;> simp only [ratBinOf, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at ho <;>
    obtain ⟨rfl, rfl⟩ := ho <;> simp only [fevalA] at hv <;>
    split at hv <;> (try split at hv) <;>
    first
      | exact ⟨_, _, ‹_›, ‹_›, hr (by simp only [hv, true_or, or_true])⟩
      | cases hv

theorem ratBinOf_prop {e a b : Expr} (ho : ratBinOf e = some (a, b)) :
    Inox.FMono.propForm e = false := by
  cases e <;> first | rfl | (simp [ratBinOf] at ho)

/-- The negation of a reduced fraction of a positive denominator is one. -/
theorem neg_rat {T : Id → List Ty → Option (Id × List LK)} {va v : Value}
    (hf : arith_neg va = .Ok v) (ha : Has T Cd .real va) : Has T Cd .real v := by
  cases ha with
  | real h =>
    simp only [arith_neg] at hf
    cases hf
    refine .real ⟨h.1, ?_⟩
    rw [sem_abs_nat, show ((0 : Int) - _) = -_ from Int.zero_sub _, Int.natAbs_neg,
      ← sem_abs_nat]
    exact h.2

theorem fpToReal_rat {T : Id → List Ty → Option (Id × List LK)} {e s x : Int} {v : Value}
    (h : fpToReal e s x = .Ok v) : Has T Cd .real v := by
  unfold fpToReal at h
  split at h
  · cases h
  · split at h
    exact real_rat h

theorem fp_has {T : Id → List Ty → Option (Id × List LK)} {e s x : Int}
    (h : Has T Cd (.fp e s) (.FPV e s x)) : 0 ≤ x ∧ x < 2 ^ (e + s).toNat := by
  cases h; assumption

theorem fpBits_ok {e s x : Int} (hes : 1 ≤ e ∧ 2 ≤ s) (h : 0 ≤ x ∧ x < 2 ^ (e + s).toNat) :
    fpBits e s x = .Ok (.BVV false (e + s) x) := by
  unfold fpBits; rw [ite_eq_left ⟨by omega, h⟩]

/-- The bits that an operation on floating-point numbers gives on bits of the format are bits of
the format (`Inox/Lowered/FpRange.lean`). -/
theorem fp_res {e s r : Int} (hes : 1 ≤ e ∧ 2 ≤ s) (h : FpRange.InR e s r) :
    0 ≤ r ∧ r < 2 ^ (e + s).toNat := (FpRange.inR_iff (by omega)).1 h

theorem fp_arg {e s x : Int} (hes : 1 ≤ e ∧ 2 ≤ s) (h : 0 ≤ x ∧ x < 2 ^ (e + s).toNat) :
    FpRange.InR e s x := (FpRange.inR_iff (by omega)).2 h

theorem fpU_range {u : FpU} {e s x : Int} (hes : 1 ≤ e ∧ 2 ≤ s) (hx : FpRange.InR e s x) :
    FpRange.InR e s (u.op e s x) := by
  cases u
  · exact FpRange.fp_neg_range hes.1 hes.2 hx
  · exact FpRange.fp_abs_range hes.1 hes.2 hx

theorem fpU_canon {u : FpU} {e s x : Int} (hes : 1 ≤ e ∧ 2 ≤ s) :
    fp_canonical e s (u.op e s x) = u.op e s x := by
  cases u
  · exact FpCanon.fp_neg_canon hes.1 hes.2
  · exact FpCanon.fp_abs_canon hes.1 hes.2

theorem fpRU_canon {u : FpRU} {m : RoundingMode} {e s x : Int} (hes : 1 ≤ e ∧ 2 ≤ s) :
    fp_canonical e s (u.op m e s x) = u.op m e s x := by
  cases u
  · exact FpCanon.fp_sqrt_canon hes.1 hes.2
  · exact FpCanon.fp_round_integral_canon hes.1 hes.2

theorem fpRU_range {u : FpRU} {m : RoundingMode} {e s x : Int} (hes : 1 ≤ e ∧ 2 ≤ s)
    (hx : FpRange.InR e s x) : FpRange.InR e s (u.op m e s x) := by
  cases u
  · exact FpRange.fp_sqrt_range hes.1 hes.2 hx
  · exact FpRange.fp_round_integral_range hes.1 hes.2 hx

/-- The environment of the body of a function that is inlined: its parameters are bound to the
values of its arguments, which the variables or integer literals among them have in the query. -/
theorem envOk_inline {A : Asm} {C : Codes} {Cd : Vals} {Bf : Int}
    {Γ : Id → Option (Expr × LK)} {ps : List Id} {es : List Expr} {env env' : Env} {fuel : Int}
    {vs : List Value} {bs : List Binding} {tys : List TypeBinding}
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd Bf Γ env env' CT)
    (hvs : feval_listA A Gs O Ps fuel env es = .Ok vs) (hbs : bind_all ps vs = .Ok bs) :
    EnvOk G O P S.cmap C S.kinds Cd Bf (inlineCtx Γ ps es) (Env.Env tys bs) env' CT := by
  intro p y k' hp
  unfold inlineCtx at hp
  split at hp
  · next x hx =>
    obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
    obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ x y k' hp
    simp only [fevalA, h1, Result.Ok.injEq] at hw2
    subst hw2
    exact ⟨_, by simpa [env_vars] using hw1, h2, u', h3, h4⟩
  · next i hx =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
    simp only [fevalA, Result.Ok.injEq] at hw2
    subst hw2
    exact ⟨_, by simpa [env_vars] using hw1, .int i, _, ⟨⟨_, rfl⟩, rfl⟩,
      fun _ _ => by simp only [fevalA]⟩
  · cases hp

/-- The environment of the body of a function that is inlined at arguments that aren't all variables or
integers: from the bound `B'` on, that of those that the body reads (`argsCtx`), which have values in
the query as `H` tells. -/
theorem envOk_args {A : Asm} {C : Codes} {Cd : Vals} {Bf M : Int} {q : Prop}
    {Γ ω : Id → Option (Expr × LK)} {es : List Expr} {env env' : Env} {fuel : Int} {E : Id → Expr}
    {tys : List TypeBinding} (hΓ : EnvOk G O P S.cmap C S.kinds Cd Bf Γ env env' CT)
    {ps : List Id} {vs : List Value} {bs : List Binding}
    (hvs : feval_listA A Gs O Ps fuel env es = .Ok vs) (hbs : bind_all ps vs = .Ok bs)
    (hz : ∀ p a k, ω p = some (a, k) → (ps.zip es).lookup p = some (E p))
    (H : ∀ p a k, ω p = some (a, k) → ∀ v, fevalA A Gs O Ps fuel env (E p) = .Ok v →
      Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.cmap C k v v' CT ∧
        ∃ B' : Int, (q → B' ≤ M) ∧ ∀ f : Int, max fuel B' ≤ f → feval G O P f env' a = .Ok v') :
    ∃ B' : Int, Bf ≤ B' ∧ (q → B' ≤ max Bf (max fuel M)) ∧
      EnvOk G O P S.cmap C S.kinds Cd B' (argsCtx Γ ps es ω) (Env.Env tys bs) env' CT := by
  have hl : ∀ l : List Id, ∃ B' : Int, Bf ≤ B' ∧ (q → B' ≤ max Bf (max fuel M)) ∧
      ∀ p ∈ l, ∀ a k, ω p = some (a, k) → ∀ v, fevalA A Gs O Ps fuel env (E p) = .Ok v →
        Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.cmap C k v v' CT ∧
          ∀ f : Int, B' ≤ f → feval G O P f env' a = .Ok v' := by
    intro l
    induction l with
    | nil => exact ⟨Bf, Int.le_refl _, fun _ => by omega, fun _ h => absurd h List.not_mem_nil⟩
    | cons p l ih =>
      obtain ⟨B1, h1, hu1, hl1⟩ := ih
      by_cases hp : ∃ a k v, ω p = some (a, k) ∧ fevalA A Gs O Ps fuel env (E p) = .Ok v
      · obtain ⟨a, k, v, hp, hv⟩ := hp
        obtain ⟨hk, v', hv', B2, hu2, h2⟩ := H p a k hp v hv
        refine ⟨max B1 (max fuel B2), by omega, fun h => by
          have := hu1 h; have := hu2 h; omega, fun z hz a1 k1 hz1 w hw => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · rw [hp] at hz1; cases hz1
          rw [hv] at hw; cases hw
          exact ⟨hk, v', hv', fun f hf => h2 f (by omega)⟩
        · obtain ⟨hk1, w', hw', h3⟩ := hl1 z hz a1 k1 hz1 w hw
          exact ⟨hk1, w', hw', fun f hf => h3 f (by omega)⟩
      · refine ⟨B1, h1, hu1, fun z hz a1 k1 hz1 w hw => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd ⟨a1, k1, w, hz1, hw⟩ hp
        · exact hl1 z hz a1 k1 hz1 w hw
  obtain ⟨B', h1, hu, h2⟩ := hl ps
  refine ⟨B', h1, hu, fun p y k hp => ?_⟩
  unfold argsCtx at hp
  cases hi : inlineCtx Γ ps es p with
  | some r =>
    rw [hi] at hp
    cases hp
    exact envOk_mono (envOk_inline (tys := tys) hΓ hvs hbs) h1 p y k hi
  | none =>
    rw [hi, Option.none_or] at hp
    have hzp := hz p y k hp
    obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hzp
    have hmem : p ∈ ps := by
      obtain ⟨l1, l2, hl, -⟩ := List.lookup_eq_some_iff.mp hzp
      exact (List.of_mem_zip (show (p, E p) ∈ ps.zip es by rw [hl]; simp)).1
    obtain ⟨hk, w', hw', h3⟩ := h2 p hmem y k hp w hw2
    exact ⟨w, by simpa [env_vars] using hw1, hk, w', hw', h3⟩

private theorem feval_map_entriesA_append {A : Asm} {G : Graph} {O : Oracle} {P : Program}
    {fuel : Int} {env : Env} :
    ∀ {ps : List ExprPair} {x y : Expr} {acc ys : List MapEntry},
      feval_map_entriesA A G O P fuel env acc (ps ++ [.ExprPair x y]) = .Ok ys →
      ∃ xs xv yv,
        feval_map_entriesA A G O P fuel env acc ps = .Ok xs ∧
        fevalA A G O P fuel env x = .Ok xv ∧
        fevalA A G O P fuel env y = .Ok yv ∧
        map_put O P fuel xs xv yv = .Ok ys
  | [], x, y, acc, ys, h => by
    simp only [List.nil_append, feval_map_entriesA] at h
    split at h
    · next xv hx =>
      split at h
      · next yv hy =>
        split at h
        · next acc2 hp =>
          simp only [feval_map_entriesA, Result.Ok.injEq] at h ⊢
          subst h
          exact ⟨acc, xv, yv, rfl, hx, hy, hp⟩
        · cases h
        · cases h
      · cases h
      · cases h
    · cases h
    · cases h
  | .ExprPair a b :: ps, x, y, acc, ys, h => by
    simp only [List.cons_append, feval_map_entriesA] at h ⊢
    split at h
    · next av ha =>
      split at h
      · next bv hb =>
        split at h
        · next acc2 hp =>
          exact feval_map_entriesA_append (ps := ps) h
        · cases h
        · cases h
      · cases h
      · cases h
    · cases h
    · cases h

/-- The selection of the field `f` of a value, as the semantics evaluates it. -/
def selectOf (P : Program) (v : Value) (f : Id) : Result Value :=
  match v, P with
  | .ADTV c _ vs, .Program _ cs _ _ _ _ => match lookup_ctor cs c with
    | .Ok (.Constructor _ _ fields) => select_field fields vs f
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel
  | _, _ => .Stuck

/-- The graph `G` of the lowered program answers the function `g`, that `f` is lowered to at the type
arguments `o`, by the results that `f` has in the input: what a call of `f` at values of the kinds
`ks` gives, the graph gives lowered at what these are lowered to, and it is stuck where the call is, under
partial functions, if the lowering has to keep what gets stuck (`sp`).
Nothing is said of the calls that have no result, so the graph needn't say more of them than that. -/
def AnsCall (sp : Bool) (Gs G : Graph) (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK))
    (Cd : Vals) (K : CMap) (C : Codes) (CT : DCodes) (f : Id) (o : Option (List Ty)) (g : Id)
    (ks : List LK) (k : LK) : Prop :=
  ∃ gg, G g = some gg ∧ ∀ Θ tps tenv vs vs', TyOk O Θ (.Env tenv []) → (∀ θ, o = some θ → TysAt Θ tps θ) →
    Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' CT → ∀ n,
      (∀ v, fcall Gs O Ps n f tps tenv vs = .Ok v →
        Has T Cd k v ∧ ∃ v', VK K C k v v' CT ∧ gg vs' = .Ok v') ∧
      (partialFns Ps = true → sp = true → fcall Gs O Ps n f tps tenv vs = .Stuck → gg vs' = .Stuck)

/-- What `LSig.invB` lowers is sound, where the variables are of their kinds in `Cd.upTo`, in
which every value but those of quotients counts: what it lowers an expression to has the value of
the expression, with the fuel of `lowers_both`, and gets stuck where it does under partial
functions (`LSig.isPartial`). -/
def InvSound (Gs G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) : Prop :=
  ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
    Lowers (S.invB.at Θ) Γ e e' k → ∀ (B : Int) (env env' : Env),
    EnvOk G O P S.cmap C S.kinds (Cd.upTo S.kinds S.quots) B Γ env env' CT → TyOk O Θ env →
    (∀ (fuel : Int) (v : Value), feval Gs O Ps fuel env e = .Ok v →
      ∃ v' : Value, VK S.cmap C k v v' CT ∧ ∃ B' : Int, B' ≤ max (max fuel 0 + 2) B ∧
        ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v') ∧
    (S.isPartial = true → ∀ (fuel : Int), feval Gs O Ps fuel env e = .Stuck →
      ∃ m : Int, ∀ f, m ≤ f → feval G O P f env' e' = .Stuck)

/-- `InvSound` holds of the signature without the functions that it only has where their results are typed
(`LSig.base`), whose checks of the calls of the invariants are the same. -/
theorem InvSound.base {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
    {CT : DCodes} (h : InvSound Gs G O Ps P S C Cd CT) : InvSound Gs G O Ps P S.base C Cd CT := by
  have e : ∀ Θ, S.base.invB.at Θ = S.invB.at Θ := fun _ => by cases S; rfl
  intro Θ Γ e1 e2 k hl
  rw [e] at hl
  exact h hl

/-- The graph `G` answers each function of no parameters that calls of an uninterpreted function
without parameters are lowered to calls of (`LSig.uconst`) with the lowering of the value of these,
gets stuck where they do, and has a value only where they halt. So such a function of the lowered
program may have no value: nothing here asks that the interpretation of a function without parameters
has one. -/
def UconstsOk (Gs G : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) : Prop :=
  ∀ f θ c g k, S.uconst f θ = some (c, g) → S.apps g = some ([], k) → ∃ gc, G c = some gc ∧
    (∀ fuel v, unintEvalAt Gs O Ps fuel f θ [] = .Ok v → Has S.kinds Cd k v ∧
      ∃ v', VK S.cmap C k v v' CT ∧ gc [] = .Ok v') ∧
    (∀ fuel, unintEvalAt Gs O Ps fuel f θ [] = .Stuck → gc [] = .Stuck) ∧
    (∀ v', gc [] = .Ok v' → ∃ n, unintEvalAt Gs O Ps n f θ [] ≠ .OutOfFuel) ∧
    ∀ xs r pred, S.uref f θ = some (xs, r, pred) → ∀ fuel v, unintEvalAt Gs O Ps fuel f θ [] = .Ok v →
      RefHolds Gs O Ps (.Env [] [.Binding r v]) pred

/-- A signature that lowers no uninterpreted functions without parameters. -/
theorem uconstsOk_none {Gs G : Graph} {O : Oracle} {Ps : Program} {S : LSig} {C : Codes} {Cd : Vals}
    {CT : DCodes} (h : ∀ f θ, S.uconst f θ = none) : UconstsOk Gs G O Ps S C Cd CT :=
  fun f θ _ _ _ hu => by rw [h f θ] at hu; cases hu

/-- What the input decides of the value `w` of a call of an invariant: a Boolean, or whether the
proposition holds, as construction decides it (`fconstructA`). -/
noncomputable def invDec (Gs : Graph) (O : Oracle) (Ps : Program) : Value → Option Bool
  | .BoolV b => some b
  | .PropV t penv => (asmC Gs O Ps).as penv t
  | _ => none

/-- The invariant `f` of each constructor `c` that the lowering lowers to an assumption of a
predicate `g` of the query (`LSig.invPred`, `adtInvProp`), called on a value of a kind of `c` below
that of the parameter of `g`, doesn't get stuck and gives a Boolean or a proposition, and where the
input decides it, the query decides the call of `g` on the lowering of the value (bound to the
variable `g`) alike. -/
def InvPOk (Gs G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) : Prop :=
  ∀ {c f g : Id} {k kp : LK} {tps : List Ty} {tenv tenv' : List TypeBinding} {vs : List Value}
    {v' : Value}, S.invFn c = some f → S.invPred c = some (g, kp) → Sub k kp = true →
    Has S.kinds Cd k (.ADTV c (erase_all (O.resolve_all tenv tps)) vs) →
    VK S.cmap C k (.ADTV c (erase_all (O.resolve_all tenv tps)) vs) v' CT →
    (∀ n, fcall Gs O Ps n f tps tenv [.ADTV c (erase_all (O.resolve_all tenv tps)) vs] ≠ .Stuck) ∧
    (∀ n w, fcall Gs O Ps n f tps tenv [.ADTV c (erase_all (O.resolve_all tenv tps)) vs] = .Ok w →
      ((∃ b, w = .BoolV b) ∨ ∃ t penv, w = .PropV t penv) ∧ ∀ r, invDec Gs O Ps w = some r →
        (asmC G O P).as (.Env tenv' [.Binding g v']) (.FunctionInvocation g [] [.Variable g]) = some r)

/-- The converse of `InvPOk`, which the converse of the lowering needs (`BackExtra`): where the
query decides that the call of `g` holds, the call of the invariant has a value that holds. -/
def InvPBack (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) : Prop :=
  ∀ {c f g : Id} {k kp : LK} {tps : List Ty} {tenv tenv' : List TypeBinding} {vs : List Value}
    {v' : Value}, S.invFn c = some f → S.invPred c = some (g, kp) → Sub k kp = true →
    Has S.kinds Cd k (.ADTV c (erase_all (O.resolve_all tenv tps)) vs) →
    VK S.cmap C k (.ADTV c (erase_all (O.resolve_all tenv tps)) vs) v' CT →
    (asmC G O P).as (.Env tenv' [.Binding g v']) (.FunctionInvocation g [] [.Variable g]) = some true →
    ∃ n w, fcall noGraph O Ps n f tps tenv [.ADTV c (erase_all (O.resolve_all tenv tps)) vs] = .Ok w ∧
      invDec noGraph O Ps w = some true

/-- A signature that lowers no invariants to predicates of the query needs no converse. -/
theorem invPBack_none {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
    {CT : DCodes} (h : ∀ c, S.invPred c = none) : InvPBack G O Ps P S C Cd CT :=
  by intro c _ _ _ _ _ _ _ _ _ _ hg; rw [h c] at hg; cases hg

/-- A signature that lowers no invariants to predicates of the query. -/
theorem invPOk_none {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
    {CT : DCodes} (h : ∀ c, S.invPred c = none) : InvPOk Gs G O Ps P S C Cd CT :=
  by intro c _ _ _ _ _ _ _ _ _ _ hg; rw [h c] at hg; cases hg

/-- The input constructs the values of the constructor `c` at `θ` that `Cd.data` holds of, with enough fuel. -/
def PartOk (Gs : Graph) (O : Oracle) (Ps : Program) (Cd : Vals) (c : Id) (θ : List Ty) : Prop :=
  ∀ vs, Cd.data (.ADTV c θ vs) → ∀ env tps, erase_all (O.resolve_all (env_types env) tps) = θ →
    ∃ N : Int, ∀ m, N ≤ m → fconstructA (asmC Gs O Ps) Gs O Ps m env c tps vs = .Ok (.ADTV c θ vs)

/-- What the lowering needs of how the input `Ps` is read, beyond its evaluation: the graph `Gs` that
answers some of its functions, and the choice `C` of the representatives of the classes of its
quotients. The functions that it answers are those that the lowering calls or reads
quotients by, not those that it inlines nor invariants (`inl`, `inv`); the graph `G` of the lowered
program answers what they are lowered to alike (`ans`). The comparisons of values are kept (`keeps`),
of values without closures (`noClo`), and what the input constructs is of the values that kinds
don't tell apart (`good`). Only the values of quotients are lowered as other values
(`own`), their constructions as the values that `G` gives (`abs`), and the functions that read them
as the fields of these (`read`). -/
structure Source (Gs G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Vals) (CT : DCodes) : Prop where
  inl : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none
  inv : ∀ c x, S.invs c = some x → ∀ fns cs ss is eqm ft c0 s fs s0 tps i eq,
    Ps = .Program fns cs ss is eqm ft → lookup_ctor cs c = .Ok (.Constructor c0 s fs) →
      lookup_sort ss s = .Ok (.Sort s0 tps (some i) eq) → Gs i = none
  ans : ∀ f o g ks k hs, S.funs f o = some (g, ks, k) → Gs f = some hs →
    ∃ gg, G g = some gg ∧ ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      VKs S.cmap C ks vs vs' CT →
        (∀ v, hs vs = .Ok v → Has S.kinds Cd k v ∧ ∃ v', VK S.cmap C k v v' CT ∧ gg vs' = .Ok v') ∧
        (hs vs = .Stuck → gg vs' = .Stuck)
  /-- the lemmas of `S` are functions of `Ps` that the graph doesn't answer, whose calls, at values
  that are lowered as their parameters are, give propositions where the calls of the query give
  `true`, and get stuck where these do -/
  lem : ∀ f g ks, S.lemmas f = some (g, ks) →
    ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
      ∀ tps tps' tenv tenv' n r, Inox.FMono.leafT (fcall Gs O Ps n f tps tenv vs) (fun t penv =>
          if n ≤ 0 then .OutOfFuel else if Inox.FMono.propForm t then ftruth Gs O Ps (n - 1) penv t
          else .Stuck) = .Ok r →
        ∀ m, 0 < m → fcall G O P m g tps' tenv' vs' = if r then .Ok (.BoolV true) else .Stuck
  /-- The propositions of `holdsP` hold in every environment. -/
  holds : ∀ p, S.holdsP p = true → ∀ env, ∃ m, ftruth Gs O Ps m env p = .Ok true
  keeps : KeepsEq O Ps P S.kinds Cd S.cmap C CT S.eqSorts S.clSorts
  good : ∀ {A : Asm} {fuel : Int} {env : Env} {c : Id} {tps : List Ty} {vs : List Value} {w : Value}
    {s : Id} {ks : List LK}, (S.builds c = true ∨ ∃ tps' x, S.absf c tps' = some x) →
      (S.quots c = true → ∃ tps' x, S.absf c tps' = some x) →
      A.Le (asmC Gs O Ps) → fconstructA A Gs O Ps fuel env c tps vs = .Ok w →
      S.kinds c (erase_all (O.resolve_all (env_types env) tps)) = some (s, ks) →
        Has S.kinds Cd (.tuple ks) (.TupleV vs) → Cd.data w
  /-- the same of a construction of fields of their kinds of a constructor whose invariant the
  lowering calls (`LSig.invFn`), before the invariant holds of it -/
  pre : ∀ {c f : Id} {tps : List Ty} {vs : List Value} {s : Id} {ks : List LK}, S.invSep = false →
    S.invFn c = some f → S.kinds c tps = some (s, ks) → Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      Cd.data (.ADTV c tps vs)
  /-- where the signature checks the calls of the invariants apart (`LSig.invSep`), what `LSig.invB`
  lowers is sound, where the variables are of their kinds in `Cd.upTo` -/
  call : S.invSep = true → InvSound Gs G O Ps P S C Cd CT
  own : ∀ c, S.quots c = false → ∀ tps vs, C.rep c tps vs = vs
  abs : ∀ c tps g s k, S.absf c tps = some (g, s, k) → (∃ c', S.ctors c tps = some c') ∧
    S.kinds c tps = some (s, [k]) ∧ ∃ gg, G g = some gg ∧ ∀ x x', Has S.kinds Cd k x →
      Cd.data (.ADTV c tps [x]) → VK S.cmap C k x x' CT →
        ∃ w', (∀ c' tps', S.ctors c tps = some c' → gg [.ADTV c' tps' [x']] = .Ok w') ∧
          VK S.cmap C (.data s) (.ADTV c tps [x]) w' CT
  /-- the class functions of the constructors of `LSig.partInv` get stuck at the lowerings of representations of
  which the input constructs no value, -/
  part : ∀ c tps g s k, S.absf c tps = some (g, s, k) → S.partInv c = true → ∃ gg, G g = some gg ∧ ∀ x x',
    Has S.kinds Cd k x → VK S.cmap C k x x' CT → ∀ c' tps', S.ctors c tps = some c' →
      Cd.data (.ADTV c tps [x]) ∨ gg [.ADTV c' tps' [x']] = .Stuck
  /-- and it constructs the others with enough fuel -/
  partOk : ∀ c tps g s k, S.absf c tps = some (g, s, k) → S.partInv c = true → PartOk Gs O Ps Cd c tps
  read : ∀ f s f' k, S.reads f s = some (f', k) → ∃ hs, Gs f = some hs ∧ ∀ v v',
    Has S.kinds Cd (.data s) v → VK S.cmap C (.data s) v v' CT → ∃ r r', hs [v] = .Ok r ∧
      Has S.kinds Cd k r ∧ VK S.cmap C k r r' CT ∧ selectOf P v' f' = .Ok r'
  selRead : ∀ f s f' k, S.selReads f s = some (f', k) → ∃ hs, Gs.sel f = some hs ∧ ∀ v v',
    Has S.kinds Cd (.data s) v → VK S.cmap C (.data s) v v' CT → ∃ r r', hs v = .Ok r ∧
      Has S.kinds Cd k r ∧ VK S.cmap C k r r' CT ∧ selectOf P v' f' = .Ok r'
  /-- the types of quantifiers that the lowering pairs have the same values -/
  qty : QTysOk G O Ps P S C Cd CT
  /-- the graph `G` answers the functions of no parameters that calls of uninterpreted functions
  without parameters are lowered to calls of (`LSig.uconst`) with the lowerings of their values,
  and only gives these a value where they have one or none with any fuel -/
  uconst : UconstsOk Gs G O Ps S C Cd CT
  /-- the invariants that are lowered to assumptions of predicates of the query are decided alike -/
  invP : InvPOk Gs G O Ps P S C Cd CT

/-- A program without quotients and without equalities of its own is read as it is evaluated. -/
theorem source_none {G : Graph} {O : Oracle} (hO : O.Sound) {Ps P : Program} {S : LSig}
    {C : Codes} {Cd : Vals} {CT : DCodes} (hC : Ctors Ps P S)
    (hs : NoOwnEq S.clSorts S.kinds Ps) (hr : C.Plain)
    (hcl : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env)
    (hcd : ∀ v, Cd.data v) (ha : ∀ c tps, S.absf c tps = none) (hd : ∀ f s, S.reads f s = none)
    (hsd : ∀ f s, S.selReads f s = none) (hsep : S.invSep = false) (hcoll : Cd.CollOk O Ps)
    (hl : ∀ f, S.lemmas f = none)
    (hh : ∀ p, S.holdsP p = true → ∀ env, ∃ m, ftruth noGraph O Ps m env p = .Ok true)
    (hqty : QTysOk G O Ps P S C Cd CT) (huc : UconstsOk noGraph G O Ps S C Cd CT)
    (hip : InvPOk noGraph G O Ps P S C Cd CT) :
    Source noGraph G O Ps P S C Cd CT where
  inl _ _ _ _ := rfl
  inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  ans _ _ _ _ _ _ _ h := by cases h
  lem f _ _ h := by rw [hl f] at h; cases h
  holds := hh
  keeps := keepsEq_plain (K := S.cmap) hO hC.ctorInj hC.eqKinds hC.clKinds hs hC.noEq
    (LSig.keysInfIn_cmap hC.wrapInf) hr hcl hcoll
  good _ _ _ _ _ _ := hcd _
  pre _ _ _ _ := hcd _
  call h := absurd h (by rw [hsep]; simp)
  own _ _ _ _ := by rw [hr]
  abs _ _ _ _ _ h := by rw [ha] at h; cases h
  part _ _ _ _ _ h := by rw [ha] at h; cases h
  partOk _ _ _ _ _ h := by rw [ha] at h; cases h
  read _ _ _ _ h := by rw [hd] at h; cases h
  selRead _ _ _ _ h := by rw [hsd] at h; cases h
  qty := hqty
  uconst := huc
  invP := hip

/-- A construction at more fuel. -/
theorem construct_mono (hO : O.Sound) (hnm : n ≤ m) (env : Env) (c : Id) (tps : List Ty)
    (vs : List Value) :
    Inox.Bridge.Le (fconstructA A G O P n env c tps vs) (fconstructA A G O P m env c tps vs) := by
  rw [fconstructA, fconstructA]
  repeat' (first | exact Inox.Bridge.Le.refl _ | le_step (Inox.FMono.fcall_mono_all hO hnm _ _ _ _) | split)

/-- The environment of the body of the let of the representation `a'` of a quotient (`LowersAt.quotInv`), if any,
where the representation has the value `x'`. -/
theorem repEnv_ok {G : Graph} {O : Oracle} {P : Program} {xs : List Id} {es : List Expr} {a' b' : Expr}
    (hb : xs = [] ∧ es = [] ∧ b' = a' ∨
      ∃ x, xs = [x] ∧ es = [a'] ∧ b' = .Variable x ∧ occurs_free_exprs x [a'] = false) {env : Env} {x' : Value}
    {N : Int} (e1 : ∀ f, N ≤ f → feval G O P f env a' = .Ok x') :
    ∃ env1, (∀ b f, N ≤ f → feval G O P f env (lets xs es b) = feval G O P f env1 b) ∧
      ∀ f, N ≤ f → feval G O P f env1 b' = .Ok x' := by
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨y, rfl, rfl, rfl, hfr⟩
  · exact ⟨env, fun b f _ => rfl, e1⟩
  · cases env with
    | Env tys l =>
    refine ⟨.Env tys (letEnv [y] [x'] l), fun b f hf => lets_ok (fun z hz => ?_) rfl ?_, fun f _ => ?_⟩
    · cases List.mem_singleton.mp hz; exact hfr
    · simp only [feval_listA, e1 f hf]
    · simp [fevalA, env_vars, letEnv, lookup_var]

/-- The call of a class function on a construction gets stuck where its graph does. -/
theorem classCall_stuck {G : Graph} {O : Oracle} {P : Program} {g c' : Id} {a' : Expr} {ps : List Param}
    (hP : CtorOf c' ps P) {gg : List Value → Result Value} (hgg : G g = some gg) {x' : Value}
    (hs : ∀ tps', gg [.ADTV c' tps' [x']] = .Stuck) {f : Int} (hf : 1 ≤ f) {env : Env}
    (e : feval G O P f env a' = .Ok x') (tps' tps0 : List Ty) :
    feval G O P f env (.FunctionInvocation g tps' [.ADT c' tps0 [a']]) = .Stuck := by
  simp only [fevalA, feval_listA, e, construct_of hP]
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega : ¬ f ≤ 0)), hgg]
  simp only [hs]

/-- The assumption of a construction of a quotient gets stuck where its class function does (`invStuckB`). -/
theorem invJ_stuck {G : Graph} {O : Oracle} {P : Program} {g c' : Id} {b' J : Expr}
    (h : invStuckB g c' b' J = true) {ps : List Param} (hP : CtorOf c' ps P) {gg : List Value → Result Value}
    (hgg : G g = some gg) {x' : Value} (hs : ∀ tps', gg [.ADTV c' tps' [x']] = .Stuck) {f : Int} (hf : 1 ≤ f)
    {env : Env} (e : feval G O P f env b' = .Ok x') (r : Expr) :
    feval G O P f env (.Assume J r) = .Stuck := by
  obtain ⟨f', t1, t2, t3, rfl⟩ := invStuckB_spec h
  simp only [fevalA, feval_boolA, feval_listA, e, construct_of hP]
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega : ¬ f ≤ 0)), hgg]
  simp only [hs]

/-- It also gets stuck where the representation does. -/
theorem invJ_stuck_arg {G : Graph} {O : Oracle} {P : Program} {g c' : Id} {b' J : Expr}
    (h : invStuckB g c' b' J = true) {f : Int} {env : Env} (e : feval G O P f env b' = .Stuck) (r : Expr) :
    feval G O P f env (.Assume J r) = .Stuck := by
  obtain ⟨f', t1, t2, t3, rfl⟩ := invStuckB_spec h
  simp only [fevalA, feval_boolA, feval_listA, e]

/-- The conclusion of `lowers_both` at the fuel `n`. -/
def BothAt (Gs G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (A : Asm) (C : Codes)
    (Cd : Vals) (CT : DCodes) (n : Nat) : Prop :=
    ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      (∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value),
          fevalA A Gs O Ps fuel env e = .Ok v →
          Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.cmap C k v v' CT ∧
            ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
              ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v') ∧
      (Inox.FMono.propForm e = true → ∀ (B : Int) (env env' : Env),
        EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool),
          ftruthA A Gs O Ps fuel env e = .Ok r →
            ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
              ∀ fuel' : Int, max fuel B' ≤ fuel' → ftruth G O P fuel' env' e' = .Ok r)

/-- A set that is built of elements (`flat`) has the stored type of the finite
set it starts from, and its elements are distinct where they are primitive. -/
theorem flat_eval_ok {Am : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {Q : Program}
    {Cd : Vals} (hc : Cd.CollOk O Q) {fuel : Int} {env : Env} :
    ∀ (t : Expr) {es : List Expr} {B : Ty} {v : Value},
      flat t = some es → flatTy t = some B → fevalA Am G O Q fuel env t = .Ok v →
      ∃ A xs, v = .SetV A xs ∧ A = O.resolve (env_types env) B ∧ prims_distinct xs = true ∧
        Cd.coll xs
  | .FiniteSet es0 B0, es, B, v, hf, hB, hv => by
    simp only [flat, Option.some.injEq] at hf
    simp only [flatTy, Option.some.injEq] at hB
    subst hf hB
    simp only [fevalA] at hv
    split at hv
    · next vs' hvs =>
      split at hv
      · next xs hxs =>
        cases hv
        exact ⟨_, xs, rfl, rfl, set_insert_all_pd hO.toSoundRest rfl hxs, hc.insert_all hO hxs hc.nil⟩
      all_goals cases hv
    all_goals cases hv
  | .SetAdd t a, es0, B, v, hf, hB, hv => by
    simp only [flat, Option.map_eq_some_iff] at hf
    obtain ⟨es, hes, rfl⟩ := hf
    simp only [flatTy] at hB
    simp only [fevalA] at hv
    split at hv
    · next sv hsv =>
      split at hv
      · next va ha =>
        split at hv
        · next ys hys =>
          cases hv
          simp only [feval_setA] at hsv
          split at hsv
          · next w hw =>
            split at hsv
            · next A xs =>
              cases hsv
              obtain ⟨A2, xs2, h2, hA, hn, hcx⟩ := flat_eval_ok hO hc t hes hB hw
              cases h2
              simp only [set_elems] at hys
              exact ⟨_, ys, rfl, hA, set_insert_pd hO.toSoundRest hn hys, hc.insert hO hys hcx⟩
            · cases hsv
          all_goals cases hsv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

/-- The body of a function is evaluated in the type environment of the instance that is lowered. -/
theorem tyOk_scope {O : Oracle} (hO : O.Sound) {S : LSig} {tparams : List Id}
    {env : Env} {bs : List Binding} {tps : List Ty} {o : Option (List Ty)}
    (hTy : TyOk O S.tenv env) (hi : ∀ θ, o = some θ → TysAt S.tenv tps θ) :
    TyOk O (S.scope o tparams).tenv (.Env (bind_types tparams tps (env_types env)) bs) := by
  intro a u hu
  rcases o with _ | θ
  · obtain ⟨rfl, ha⟩ := lookup_absTys hu
    simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ha
    exact resolve_unbound hO (lookup_bind_types ha.2 _ _)
  · have hθ := hi θ rfl
    change (tparams.zip θ ++ absTys S.abs).lookup a = some u at hu
    rw [List.lookup_append, Option.or_eq_some_iff] at hu
    rcases hu with hu | ⟨hn, hu⟩
    · exact tyOk_bind hO (tysAt_resolve hO hTy hθ) a u hu
    · obtain ⟨rfl, -⟩ := lookup_absTys hu
      exact resolve_unbound hO (lookup_bind_zip a _ (by rw [← hθ.1, List.length_map]) hn)

/-- The body of a function that the lowering inlines is evaluated where its type parameters have the
types of `LSig.inlEnv`. -/
theorem tyOk_inlEnv {O : Oracle} (hO : O.Sound) (S : LSig) {Θ : List (Id × Ty)} {f : Id}
    {tparams : List Id} (hT : ∀ ts, S.inlT f = some ts → ts = tparams) {env : Env}
    (hTy : TyOk O Θ env) (tps : List Ty) (bs : List Binding) :
    TyOk O (S.inlEnv Θ f tps) (.Env (bind_types tparams tps (env_types env)) bs) := by
  unfold LSig.inlEnv
  split
  · next ts hts =>
    rw [hT ts hts]
    refine tyOk_scope (S := S.at Θ) hO hTy fun θ hθ => ?_
    split at hθ
    · next h => cases hθ; exact tysAt_of h
    · cases hθ
  · exact tyOk_nil _ _

/-- The constructor of a construction is that of its values, at the type arguments that they
carry. -/
theorem ctorAt_val {O : Oracle} (hO : O.Sound) {Ps P : Program} {S : LSig} (hC : Ctors Ps P S)
    {Θ : List (Id × Ty)} {env : Env} (hTy : TyOk O Θ env) {c c' : Id} {tps : List Ty}
    (h : (S.at Θ).CtorAt c tps c') :
    S.ctors c (erase_all (O.resolve_all (env_types env) tps)) = some c' := by
  rcases h.2.1 with h | ⟨hcl, h⟩
  · exact hC.ctor1 c c' h _
  · rw [resolve_all_tyAt hO hTy hcl]; exact h

/-- The value of a selection, which the graph may answer. -/
theorem feval_select_graph {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a : Expr} {f : Id} {v : Value} (h : fevalA A G O P fuel env a = .Ok v) :
    fevalA A G O P fuel env (.ADTSelector a f) =
      match G.sel f with
      | some g => g v
      | none => selectOf P v f := by
  cases hg : G.sel f with
  | some g => simp only [fevalA, h, hg]
  | none =>
  simp only [fevalA, h, hg]
  cases v <;> try rfl
  cases P
  simp only [selectOf]
  split <;> simp_all

/-- The value of a selection, where the graph answers none. -/
theorem feval_select {A : Asm} {G : Graph} [G.Reads] {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} {a : Expr} {f : Id} {v : Value} (h : fevalA A G O P fuel env a = .Ok v) :
    fevalA A G O P fuel env (.ADTSelector a f) = selectOf P v f := by
  simp only [fevalA, h, Graph.Reads.sel]
  cases v <;> try rfl
  cases P
  simp only [selectOf]
  split <;> simp_all

/-- The value of a selection of a field that isn't of quotients, which the graph doesn't answer. -/
theorem feval_selectS {S : LSig} {A : Asm} {G : Graph} [S.Selects G] {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} {a : Expr} {f : Id} {v : Value} (hq : S.quotf f = false)
    (h : fevalA A G O P fuel env a = .Ok v) :
    fevalA A G O P fuel env (.ADTSelector a f) = selectOf P v f := by
  simp only [fevalA, h, LSig.Selects.none (Gs := G) f hq]
  cases v <;> try rfl
  cases P
  simp only [selectOf]
  split <;> simp_all

theorem select_mem : ∀ {fs : List Param} {vs : List Value} {f : Id} {v : Value},
    select_field fs vs f = .Ok v → f ∈ fieldNames fs
  | [], _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, _, h => by simp [select_field] at h
  | .Param g _ :: fs, _ :: vs, f, _, h => by
    by_cases hg : g = f
    · subst hg; exact .head _
    · simp only [select_field, hg, dite_false] at h
      exact .tail _ (select_mem h)

theorem tupleHas_length {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {vs : List Value} {ks : List LK}, Has T Cd (.tuple ks) (.TupleV vs) → vs.length = ks.length
  | _, _, .tupleNil => rfl
  | _, _, .tupleCons _ h => by simp [tupleHas_length h]

theorem select_ok : ∀ {fs : List Param} {vs : List Value} {f : Id},
    vs.length = fs.length → f ∈ fieldNames fs → ∃ v, select_field fs vs f = .Ok v
  | [], _, _, _, h => by simp [fieldNames] at h
  | .Param _ _ :: _, [], _, hl, _ => by simp at hl
  | .Param g _ :: fs, w :: vs, f, hl, h => by
    by_cases hg : g = f
    · subst hg; exact ⟨w, by simp [select_field]⟩
    · simp only [select_field, hg, dite_false]
      exact select_ok (by simpa using hl) (by simpa [fieldNames, Ne.symm hg] using h)

theorem fieldKinds_length {F : Id → Option LK} : ∀ {fs : List Param} {ks : List LK},
    FieldKinds F fs ks → fs.length = ks.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [FieldKinds] at h
  | .Param _ _ :: _, [], h => by simp [FieldKinds] at h
  | .Param _ _ :: _, _ :: _, h => by simp [fieldKinds_length h.2]

theorem selectOf_ne_oof (P : Program) (v : Value) (f : Id) : selectOf P v f ≠ .OutOfFuel := by
  unfold selectOf
  split
  · split
    · exact select_field_ne_oof _ _ _
    · simp
    · next h => exact absurd h (lookup_ctor_ne_oof _ _)
  · simp

/-- The field `f` of a value of an instance `s`, of a constructor `C` whose values have `f`
(`LSig.ctorFieldB`). -/
theorem selectOf_ctorField {S : LSig} {Cd : Vals} (hD : DataSig Ps S) {s C f : Id}
    {tps : List Ty} {vs : List Value} (hv : Has S.kinds Cd (.data s) (.ADTV C tps vs))
    (hf : S.ctorFieldB s C f = true) : ∃ w, selectOf Ps (.ADTV C tps vs) f = .Ok w := by
  cases hv with
  | data hk hks _ =>
  obtain ⟨fs, hin, hfk⟩ := hD.kinds _ _ _ _ hk
  unfold LSig.ctorFieldB at hf
  replace hf := (Bool.and_eq_true_iff.mp hf).2
  split at hf
  · next cs hcs =>
    have hm := List.all_eq_true.mp hf _ (hD.shapes _ cs hcs _ _ _ hk fs hin)
    cases Ps with
    | Program _ ccs _ _ _ _ =>
    obtain ⟨s', hl⟩ := hin
    simp only [selectOf, hl]
    exact select_ok ((tupleHas_length hks).trans (fieldKinds_length hfk).symm)
      (by simpa using hm)
  · cases hf

/-- Where the field `f` of a value of an instance `s` is stuck, so is its field `g`, if the
constructors of `s` with `g` have `f` (`LSig.sibB`). -/
theorem selectOf_sib {S : LSig} {Cd : Vals} (hD : DataSig Ps S) {s f g : Id} {v : Value}
    (hv : Has S.kinds Cd (.data s) v) (hfg : S.sibB s f g = true)
    (h : selectOf Ps v f = .Stuck) : selectOf Ps v g = .Stuck := by
  cases hv with
  | data hk hks _ =>
  obtain ⟨fs, hin, hfk⟩ := hD.kinds _ _ _ _ hk
  unfold LSig.sibB at hfg
  replace hfg := (Bool.and_eq_true_iff.mp hfg).2
  split at hfg
  · next cs hcs =>
    have hm := List.all_eq_true.mp hfg _ (hD.shapes _ cs hcs _ _ _ hk fs hin)
    cases Ps with
    | Program _ ccs _ _ _ _ =>
    obtain ⟨s', hl⟩ := hin
    simp only [selectOf, hl] at h ⊢
    have hf : f ∉ fieldNames fs := fun hm => by
      obtain ⟨w, hw⟩ := select_ok ((tupleHas_length hks).trans (fieldKinds_length hfk).symm) hm
      rw [hw] at h; cases h
    have hg : g ∉ fieldNames fs := fun hg => by simp_all
    cases hs : select_field fs _ g with
    | Ok w => exact absurd (select_mem hs) hg
    | Stuck => rfl
    | OutOfFuel => exact absurd hs (select_field_ne_oof _ _ _)
  · cases hfg

/-- A disjunction of two operands as the one with another second operand, which evaluates as the
first where the first operand is false. -/
theorem feval_or2 {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b b' : Expr}
    (h : feval_boolA A G O P fuel env a = .Ok false →
      fevalA A G O P fuel env b = fevalA A G O P fuel env b') :
    fevalA A G O P fuel env (.Or [a, b]) = fevalA A G O P fuel env (.Or [a, b']) := by
  simp only [fevalA, feval_orA]
  split
  · next c hc =>
    cases c with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, dite_false, feval_boolA, h hc]
  · rfl
  · rfl

/-- Where the test that `y` is not of `C` is false, `y` is of `C`. -/
theorem feval_notIsC_false {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} {y : Expr} {C : Id}
    (h1 : feval_boolA A G O P fuel env (.Not (.IsConstructor y C)) = .Ok false) :
    ∃ tps vs, fevalA A G O P fuel env y = .Ok (.ADTV C tps vs) := by
  simp only [feval_boolA, fevalA] at h1
  cases hv : fevalA A G O P fuel env y with
  | Ok v =>
    simp only [hv] at h1
    cases v <;> simp at h1
    next d tps vs => exact ⟨tps, vs, by simp_all⟩
  | Stuck => simp [hv] at h1
  | OutOfFuel => simp [hv] at h1

/-- A disjunction of the test that `y` is not of `C` and of a let of the field `f` of `y`, whose
values are of an instance whose constructors `C` have `f`, evaluates as the disjunction with the
let inlined. -/
theorem feval_orGuardLet {A : Asm} {G : Graph} {O : Oracle} {S : LSig} [S.Selects G] {Cd : Vals}
    (hA : Inox.FLocal.ALocal A) (hD : DataSig Ps S) {fuel : Int} {env : Env}
    {y b b' : Expr} {x C f s : Id} {m : Nat}
    (hy : ∀ v, fevalA A G O Ps fuel env y = .Ok v → Has S.kinds Cd (.data s) v)
    (hf : S.ctorFieldB s C f = true)
    (hs : Inox.Simplified.substL x (.ADTSelector y f) m b = some b') :
    fevalA A G O Ps fuel env (.Or [.Not (.IsConstructor y C), .Let x (.ADTSelector y f) b]) =
      fevalA A G O Ps fuel env (.Or [.Not (.IsConstructor y C), b']) := by
  refine feval_or2 fun h1 => ?_
  obtain ⟨tps, vs, hv⟩ := feval_notIsC_false h1
  obtain ⟨w, hw⟩ := selectOf_ctorField hD (hy _ hv) hf
  have hw' : fevalA A G O Ps fuel env (.ADTSelector y f) = .Ok w := by
    rw [feval_selectS (S := S) (by simpa using (Bool.and_eq_true_iff.mp hf).1) hv, hw]
  generalize Expr.ADTSelector y f = a at hs hw' ⊢
  simp only [fevalA, hw']
  exact Inox.Simplified.substL_evalA hA hw' m b b' hs

/-- A value with a field that isn't of quotients is lowered from its own fields. -/
theorem own_of_select {S : LSig} {C : Codes} {c f : Id} {fs : List Param} {ws : List Value}
    {v : Value} (hown : ∀ c, S.quots c = false → ∀ tps vs, C.rep c tps vs = vs)
    (hfq : S.quots c = true → ∀ f ∈ fieldNames fs, S.quotf f = true) (hqf : S.quotf f = false)
    (hv : select_field fs ws f = .Ok v) {tps : List Ty} : C.rep c tps ws = ws := by
  cases hq : S.quots c with
  | false => exact hown c hq _ _
  | true => rw [hfq hq f (select_mem hv)] at hqf; cases hqf

/-- The call of the constant that names a lambda gives the lowering of the value of the lambda
with the lets around it. -/
theorem lam_eval {CT : DCodes} {Θ : List (Id × Ty)} (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    {Γ : Id → Option (Expr × LK)} {c : Id} {e : Expr} {k : LK}
    {args : List Expr} (hvar : List.Forall₂ (CapArg (S.at Θ) c Γ) ((S.at Θ).lamArgs c) args)
    {B : Int} {env env' : Env} (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT)
    (hl : (S.at Θ).NamesLam c e k) (hTy : TyOk O Θ env)
    {fuel : Int} {v : Value} (hv : feval Gs O Ps fuel env e = .Ok v) :
    Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.cmap C k v v' CT ∧
      ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
        ∀ fuel' : Int, max fuel B' ≤ fuel' →
          feval G O P fuel' env' (.FunctionInvocation c [] args) = .Ok v' := by
  obtain ⟨vs, hvs, hvsE⟩ : ∃ vs, List.Forall₂ (fun p v => ∃ w,
      lookup_var (env_vars env) p.1 = .Ok w ∧ LamArgV CT S C Cd c p.1 w v) (S.lamArgs c) vs ∧
      ∀ f : Int, B ≤ f → feval_list G O P f env' args = .Ok vs := by
    change List.Forall₂ (CapArg (S.at Θ) c Γ) (S.lamArgs c) args at hvar
    generalize S.lamArgs c = l at hvar
    induction hvar with
    | nil => exact ⟨[], .nil, fun f _ => by simp [feval_listA]⟩
    | cons hk _ ih =>
      obtain ⟨vs, h1, h2⟩ := ih
      obtain ⟨a0, k0, hk, ha⟩ := hk
      obtain ⟨w, hw, hH, w', hr, he⟩ := hΓ _ _ _ hk
      rcases capAt_spec ha with ⟨rfl, rfl⟩ | ⟨n, hK, rfl, rfl⟩
      · exact ⟨w' :: vs, .cons ⟨w, hw, hH, hr⟩ h1, fun f hfB => by
          simp only [feval_listA, he f hfB, h2 f hfB]⟩
      · cases hH with
        | @bv _ _ x hb =>
          rw [vk_prim_eq hr rfl] at he
          refine ⟨.BVV false n x :: vs, .cons ⟨_, hw, ?_⟩ h1, fun f hfB => by
            simp only [feval_listA, unsigned_of he f hfB, h2 f hfB]⟩
          rw [LamArgV, show S.lamKind c _ = _ from hK]
          exact ⟨.sbv hb, _, rfl, rfl, hb⟩
  obtain ⟨hHas, v', hvk, gc, hgc, hgcv⟩ := hLamC.lam Θ c e k hl env hTy vs hvs fuel v hv
  refine ⟨hHas, v', hvk, max B 1, fun _ => by omega, fun f' hf' => ?_⟩
  simp only [fevalA, hvsE f' (by omega)]
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
  exact hgcv

/-- The environment of the check of an invariant as a call of its function (`adtInvCall`): the
variable `q` of the value `v` is lowered to `e`, which evaluates to `v'`. -/
theorem envOk_one {K : CMap} {C : Codes} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {B : Int} {CT : DCodes} {q : Id} {e : Expr} {k : LK} {v v' : Value} {tys : List TypeBinding}
    {env' : Env} (hv : Has T Cd k v) (hvk : VK K C k v v' CT)
    (he : ∀ fuel : Int, B ≤ fuel → feval G O P fuel env' e = .Ok v') :
    EnvOk G O P K C T Cd B (bindCtx (fun _ => none) q (some (e, k))) (.Env tys [.Binding q v])
      env' CT := by
  intro z y kz hz
  simp only [bindCtx] at hz
  split at hz
  · next hzq =>
    subst hzq
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨v, by simp [env_vars, lookup_var], hv, v', hvk, he⟩
  · cases hz

/-- The call of a function on the variable of a value, which checks an invariant in `adtInvCall`. -/
theorem eval_call_var {A : Asm} {fuel : Int} {tys : List TypeBinding} {q f : Id} {tps : List Ty}
    {v : Value} :
    fevalA A G O P fuel (.Env tys [.Binding q v]) (.FunctionInvocation f tps [.Variable q]) =
      fcallA A G O P fuel f tps tys [v] := by
  simp [fevalA, feval_listA, env_vars, env_types, lookup_var]

/-- The lowered construction of variables of the values `vs'`. -/
theorem eval_ctor_vars {c' : Id} {fs' : List Param} (hP : CtorOf c' fs' P) {xs : List Id}
    {vs' : List Value} (hx : xs.Nodup) (hl : xs.length = vs'.length) {tys' : List TypeBinding}
    {l' : List Binding} {tps' : List Ty} (fuel : Int) :
    feval G O P fuel (.Env tys' (letEnv xs vs' l')) (.ADT c' tps' (xs.map .Variable)) =
      .Ok (.ADTV c' (erase_all (O.resolve_all tys' tps')) vs') := by
  simp only [fevalA, vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := fuel) (tys := tys')
    (letEnv_lookups (vs := vs') (l := l') hx hl)]
  rw [construct_of hP]
  rfl

/-- An assumption of a call is decided by the values of its arguments: alike in environments of the
same types where the arguments have the same values with any fuel. -/
theorem as_call_eq (hO : O.Sound) {env1 env2 : Env} {g : Id} {tps : List Ty}
    {args1 args2 : List Expr} {vs : List Value} (ht : env_types env1 = env_types env2)
    (h1 : ∀ n, feval_list G O P n env1 args1 = .Ok vs) (h2 : ∀ n, feval_list G O P n env2 args2 = .Ok vs) :
    (asmC G O P).as env1 (.FunctionInvocation g tps args1) =
      (asmC G O P).as env2 (.FunctionInvocation g tps args2) := by
  have e : ∀ n, ftruth G O P n env1 (.FunctionInvocation g tps args1) =
      ftruth G O P n env2 (.FunctionInvocation g tps args2) := by
    intro n
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl, Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl]
    simp only [fevalA, h1 n, h2 n, ht]
  cases h : (asmC G O P).as env1 (.FunctionInvocation g tps args1) with
  | some r =>
    obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).1 h
    exact ((Inox.FMono.asmC_as_iff hO).2 ⟨m, (e m) ▸ hm⟩).symm
  | none =>
    cases h' : (asmC G O P).as env2 (.FunctionInvocation g tps args2) with
    | none => rfl
    | some r =>
      obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).1 h'
      rw [← e m] at hm
      rw [(Inox.FMono.asmC_as_iff hO).2 ⟨m, hm⟩] at h
      cases h

/-- The assumption of `adtInvProp`, of the call of `g` on the lowered construction of the variables
`xs`, is that of the call of `g` on the variable `g` of the value of the construction. -/
theorem as_invProp (hO : O.Sound) {c' : Id} {fs' : List Param} (hP : CtorOf c' fs' P) {xs : List Id}
    {vs' : List Value} (hx : xs.Nodup) (hl : xs.length = vs'.length) {tys' : List TypeBinding}
    {l' : List Binding} {tps' : List Ty} {g : Id} :
    (asmC G O P).as (.Env tys' (letEnv xs vs' l'))
        (.FunctionInvocation g [] [.ADT c' tps' (xs.map .Variable)]) =
      (asmC G O P).as (.Env tys' [.Binding g (.ADTV c' (erase_all (O.resolve_all tys' tps')) vs')])
        (.FunctionInvocation g [] [.Variable g]) :=
  as_call_eq hO rfl (vs := [.ADTV c' (erase_all (O.resolve_all tys' tps')) vs'])
    (fun n => by simp only [feval_listA, eval_ctor_vars (l' := l') hP hx hl n])
    (fun n => by simp [fevalA, feval_listA, env_vars, lookup_var])

/-- The value that a construction of `adtInvCall` gets from its fields, before its invariant is
checked, and its lowering are of the kind of the construction. -/
theorem invCall_val (hO : O.Sound) (hC : Ctors Ps P S) {C : Codes} {Cd : Vals} {CT : DCodes}
    (hSrc : Source Gs G O Ps P S C Cd CT) {Θ : List (Id × Ty)} {env : Env} (hTy : TyOk O Θ env)
    {c c' f : Id} {tps tps' : List Ty} {tys' : List TypeBinding} {ks : List LK} {k0 : LK}
    {vs vs' : List Value} (hc : (S.at Θ).CtorAt c tps c') (hf : S.invFn c = some f)
    (hsep : S.invSep = false) (hk0 : k0 = .any ∧ SubAny ks = true ∨ ∃ s, k0 = .data s ∧
      S.kinds c (erase_all (tps.map (tyAt Θ))) = some (s, ks) ∧ boundTys Θ tps = true)
    (hks : Has S.kinds Cd (.tuple ks) (.TupleV vs)) (hvks : VKs S.cmap C ks vs vs' CT) :
    Has S.kinds Cd k0 (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) ∧
      VK S.cmap C k0 (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)
        (.ADTV c' (erase_all (O.resolve_all tys' tps')) vs') CT := by
  have hown := hSrc.own c hc.1
  have hc' := ctorAt_val hO hC hTy hc
  rcases hk0 with ⟨rfl, hp⟩ | ⟨s1, rfl, hs1, hcl⟩
  · exact ⟨.any _, vk_any.mpr (.adt hc' (by rw [hown]; exact vks_anyRs hp hvks))⟩
  · have hs1' := (congrArg (fun l => S.kinds c (erase_all l)) (resolve_all_tyAt hO hTy hcl)).trans hs1
    exact ⟨.data hs1' hks (hSrc.pre hsep hf hs1' hks), vk_data.mpr (.mk hc'
      (by rw [resolve_all_tyAt hO hTy hcl]; exact hs1) (vks_rels.mp (by rw [hown]; exact hvks)))⟩

/-- The value that a construction of `adtInvCallB` gets from its fields, before its invariant is
checked, is of the kind of the construction in `Cd.upTo`, and its lowering relates to it. -/
theorem invCallB_val (hO : O.Sound) (hC : Ctors Ps P S) {C : Codes} {Cd : Vals} {CT : DCodes}
    (hSrc : Source Gs G O Ps P S C Cd CT) {Θ : List (Id × Ty)} {env : Env} (hTy : TyOk O Θ env)
    {c c' : Id} {tps tps' : List Ty} {tys' : List TypeBinding} {ks : List LK} {k0 : LK}
    {vs vs' : List Value} (hc : (S.at Θ).CtorAt c tps c')
    (hk0 : k0 = .any ∧ SubAny ks = true ∨ ∃ s, k0 = .data s ∧
      S.kinds c (erase_all (tps.map (tyAt Θ))) = some (s, ks) ∧ boundTys Θ tps = true)
    (hks : Has S.kinds Cd (.tuple ks) (.TupleV vs)) (hvks : VKs S.cmap C ks vs vs' CT) :
    Has S.kinds (Cd.upTo S.kinds S.quots) k0 (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) ∧
      VK S.cmap C k0 (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)
        (.ADTV c' (erase_all (O.resolve_all tys' tps')) vs') CT := by
  have hown := hSrc.own c hc.1
  have hq : S.quots c = false := hc.1
  have hc' := ctorAt_val hO hC hTy hc
  rcases hk0 with ⟨rfl, hp⟩ | ⟨s1, rfl, hs1, hcl⟩
  · exact ⟨.any _, vk_any.mpr (.adt hc' (by rw [hown]; exact vks_anyRs hp hvks))⟩
  · have hs1' := (congrArg (fun l => S.kinds c (erase_all l)) (resolve_all_tyAt hO hTy hcl)).trans hs1
    refine ⟨.data hs1' (has_upTo hks) fun c2 _ _ _ _ he hq2 _ => ?_, vk_data.mpr (.mk hc'
      (by rw [resolve_all_tyAt hO hTy hcl]; exact hs1) (vks_rels.mp (by rw [hown]; exact hvks)))⟩
    cases he
    exact absurd (hq.symm.trans hq2) (by simp)
/-- An assumption of a call that holds or fails (`r`): the arguments of the call have values at some
fuel, at which the call holds or fails as `r` (`Source.lem`). -/
theorem lemma_leaf {Gs : Graph} {O : Oracle} {Ps : Program} (hO : O.Sound) {env : Env} {f : Id}
    {tps : List Ty} {es : List Expr} {r : Bool}
    (h : (asmC Gs O Ps).as env (.FunctionInvocation f tps es) = some r) : ∃ m vs,
      fevalA (asmC Gs O Ps) Gs O Ps m env (.Tuple es) = .Ok (.TupleV vs) ∧
      Inox.FMono.leafT (fcall Gs O Ps m f tps (env_types env) vs) (fun t penv =>
        if m ≤ 0 then .OutOfFuel else if Inox.FMono.propForm t then ftruth Gs O Ps (m - 1) penv t
        else .Stuck) = .Ok r := by
  obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).1 h
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl] at hm
  cases hw : fevalA (asmC Gs O Ps) Gs O Ps m env (.FunctionInvocation f tps es) with
  | Stuck => rw [hw] at hm; cases hm
  | OutOfFuel => rw [hw] at hm; cases hm
  | Ok w =>
  rw [hw] at hm
  simp only [fevalA] at hw
  split at hw
  · next vs hvs => exact ⟨m, vs, by simp only [fevalA, hvs], by rw [hw]; exact hm⟩
  · cases hw
  · cases hw

set_option maxHeartbeats 3200000 in
/-- Where an expression of the input evaluates to a value with some fuel, the expression that it
is lowered to evaluates to a value that relates to it with that fuel or more, when the variables
have their values with the fuel `B` or more, and the value is of the kind of the relation. A
lowered proposition holds where the proposition does, and fails where it does. The quantifiers
of the input are read with any assignment `A` below their truth that says no more of them than
the truth of quantifiers says of the lowered ones (`hA`). -/
theorem lowers_bothN [S.Selects Gs] [G.Reads] [S.Applies Gs] [G.Unfolds] {A : Asm} {N : Nat}
    (hO : O.Sound) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ n : Nat, n ≤ N → (∀ m < n, BothAt Gs G O Ps P S A C Cd CT m) →
      ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel : Int, fuel ≤ n → ∀ r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : UnintsOk Gs G O Ps C Cd S CT)
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : GfCalls Gs G O Ps S C Cd CT)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hLv : Inox.FMono.Lv Gs O Ps A)
    (hA : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {ps ps' : List Param}
      {ks : List LK} {gs : List (Option Id)} {b b' : Expr}, S.loose = false →
      QuantPs S.qtys Θ ps ps' ks gs → S.quants = true →
      (guardsE (param_ids ps') gs = [] ∨ (param_ids ps').Nodup) →
      Lowers (S.at Θ) (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b'
        (propK b) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ r, A env ps b = some r →
          asmC G O P env' ps' (quantBody (Inox.FMono.propForm b) (guardsE (param_ids ps') gs) b') = some r)
    (hAs : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' : Expr},
      Lowers (S.at Θ) Γ p p' (propK p) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ r, A.as env p = some r →
          (asmC G O P).as env' p' = some r) :
    ∀ n : Nat, n ≤ N → BothAt Gs G O Ps P S A C Cd CT n := by
  have hAle := hLv.le hO
  have hAl := hLv.local hO
  have hR : ∀ {e : LK}, clK S.eqSorts S.clSorts e = true →
      ElRel O Ps P fun a b => VH S.kinds Cd S.cmap C e a b CT := hSrc.keeps.el
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn' =>
  intro hnN
  have ihn : ∀ m < n, BothAt Gs G O Ps P S A C Cd CT m := fun m hm => ihn' m hm (by omega)
  have hAppI := hApp n hnN ihn
  -- the interpretations of the uninterpreted functions, with and without type arguments
  have hUnA : ∀ f θ c g, S.UnintAt f θ c g → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f θ = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        RestypOk G C Cd S CT f θ g vs r := by
    rintro f θ c g (⟨rfl, hu⟩ | hu) fuel vs r hr
    · exact hUn f c g hu fuel vs r hr
    · obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv⟩ := hUnT f θ c g hu fuel vs r hr
      obtain ⟨h1, h2⟩ := hRef.2 f θ c g hu fuel vs r hr
      exact ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, fun t ht => h1 t ht gc j hgc hgcv, h2⟩
  unfold BothAt
  intro Θ Γ e e' k h
  change LowersAt (S.at []) Θ Γ e e' k at h
  induction h with
  | var hx =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨w, h1, hk, w', hr, h2⟩ := hΓ _ _ _ hx
    simp only [fevalA, h1] at hv
    cases hv
    exact ⟨hk, w', hr, Bf, fun hu => by omega, fun f hf => h2 f (by omega)⟩
  | letIn _ _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb (max (max fuel Bf) (max fuel Ne1)) _ env'
        (envOk_letIn (envOk_mono hΓ (by omega)) hka ra (fun f hf => e1 f (by omega)))
        (tyOk_types hTy (by cases env; rfl))
        fuel hfn v hv
      exact ⟨hk, v', rv, (max Bf (max Ne1 Ne2)),
          fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => e2 f (by omega)⟩
    · cases hv
    · cases hv
  | letLet hfr _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb Bf _ _
        (envOk_letLet hΓ hfr hka ra)
        (tyOk_types hTy (by cases env; rfl))
        fuel hfn v hv
      refine ⟨hk, v', rv, (max Bf (max Ne1 Ne2)),
          fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
      simp only [fevalA, e1 f (by omega)]
      exact e2 f (by omega)
    · cases hv
    · cases hv
  | letSeq hx _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb (max (max fuel Bf) (max fuel Ne1)) _ env'
        (envOk_letIn (envOk_mono hΓ (by omega)) hka ra (fun f hf => e1 f (by omega)))
        (tyOk_types hTy (by cases env; rfl))
        fuel hfn v hv
      refine ⟨hk, v', rv, (max Bf (max Ne1 Ne2)),
          fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
      simp only [fevalA, e1 f (by omega)]
      cases env'
      exact (fevalA_bind_off Inox.FLocal.asmC_local hx _ _ _ _).trans (e2 f (by omega))
    · cases hv
    · cases hv
  | letDrop _ _ ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · exact ihb Bf _ env' (envOk_letDrop hΓ) (tyOk_types hTy (by cases env; rfl)) fuel hfn v hv
    · cases hv
    · cases hv
  | letSib hs _ _ _ _ _ ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    generalize Expr.ADTSelector _ _ = a at hs hv
    simp only [fevalA] at hv
    split at hv
    · next w hw =>
      rw [Inox.Simplified.substL_evalA hAl hw _ _ _ hs] at hv
      exact ihb Bf env env' hΓ hTy fuel hfn v hv
    · cases hv
    · cases hv
  | iteJunct hf hk hs hs' _ _ ihc iha =>
    refine ⟨?_, fun hp => by unfold iteFold at hf; split at hf <;> simp [Inox.FMono.propForm] at hf hp⟩
    replace ihc := ihc.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [iteFold_eval hf] at hv
    split at hv
    · next b hb =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ihc Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb)
      rw [vk_bool_eq r1] at e1
      split at hv
      · next hbj =>
        obtain ⟨hka, _, r2, Ne2, Ue2, e2⟩ := iha Bf env env' hΓ hTy fuel hfn _ hv
        obtain ⟨d, rfl⟩ : ∃ d, v = .BoolV d := by
          rcases hk with rfl | ⟨hk, -⟩
          · cases hka; exact ⟨_, rfl⟩
          · exact boolHead_bool hk hv
        rw [vk_bool_eq r2 (by rcases hk with rfl | ⟨-, rfl⟩ <;> rfl)] at e2
        exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
          fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
            rw [spread_append hs hs']
            simp [feval_boolA, e1 f (by omega), e2 f (by omega), hbj]⟩
      · next hbj =>
        cases hv
        exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf => by
          rw [spread_append hs hs']
          simp [feval_boolA, e1 f (by omega), hbj]⟩
    · cases hv
    · cases hv
  | selCtor hs _ ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    exact ih.1 Bf env env' hΓ hTy fuel hfn v (selAt_ok hO hC (envOk_all hΓ).has hs hv)
  | impTrue ha _ ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    exact ih.1 Bf env env' hΓ hTy fuel hfn v
      (implies_ok ((trueB_ok hO hC (envOk_all hΓ).has (at_trueB.symm.trans ha)).1 fuel) hv)
  | letSubst hs _ _ ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next w hw =>
      rw [Inox.Simplified.substL_evalA hAl hw _ _ _ hs] at hv
      exact ihb Bf env env' hΓ hTy fuel hfn v hv
    · cases hv
    · cases hv
  | int n =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.int n, _, ⟨⟨_, rfl⟩, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | bool b =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.bool b, _, ⟨⟨_, rfl⟩, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | frac n d =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    exact ⟨real_rat hv, v, vk_self (T := S.kinds) (Cd := Cd) rfl (real_rat hv),
      Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]; exact hv⟩
  | error e' k _ =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
  | bvLit s w x =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | bvSignedLit w x =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | toUnsigned _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨w, x, rfl, ha⟩ := toUnsigned_inv hv
    obtain ⟨_, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    rw [vk_prim_eq r1 rfl] at e1
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
      unsigned_of (fun f hf => e1 f (by omega))⟩
  | toSigned w0 _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨w, x, rfl, ha⟩ := toSigned_inv hv
    obtain ⟨_, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    rw [any_prim (vk_sK _ w0 r1) rfl] at e1
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
        by simp only [fevalA, e1 f (by omega)]⟩
  | sbvOf _ iha =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      cases hk
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | bv hb =>
      rw [vk_prim_eq r1 rfl] at e1
      exact ⟨.sbv hb, _, ⟨_, rfl, rfl, hb⟩, Ne1, Ue1, unsigned_of e1⟩
  | shape _ hs iha =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, -⟩ := h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      rcases shapeK_cases hs with rfl | rfl | ⟨_, _, rfl⟩ <;> cases hk
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨-, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn v hv
    have hb := shapeK_has (T := S.kinds) (Cd := Cd) (fun x a k hx => by
      obtain ⟨w, h1, h2, -⟩ := hΓ x a k hx; exact ⟨w, h1, h2⟩) hs hv
    rw [vk_primLike_eq rfl r1] at e1
    exact ⟨hb, v, vk_primLike (by rcases shapeK_cases hs with rfl | rfl | ⟨_, _, rfl⟩ <;> rfl) hb, Ne1, Ue1, e1⟩
  | opBv _ ho _ iha ihb =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, -⟩ := h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      cases hk
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨-, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨x, rfl, hx⟩ := bvOf_val ho (fun u hu => by
      obtain ⟨hk, -⟩ := ihb Bf env env' hΓ hTy fuel hfn u hu
      cases hk with
      | bv hb => exact ⟨_, rfl, hb⟩) hv
    rw [vk_primLike_eq rfl r1] at e1
    exact ⟨.bv hx, _, vk_primLike rfl (.bv (T := S.kinds) (Cd := Cd) hx), Ne1, Ue1, e1⟩
  | ofSbv _ iha =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      cases hk
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | sbv hb =>
      obtain ⟨x', h1, rfl, -⟩ := r1
      cases h1
      exact ⟨.bv hb, _, ⟨⟨_, rfl, hb⟩, rfl⟩, Ne1, Ue1, fun f hf => toSigned_ok (e1 f hf)⟩
  | bvTyped _ ht ih =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      cases hk
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨_, v', r1, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨x, rfl, hx⟩ := bvTy_sound
      (fun x y k h => (hΓ x y k h).imp fun _ h => ⟨h.1, h.2.1⟩) _ _ ht v hv
    rw [vk_primLike_eq rfl r1] at e1
    exact ⟨.bv hx, _, vk_primLike rfl (T := S.kinds) (Cd := Cd) (.bv hx), Ne1, Ue1, e1⟩
  | eqSigned _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka with
        | prim hpa =>
        cases hkb with
        | prim hpb =>
        rw [vk_prim_eq ra hpa] at e1; rw [vk_prim_eq rb hpb] at e2
        obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
        obtain ⟨wb, xb, rfl, _⟩ := toSigned_inv (e2 _ (Int.le_refl _))
        have ea := unsigned_of e1
        have eb := unsigned_of e2
        split at hv
        · next r hr =>
          cases hv
          have hr' : O.value_eq P fuel (.BVV false wa xa) (.BVV false wb xb) = .Ok r := by
            rw [← hr, hO.value_eq, hO.value_eq (P := Ps)]
            simp
          refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, ea f (by omega), eb f (by omega), hr', Inox.Bridge.value_eq_fuel hO hC.noEq f fuel]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | bin o _ _ iha ihb =>
    refine ⟨?_, fun hp => by cases o <;> simp [Inox.FMono.propForm, BvBin.e] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨va, vb, ha, hb, hv⟩ := eval_bin_inv (feval_bin o) hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    obtain ⟨pa, pb, pv⟩ := bin_args hv
    rw [any_prim (vk_opK S ra) pa] at e1; rw [any_prim (vk_opK S rb) pb] at e2
    refine ⟨.prim pv, v, ⟨pv, rfl⟩, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    rw [feval_bin, e1 f (by omega), e2 f (by omega)]
    exact hv
  | binSigned o _ _ iha ihb =>
    refine ⟨?_, fun hp => by cases o <;> simp [Inox.FMono.propForm, BvBin.e] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨va, vb, ha, hb, hv⟩ := eval_bin_inv (feval_bin o) hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    cases hka with
    | prim hpa =>
    cases hkb with
    | prim hpb =>
    rw [vk_prim_eq ra hpa] at e1; rw [vk_prim_eq rb hpb] at e2
    obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
    obtain ⟨wb, xb, rfl, _⟩ := toSigned_inv (e2 _ (Int.le_refl _))
    have ea := unsigned_of e1
    have eb := unsigned_of e2
    obtain ⟨r, rfl, hr⟩ := bin_signed hv
    refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => toSigned_ok ?_⟩
    rw [feval_bin, ea f (by omega), eb f (by omega)]
    exact hr
  | un o _ iha =>
    refine ⟨?_, fun hp => by cases o <;> simp [Inox.FMono.propForm, BvUn.e] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      obtain ⟨pa, pv⟩ := un_args hv
      rw [any_prim (vk_opK S ra) pa] at e1
      refine ⟨.prim pv, v, ⟨pv, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => ?_⟩
      rw [feval_un, e1 f (by omega)]
      exact hv
    · cases hv
    · cases hv
  | unSigned o ho _ iha =>
    refine ⟨?_, fun hp => by cases o <;> simp [Inox.FMono.propForm, BvUn.e] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | prim hpa =>
      rw [vk_prim_eq ra hpa] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      have ea := unsigned_of e1
      obtain ⟨r, rfl, hr⟩ := un_signed ho hv
      refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => toSigned_ok ?_⟩
      rw [feval_un, ea f (by omega)]
      exact hr
    · cases hv
    · cases hv
  | @narrowSigned Θ _ a a' u w0 _ hw hvu iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [show Expr.BVNarrowingCast a w0 = (BvUn.narrow w0).e a from rfl, feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | prim hpa =>
      rw [vk_prim_eq ra hpa] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      have ea := unsigned_of e1
      have hwu := widthE_val hw (ea _ (Int.le_refl _))
      subst hwu
      simp only [BvUn.f, bv_cast, bv, bv_int, dite_true] at hv
      cases hv
      refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => ?_⟩
      rw [twos_low hvu]
      apply toSigned_ok
      rw [show Expr.BVNarrowingCast a' w0 = (BvUn.narrow w0).e a' from rfl, feval_un,
        ea f (by omega)]
      simp only [BvUn.f, bv_cast, bv, bv_int]
      rfl
    · cases hv
    · cases hv
  | charLit hc =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    have hb : BvOk 16 _ := ⟨by decide, hc.1, by
      have : (2 : Int) ^ (16 : Int).toNat = 65536 := by decide
      omega⟩
    exact ⟨.char hc, _, ⟨_, rfl, rfl, hb⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | unitLit =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.unit, _, ⟨rfl, rfl⟩, Bf, fun hu => by omega,
      fun _ _ => by simp only [fevalA, feval_listA]⟩
  | bvLitW hb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.bv hb, _, ⟨⟨_, rfl, hb⟩, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | bvSignedLitW hb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.bv hb, _, ⟨⟨_, rfl, hb⟩, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | binW o _ _ iha ihb =>
    refine ⟨?_, fun hp => by cases o <;> simp [Inox.FMono.propForm, BvBin.e] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨va, vb, ha, hb, hv⟩ := eval_bin_inv (feval_bin o) hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    cases hka with
    | bv hxa =>
    cases hkb with
    | bv hxb =>
    rw [vk_prim_eq ra rfl] at e1; rw [vk_prim_eq rb rfl] at e2
    obtain ⟨r, rfl, hr⟩ := bin_bits hxa hxb.2 hv
    refine ⟨.bv hr, _, ⟨⟨_, rfl, hr⟩, rfl⟩, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    rw [feval_bin, e1 f (by omega), e2 f (by omega)]
    exact hv
  | binSignedW o _ _ iha ihb =>
    refine ⟨?_, fun hp => by cases o <;> simp [Inox.FMono.propForm, BvBin.e] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨va, vb, ha, hb, hv⟩ := eval_bin_inv (feval_bin o) hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    cases hka with
    | bv hxa =>
    cases hkb with
    | bv hxb =>
    rw [vk_prim_eq ra rfl] at e1; rw [vk_prim_eq rb rfl] at e2
    have ea := unsigned_of e1
    have eb := unsigned_of e2
    obtain ⟨r, rfl, hr⟩ := bin_signed hv
    obtain ⟨r', hre, hr'⟩ := bin_bits hxa hxb.2 hr
    cases hre
    refine ⟨.bv hr', _, ⟨⟨_, rfl, hr'⟩, rfl⟩, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => toSigned_ok ?_⟩
    rw [feval_bin, ea f (by omega), eb f (by omega)]
    exact hr
  | neutral o hn _ ih =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      cases hk
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | bv hx =>
    rw [vk_prim_eq r1 rfl] at e1
    refine ⟨.bv hx, _, ⟨⟨_, rfl, hx⟩, rfl⟩, Ne1, Ue1, fun f hf => ?_⟩
    rw [feval_bin, e1 f hf]
    simp only [fevalA]
    exact unit_bits hn hx
  | neutralSigned o hn _ ih =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      cases hk
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | bv hx =>
    rw [vk_prim_eq r1 rfl] at e1
    have ea := unsigned_of e1
    refine ⟨.bv hx, _, ⟨⟨_, rfl, hx⟩, rfl⟩, Ne1, Ue1, fun f hf => toSigned_ok ?_⟩
    rw [feval_bin, ea f hf]
    simp only [fevalA]
    exact unit_bits hn hx
  | unW o hw _ iha =>
    refine ⟨?_, fun hp => by cases o <;> simp [Inox.FMono.propForm, BvUn.e] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | bv hxa =>
      rw [vk_prim_eq ra rfl] at e1
      obtain ⟨r, rfl, hr⟩ := un_bits hw hxa hv
      refine ⟨.bv hr, _, ⟨⟨_, rfl, hr⟩, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => ?_⟩
      rw [feval_un, e1 f (by omega)]
      exact hv
    · cases hv
    · cases hv
  | unSignedW o ho _ iha =>
    refine ⟨?_, fun hp => by cases o <;> simp [Inox.FMono.propForm, BvUn.e] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | bv hxa =>
      rw [vk_prim_eq ra rfl] at e1
      have ea := unsigned_of e1
      obtain ⟨r, rfl, hr⟩ := un_signed ho hv
      obtain ⟨r', hre, hr'⟩ := un_bits (BvUn.width_flips ho _) hxa hr
      cases hre
      refine ⟨.bv hr', _, ⟨⟨_, rfl, hr'⟩, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => toSigned_ok ?_⟩
      rw [feval_un, ea f (by omega)]
      exact hr
    · cases hv
    · cases hv
  | @narrowSignedW Θ _ a a' u w0 _ hv0 hvu iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [show Expr.BVNarrowingCast a w0 = (BvUn.narrow w0).e a from rfl, feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | bv hxa =>
      rw [vk_prim_eq ra rfl] at e1
      have ea := unsigned_of e1
      simp only [BvUn.f, bv_cast, bv, bv_int, dite_true] at hv
      cases hv
      refine ⟨.bv ⟨hv0, bits_emod hv0 _⟩, _, ⟨⟨_, rfl, ⟨hv0, bits_emod hv0 _⟩⟩, rfl⟩, (max Bf Ne1),
        fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      rw [twos_low hvu]
      apply toSigned_ok
      rw [show Expr.BVNarrowingCast a' w0 = (BvUn.narrow w0).e a' from rfl, feval_un,
        ea f (by omega)]
      simp only [BvUn.f, bv_cast, bv, bv_int]
      rfl
    · cases hv
    · cases hv
  | pullIte _ ih =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      obtain ⟨w, x, h, -⟩ := toSigned_inv (e _ (Int.le_refl _))
      rcases vk_prop_any hk hR with rfl | rfl
      · obtain ⟨p', env0, rfl⟩ := any_prop hR
        cases h
      · obtain ⟨-, rfl⟩ := hR
        cases h
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    exact ⟨hk, v', r1, Ne1, Ue1, fun f hf => ite_signed (e1 f hf)⟩
  | resign _ hs iha =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      cases hk; contradiction
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | prim hp =>
    rw [vk_prim_eq r1 hp] at e1
    obtain ⟨w, x, rfl⟩ := signedOut_val hs (e1 _ (Int.le_refl _))
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
      fun f hf => toSigned_ok (toUnsigned_ok (e1 f (by omega)))⟩
  | weaken _ hs ih =>
    refine ⟨?_, ih.2⟩
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', hr, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    exact ⟨has_sub hs hk, v', vk_sub hs hr, e1⟩
  | plusInt _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vk_prim_eq ra rfl] at e1; rw [vk_prim_eq rb rfl] at e2
        simp only [arith_plus] at hv; cases hv
        refine ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega), arith_plus]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | plusZeroReal hd _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka
        cases hkb with
        | real hB =>
        rw [vk_prim_eq ra rfl] at e1; rw [vk_prim_eq rb rfl] at e2
        simp only [arith_plus] at hv
        refine ⟨real_rat hv, _, vk_self (T := S.kinds) (Cd := Cd) rfl (real_rat hv), (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega), real_zero_div hd, arith_plus, Int.mul_one, Int.zero_mul, Int.add_zero,
          real_self hB.1 hB.2, hv]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | plusZero _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vk_prim_eq ra rfl] at e1; rw [vk_prim_eq rb rfl] at e2
        simp only [arith_plus] at hv; cases hv
        refine ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega), arith_plus, Int.add_zero]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | plusZeroId _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases va <;> simp only [arith_plus, reduceCtorEq] at hv
      cases hv
      rw [any_prim (vk_zeroK S ra) rfl] at e1
      refine ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, max Bf Ne1, fun hu => by have := Ue1 hu; omega,
        fun f hf => ?_⟩
      simp only [e1 f (by omega), Int.add_zero]
    · cases hv
    · cases hv
  | plus _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨pa, pb⟩ := plus_args hv
        rw [any_prim (vk_opK S ra) pa] at e1; rw [any_prim (vk_opK S rb) pb] at e2
        refine ⟨.prim (plus_prim hv), v, ⟨(plus_prim hv), rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | minusInt _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vk_prim_eq ra rfl] at e1; rw [vk_prim_eq rb rfl] at e2
        simp only [arith_minus] at hv; cases hv
        refine ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega), arith_minus]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | minus _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨pa, pb⟩ := minus_args hv
        rw [any_prim (vk_opK S ra) pa] at e1; rw [any_prim (vk_opK S rb) pb] at e2
        refine ⟨.prim (minus_prim hv), v, ⟨(minus_prim hv), rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | timesInt _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vk_prim_eq ra rfl] at e1; rw [vk_prim_eq rb rfl] at e2
        simp only [arith_times] at hv; cases hv
        refine ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega), arith_times]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | times _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨pa, pb⟩ := times_args hv
        rw [any_prim (vk_opK S ra) pa] at e1; rw [any_prim (vk_opK S rb) pb] at e2
        refine ⟨.prim (times_prim hv), v, ⟨(times_prim hv), rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | uminusInt _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka
      rw [vk_prim_eq ra rfl] at e1
      simp only [arith_neg] at hv; cases hv
      exact ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
          by simp only [fevalA, e1 f (by omega), arith_neg]⟩
    · cases hv
    · cases hv
  | minusZeroNeg _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka
      rw [vk_prim_eq ra rfl] at e1
      simp only [arith_minus] at hv; cases hv
      exact ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
          by simp only [fevalA, e1 f (by omega), arith_neg]⟩
    · cases hv
    · cases hv
  | bv2int _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      split at hv
      · rw [vk_prim_eq ra rfl] at e1
        cases hv
        exact ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
          fun f hf => by simp only [fevalA, e1 f (by omega)]⟩
      · cases hv
    · cases hv
    · cases hv
  | bv2intSigned _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | bv hx =>
      rw [vk_prim_eq ra rfl] at e1
      have ea := unsigned_of e1
      cases hv
      exact ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => feval_signedInt hx.1 hx.2 (ea f (by omega))⟩
    · cases hv
    · cases hv
  | @int2bv Θ _ a _ w s _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next i hi =>
      have ha : fevalA A Gs O Ps fuel env a = .Ok (.IntV i) := by
        rw [feval_intA] at hi
        split at hi
        · next va hva =>
          split at hi
          · cases hi; exact hva
          · cases hi
        · cases hi
        · cases hi
      obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
      rw [vk_prim_eq ra rfl] at e1
      cases hv
      exact ⟨.prim (by simp [bv, IsPrim]), _, ⟨(by simp [bv, IsPrim]), rfl⟩, (max Bf Ne1),
        fun hu => by have := Ue1 hu; omega,
        fun f hf => by simp only [fevalA, feval_intA, e1 f (by omega)]⟩
    · cases hv
    · cases hv
  | strLit cs =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | strLitS hb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.str hb, _, ⟨⟨_, rfl, hb⟩, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | strConcatS _ _ _ ih iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨-, v', rv, rest⟩ := ih.1 Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next x hx =>
      split at hv
      · next y hy =>
        have ha := (iha.1 Bf env env' hΓ hTy fuel hfn _ (fstr_of hx)).1
        have hb := (ihb.1 Bf env env' hΓ hTy fuel hfn _ (fstr_of hy)).1
        cases hv
        have h : StrOk _ := fun c hc => (mem_append_chars hc).elim (str_bounded ha c) (str_bounded hb c)
        exact ⟨.str h, v', ⟨⟨_, rfl, h⟩, rv.2⟩, rest⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | substrS _ _ ih iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨-, v', rv, rest⟩ := ih.1 Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next x hx =>
      have ha := (iha.1 Bf env env' hΓ hTy fuel hfn _ (fstr_of hx)).1
      split at hv
      · split at hv
        · split at hv
          · cases hv
            exact ⟨.str (fun _ hc => nomatch hc), v', ⟨⟨_, rfl, fun _ hc => nomatch hc⟩, rv.2⟩, rest⟩
          · cases hv
            exact ⟨.str (fun c hc => str_bounded ha c (mem_drop_chars (mem_take_chars hc))), v',
              ⟨⟨_, rfl, fun c hc => str_bounded ha c (mem_drop_chars (mem_take_chars hc))⟩, rv.2⟩, rest⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @strConcat Θ _ a _ b _ _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next x hx =>
      split at hv
      · next y hy =>
        obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (fstr_of hx)
        obtain ⟨-, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ (fstr_of hy)
        rw [vk_prim_eq ra rfl] at e1
        rw [vk_prim_eq rb rfl] at e2
        cases hv
        exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
          fun hu => by have := Ue1 hu; have := Ue2 hu; omega,
          fun f hf => by simp only [fevalA, feval_stringA, e1 f (by omega), e2 f (by omega)]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @concatNil Θ _ a _ b _ _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next x hx =>
      split at hv
      · next y hy =>
        obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (fstr_of hx)
        obtain ⟨-, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ (fstr_of hy)
        rw [vk_prim_eq ra rfl] at e1
        rw [vk_prim_eq rb rfl] at e2
        cases hv
        exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
          fun hu => by have := Ue1 hu; have := Ue2 hu; omega,
          fun f hf => by
            simp only [fevalA, feval_stringA, e1 f (by omega), e2 f (by omega), append_nil]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @strLen Θ _ a _ _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next x hx =>
      obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (fstr_of hx)
      rw [vk_prim_eq ra rfl] at e1
      cases hv
      exact ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => by simp only [fevalA, feval_stringA, e1 f (by omega)]⟩
    · cases hv
    · cases hv
  | @substr Θ _ a _ b _ c _ _ _ _ iha ihb ihc =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    replace ihc := ihc.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next x hx =>
      split at hv
      · next i hi =>
        split at hv
        · next j hj =>
          obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (fstr_of hx)
          obtain ⟨-, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ (fint_of hi)
          obtain ⟨-, vc', rc, Ne3, Ue3, e3⟩ := ihc Bf env env' hΓ hTy fuel hfn _ (fint_of hj)
          rw [vk_prim_eq ra rfl] at e1
          rw [vk_prim_eq rb rfl] at e2
          rw [vk_prim_eq rc rfl] at e3
          have hp : IsPrim v = true := by split at hv <;> (cases hv; rfl)
          exact ⟨.prim hp, _, ⟨hp, rfl⟩, (max Bf (max Ne1 (max Ne2 Ne3))),
            fun hu => by have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega,
            fun f hf => by
              simp only [fevalA, feval_stringA, feval_intA, e1 f (by omega), e2 f (by omega),
                e3 f (by omega)]
              exact hv⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @int2bvSigned Θ _ a _ w _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next i hi =>
      have ha : fevalA A Gs O Ps fuel env a = .Ok (.IntV i) := by
        rw [feval_intA] at hi
        split at hi
        · next va hva =>
          split at hi
          · cases hi; exact hva
          · cases hi
        · cases hi
        · cases hi
      obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
      rw [vk_prim_eq ra rfl] at e1
      cases hv
      exact ⟨.prim (by simp [bv, IsPrim]), _, ⟨(by simp [bv, IsPrim]), rfl⟩, (max Bf Ne1),
        fun hu => by have := Ue1 hu; omega,
        fun f hf => by simp only [fevalA, feval_intA, e1 f (by omega), bv]⟩
    · cases hv
    · cases hv
  | uminus _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      rw [any_prim (vk_opK S ra) (neg_args hv)] at e1
      exact ⟨.prim (neg_prim hv), v, ⟨(neg_prim hv), rfl⟩,
        (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => by simp only [fevalA, e1 f (by omega)]; exact hv⟩
    · cases hv
    · cases hv
  | ratNeg _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      rw [vk_prim_eq ra (neg_args hv)] at e1
      exact ⟨neg_rat hv hka, v, vk_self rfl (neg_rat hv hka),
        (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => by simp only [fevalA, e1 f (by omega)]; exact hv⟩
    · cases hv
    · cases hv
  | ratBin _ ho _ _ ih iha ihb =>
    refine ⟨?_, fun hp => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      obtain ⟨-, v', rv, rest⟩ := ih.1 Bf env env' hΓ hTy fuel hfn v hv
      cases rv.2
      obtain ⟨va, vb, ha, hb, hr⟩ := fevalA_ratBin (T := (S.at Θ).kinds) (Cd := Cd) ho hv
      have hh := hr (iha.1 Bf env env' hΓ hTy fuel hfn va ha).1
        (ihb.1 Bf env env' hΓ hTy fuel hfn vb hb).1
      exact ⟨hh, v, vk_self rfl hh, rest⟩
    · rw [ratBinOf_prop ho] at hp; cases hp
  | timesOneReal hd _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka
        cases hkb with
        | real hB =>
        rw [vk_prim_eq ra rfl] at e1; rw [vk_prim_eq rb rfl] at e2
        simp only [arith_times] at hv
        refine ⟨real_rat hv, _, vk_self (T := S.kinds) (Cd := Cd) rfl (real_rat hv), (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega), real_self_div hd, arith_times, Int.mul_one,
          real_self hB.1 hB.2, hv]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | timesOne _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vk_prim_eq ra rfl] at e1; rw [vk_prim_eq rb rfl] at e2
        simp only [arith_times] at hv; cases hv
        refine ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega), arith_times, Int.mul_one]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | divInt _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vk_prim_eq ra rfl] at e1; rw [vk_prim_eq rb rfl] at e2
        simp only [arith_div] at hv
        split at hv
        · cases hv
        · cases hv
          refine ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), arith_div]
          simp_all
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | modInt _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vk_prim_eq ra rfl] at e1; rw [vk_prim_eq rb rfl] at e2
        simp only [arith_mod] at hv
        split at hv
        · cases hv
        · cases hv
          refine ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), arith_mod]
          simp_all
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | remInt _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vk_prim_eq ra rfl] at e1; rw [vk_prim_eq rb rfl] at e2
        simp only [arith_rem] at hv
        split at hv
        · cases hv
        · cases hv
          refine ⟨.int _, _, ⟨⟨_, rfl⟩, rfl⟩, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), arith_rem]
          simp_all
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | div _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨pa, pb⟩ := div_args hv
        rw [any_prim (vk_opK S ra) pa] at e1; rw [any_prim (vk_opK S rb) pb] at e2
        refine ⟨.prim (div_prim hv), v, ⟨(div_prim hv), rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | rem _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨pa, pb⟩ := rem_args hv
        rw [any_prim (vk_opK S ra) pa] at e1; rw [any_prim (vk_opK S rb) pb] at e2
        refine ⟨.prim (rem_prim hv), v, ⟨(rem_prim hv), rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | mod _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨pa, pb⟩ := mod_args hv
        rw [any_prim (vk_opK S ra) pa] at e1; rw [any_prim (vk_opK S rb) pb] at e2
        refine ⟨.prim (mod_prim hv), v, ⟨(mod_prim hv), rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | cmpChar ho he _ _ iha ihb =>
    refine ⟨?_, fun hp => by subst he; cases ho <;> simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    subst he
    obtain ⟨va, vb, ha, hb⟩ := cmpE_operands ho hv
    obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨_, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    obtain ⟨x, rfl, rfl, hx⟩ := ra
    obtain ⟨y, rfl, rfl, hy⟩ := rb
    obtain ⟨r, rfl, hr⟩ := cmpE_char ho ha hb hv
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
      fun hu => by have := Ue1 hu; have := Ue2 hu; omega,
      fun f hf => hr (e1 f (by omega)) (e2 f (by omega))⟩
  | lt _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        split at hv
        · next r hr =>
          cases hv
          open Classical in
          have hp : IsPrim va = true ∧ IsPrim vb = true := by
            first
              | exact lt_args hr
          rw [any_prim (vk_opK S ra) hp.1] at e1; rw [any_prim (vk_opK S rb) hp.2] at e2
          refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hr]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | gt _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        split at hv
        · next r hr =>
          cases hv
          have hp : IsPrim va = true ∧ IsPrim vb = true := by
            exact (lt_args hr).symm
          rw [any_prim (vk_opK S ra) hp.1] at e1; rw [any_prim (vk_opK S rb) hp.2] at e2
          refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hr]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | le _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        split at hv
        · next r hr =>
          cases hv
          have hp : IsPrim va = true ∧ IsPrim vb = true := by
            exact le_args hr
          rw [any_prim (vk_opK S ra) hp.1] at e1; rw [any_prim (vk_opK S rb) hp.2] at e2
          refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hr]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | ge _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        split at hv
        · next r hr =>
          cases hv
          have hp : IsPrim va = true ∧ IsPrim vb = true := by
            exact (le_args hr).symm
          rw [any_prim (vk_opK S ra) hp.1] at e1; rw [any_prim (vk_opK S rb) hp.2] at e2
          refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hr]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @member Θ _ a a' t t' A0 e hok _ _ iha iht =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace iht := iht.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next sv hsv =>
        split at hv
        · next r hr =>
          cases hv
          obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
          simp only [feval_setA] at hsv
          split at hsv
          · next w hw =>
            split at hsv
            · next A xs =>
              cases hsv
              obtain ⟨hsw, w', rs, Ne2, Ue2, e2⟩ := iht Bf env env' hΓ hTy fuel hfn _ hw
              cases w' <;> simp only [VK] at rs
              next A' xs' =>
              simp only [set_elems] at hr
              have hc := (hR (LSig.clOk_cl hok)).contains hO ⟨hka, ra⟩ (set_vh hsw rs) hr
              refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
                  fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hc, Inox.Bridge.set_contains_fuel hO hC.noEq f fuel]
            · cases hsv
          · cases hsv
          · cases hsv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @subset Θ _ a a' b b' A0 B0 e hok _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next sa hsa =>
      split at hv
      · next sb hsb =>
        split at hv
        · next r hr =>
          cases hv
          simp only [feval_setA] at hsa hsb
          split at hsa
          · next wa hwa =>
            split at hsa
            · next A xs =>
              cases hsa
              split at hsb
              · next wb hwb =>
                split at hsb
                · next B ys =>
                  cases hsb
                  obtain ⟨hsa', wa', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hwa
                  obtain ⟨hsb', wb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hwb
                  cases wa' <;> simp only [VK] at ra
                  next A' xs' =>
                  cases wb' <;> simp only [VK] at rb
                  next B' ys' =>
                  simp only [set_elems] at hr
                  replace hr := (hR (LSig.clOk_cl hok)).subset hO (set_vh hsa' ra) (set_vh hsb' rb) hr
                  refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
                    fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
                  simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, Inox.Bridge.subset_fuel hO hC.noEq f fuel]
                  rw [hr]
                · cases hsb
              all_goals cases hsb
            · cases hsa
          all_goals cases hsa
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @eqKept Θ _ a a' b b' k hk _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        split at hv
        · next r hr =>
          cases hv
          have hr' := eq_kept hO hSrc.keeps (LSig.eqOk_eq hk) ⟨hka, ra⟩ ⟨hkb, rb⟩ hr
          refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hr',
            Inox.Bridge.value_eq_fuel hO hC.noEq f fuel]
        all_goals cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @foldSet Θ _ t t' es es1' es' A0 e B hok hf hB hBo _ hf' h1 h2 _ ih =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      cases hk
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨vs, A, xs, hl, rfl, hxs⟩ := flat_eval hO t hf hv
    obtain ⟨hks, tv', rt, Ne1, Ue1, e1⟩ :=
      ih Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hl])
    obtain ⟨vs1', rfl, hvks⟩ := vk_tuple_inv rt
    have hpm := pw_pm (pw_of_vks hks hvks)
    have hvs := pm_has hpm
    have h0 := eval_tuple_inv (e1 (max fuel Ne1) (Int.le_refl _))
    obtain ⟨ws, hw1, hw2, hw3⟩ := list_sub h0 es' h1
    have hpw : Pm (fun a b => VH S.kinds Cd S.cmap C e a b CT) vs ws := by
      refine ⟨fun x hx => ?_, fun w hw => hpm.2 w (hw1 w hw)⟩
      obtain ⟨w', hw', r⟩ := hpm.1 x hx
      obtain ⟨y, hy, hye⟩ := list_unpick h0 w' hw'
      obtain ⟨w, hw, hwe⟩ := hw3 y (h2 y hy)
      rw [hye] at hwe
      cases hwe
      exact ⟨w', hw, r⟩
    obtain ⟨A', zs, hzs, hev⟩ := flat_low hO hC.noEq (G := G) (env := env') t' hf'
      ((hR hok).eqOk (fuel := fuel) hpw.2)
    have hr := (hR hok).setOf hpw hxs hzs
    obtain ⟨A2, xs2, h2, hA2, hn2, hc2⟩ := flat_eval_ok hO hSrc.keeps.coll t hf hB hv
    cases h2
    refine ⟨.mset (fun x hx => hvs x (hxs.1 x hx)) (hA2 ▸ storedAt_resolve hO hTy hBo) hn2 hc2,
      .SetV A' zs, ?_, Ne1, Ue1,
      fun f hf => hev f (hw2 f (eval_tuple_inv (e1 f hf)))⟩
    simp only [VK]
    exact pm_vk hr
  | @setAdd Θ _ t t' a a' A0 e hok _ _ iht iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iht := iht.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next sv hsv =>
      split at hv
      · next va ha =>
        split at hv
        · next ys hys =>
          cases hv
          obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
          simp only [feval_setA] at hsv
          split at hsv
          · next w hw =>
            split at hsv
            · next A xs =>
              cases hsv
              obtain ⟨hsw, w', rs, Ne2, Ue2, e2⟩ := iht Bf env env' hΓ hTy fuel hfn _ hw
              cases w' <;> simp only [VK] at rs
              next A' xs' =>
              obtain ⟨hxs, hA, hn, hcx⟩ := has_set_inv hsw
              simp only [set_elems] at hys
              obtain ⟨ys', hys', hy⟩ :=
                (hR hok).insert (fuel := fuel) hO (set_vh hsw rs) ⟨hka, ra⟩ hys
              simp only [set_with]
              refine ⟨.mset (pm_has hy) hA (set_insert_pd hO.toSoundRest hn hys)
                  (hSrc.keeps.coll.insert hO hys hcx), .SetV A' ys', by
                  simp only [VK]; exact pm_vk hy,
                (max Bf (max Ne1 Ne2)),
                fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hys',
                set_with, Inox.Bridge.set_insert_fuel hO hC.noEq f fuel]
            · cases hsv
          all_goals cases hsv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @setUnion Θ _ a a' b b' A0 B0 e hok _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next sa hsa =>
      split at hv
      · next sb hsb =>
        split at hv
        · next zs hzs =>
          cases hv
          simp only [feval_setA] at hsa hsb
          split at hsa
          · next wa hwa =>
            split at hsa
            · next A xs =>
              cases hsa
              split at hsb
              · next wb hwb =>
                split at hsb
                · next B ys =>
                  cases hsb
                  obtain ⟨hsa', wa', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hwa
                  obtain ⟨hsb', wb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hwb
                  cases wa' <;> simp only [VK] at ra
                  next A' xs' =>
                  cases wb' <;> simp only [VK] at rb
                  next B' ys' =>
                  obtain ⟨hxa, hA, hn, hcx⟩ := has_set_inv hsa'
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    (hR hok).insert_all hO (set_vh hsa' ra) (set_vh hsb' rb) hzs
                  simp only [set_with]
                  refine ⟨.mset (pm_has hz) hA (set_insert_all_pd hO.toSoundRest hn hzs)
                      (hSrc.keeps.coll.insert_all hO hzs hcx), .SetV A' zs', by
                      simp only [VK]; exact pm_vk hz,
                    (max Bf (max Ne1 Ne2)),
                    fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
                  simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hzs',
                    set_with, Inox.Bridge.set_insert_all_fuel hO hC.noEq f fuel]
                · cases hsb
              all_goals cases hsb
            · cases hsa
          all_goals cases hsa
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @setInter Θ _ a a' b b' A0 B0 e hok _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next sa hsa =>
      split at hv
      · next sb hsb =>
        split at hv
        · next zs hzs =>
          cases hv
          simp only [feval_setA] at hsa hsb
          split at hsa
          · next wa hwa =>
            split at hsa
            · next A xs =>
              cases hsa
              split at hsb
              · next wb hwb =>
                split at hsb
                · next B ys =>
                  cases hsb
                  obtain ⟨hsa', wa', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hwa
                  obtain ⟨hsb', wb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hwb
                  cases wa' <;> simp only [VK] at ra
                  next A' xs' =>
                  cases wb' <;> simp only [VK] at rb
                  next B' ys' =>
                  obtain ⟨hxa, hA, hn, hcx⟩ := has_set_inv hsa'
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    (hR (LSig.clOk_cl hok)).filter (fuel := fuel) hO (set_vh hsa' ra) (set_vh hsb' rb) hzs
                  simp only [set_with]
                  refine ⟨.mset (pm_has hz) hA (set_filter_pd hn hzs)
                      (hSrc.keeps.coll.filter hO hzs hcx), .SetV A' zs', by
                      simp only [VK]; exact pm_vk hz,
                    (max Bf (max Ne1 Ne2)),
                    fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
                  simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hzs',
                    set_with, Inox.Bridge.set_filter_fuel hO hC.noEq f fuel]
                · cases hsb
              all_goals cases hsb
            · cases hsa
          all_goals cases hsa
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @setDiff Θ _ a a' b b' A0 B0 e hok _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next sa hsa =>
      split at hv
      · next sb hsb =>
        split at hv
        · next zs hzs =>
          cases hv
          simp only [feval_setA] at hsa hsb
          split at hsa
          · next wa hwa =>
            split at hsa
            · next A xs =>
              cases hsa
              split at hsb
              · next wb hwb =>
                split at hsb
                · next B ys =>
                  cases hsb
                  obtain ⟨hsa', wa', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hwa
                  obtain ⟨hsb', wb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hwb
                  cases wa' <;> simp only [VK] at ra
                  next A' xs' =>
                  cases wb' <;> simp only [VK] at rb
                  next B' ys' =>
                  obtain ⟨hxa, hA, hn, hcx⟩ := has_set_inv hsa'
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    (hR (LSig.clOk_cl hok)).filter (fuel := fuel) hO (set_vh hsa' ra) (set_vh hsb' rb) hzs
                  simp only [set_with]
                  refine ⟨.mset (pm_has hz) hA (set_filter_pd hn hzs)
                      (hSrc.keeps.coll.filter hO hzs hcx), .SetV A' zs', by
                      simp only [VK]; exact pm_vk hz,
                    (max Bf (max Ne1 Ne2)),
                    fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
                  simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hzs',
                    set_with, Inox.Bridge.set_filter_fuel hO hC.noEq f fuel]
                · cases hsb
              all_goals cases hsb
            · cases hsa
          all_goals cases hsa
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @mapApply Θ _ m m' x x' A0 B0 kk w hok _ _ ihm ihx =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihm := ihm.1
    replace ihx := ihx.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next mv hm =>
      split at hv
      · next xv hx =>
        split at hv
        · next A B xs d =>
          obtain ⟨hkm, mv', rm, Ne1, Ue1, e1⟩ := ihm Bf env env' hΓ hTy fuel hfn _ hm
          obtain ⟨hkx, xv', rx, Ne2, Ue2, e2⟩ := ihx Bf env env' hΓ hTy fuel hfn xv hx
          cases mv' <;> try (simp only [VK] at rm; done)
          next A' B' xs' d' =>
          obtain ⟨_, hg, hr⟩ := hSrc.keeps.get hok hkm rm ⟨hkx, rx⟩ hv
          refine ⟨hr.1, _, hr.2, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hg, Inox.Bridge.map_get_fuel hO hC.noEq f fuel]
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @mapUpdated Θ _ m m' x x' y y' A0 B0 kk w hok _ _ _ ihm ihx ihy =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihm := ihm.1
    replace ihx := ihx.1
    replace ihy := ihy.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next mv hm =>
      split at hv
      · next xv hx =>
        split at hv
        · next yv hy =>
          split at hv
          · next A B xs d =>
            split at hv
            · next ys hys =>
              cases hv
              obtain ⟨hkm, mv', rm, Ne1, Ue1, e1⟩ := ihm Bf env env' hΓ hTy fuel hfn _ hm
              obtain ⟨hkx, xv', rx, Ne2, Ue2, e2⟩ := ihx Bf env env' hΓ hTy fuel hfn xv hx
              obtain ⟨hky, yv', ry, Ne3, Ue3, e3⟩ := ihy Bf env env' hΓ hTy fuel hfn yv hy
              cases mv' <;> try (simp only [VK] at rm; done)
              next A' B' xs' d' =>
              obtain ⟨hh, ys', hys', hr⟩ := hSrc.keeps.put hok hkm rm ⟨hkx, rx⟩ ⟨hky, ry⟩ hys
              refine ⟨hh, _, hr, (max Bf (max Ne1 (max Ne2 Ne3))),
                fun hu => by have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega,
                fun f hf => ?_⟩
              simp only [fevalA, e1 f (by omega), e2 f (by omega), e3 f (by omega), hys', Inox.Bridge.map_put_fuel hO hC.noEq f fuel]
            all_goals cases hv
          cases hv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @mapMerge Θ _ t t' a a' b b' A0 B0 A9 B9 A8 kk w g tps hg hkk hwk htab htab1 _ _ _ iht iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iht := iht.1
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next ks hks =>
      split at hv
      · next m1 hm1 =>
        split at hv
        · next m2 hm2 =>
          split at hv
          · next A1 B1 xs d1 =>
            split at hv
            · next kt vt ys d2 =>
              split at hv
              · next rest hrest =>
                split at hv
                · next zs hzs =>
                  cases hv
                  simp only [feval_setA] at hks
                  split at hks
                  · next u hu =>
                    split at hks
                    · next A xs0 =>
                      cases hks
                      obtain ⟨hu0, u', ru, Ne1, Ue1, e1⟩ := iht Bf env env' hΓ hTy fuel hfn _ hu
                      obtain ⟨h10, m1', r1, Ne2, Ue2, e2⟩ := iha Bf env env' hΓ hTy fuel hfn _ hm1
                      obtain ⟨h20, m2', r2, Ne3, Ue3, e3⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hm2
                      cases u' <;> simp only [VK] at ru
                      next A' xs0' =>
                      cases m1' <;> try (simp only [VK] at r1; done)
                      next A1' B1' xs' d1' =>
                      cases m2' <;> try (simp only [VK] at r2; done)
                      next kt' vt' ys' d2' =>
                      simp only [set_elems] at hrest hzs
                      obtain ⟨hh, rest', zs', hrest', hzs', rz⟩ := hSrc.keeps.merge (elK_of_key hkk)
                        (by simp [tabAt, htab1]) (set_vh hu0 ru)
                        h10 r1 h20 r2 hrest hzs
                      have hm : mergeRes O P fuel (.SetV A' xs0') (.MapV A1' B1' xs' d1')
                          (.MapV kt' vt' ys' d2') = .Ok (.MapV kt' vt' zs' d2') := by
                        simp only [mergeRes, set_elems, hrest', hzs']
                      refine ⟨hh, _, rz, max (max Bf (max Ne1 (max Ne2 Ne3))) 2,
                        fun hu => by have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega,
                        fun f hf => ?_⟩
                      simp only [fevalA, feval_listA, e1 f (by omega), e2 f (by omega),
                        e3 f (by omega)]
                      exact hMerge.1 g kk hg w _ _ _ _ hkk hwk ⟨_, _, .SetV A xs0, vk_all (by simpa only [VK] using ru)⟩
                        ⟨_, _, .MapV A1 B1 xs d1, vk_all (vk_mmap_none htab1 r1)⟩
                        ⟨_, _, .MapV kt vt ys d2, vk_all (vk_mmap_none htab r2)⟩ fuel hm f
                        (by omega) _ _
                    · cases hks
                  · cases hks
                  · cases hks
                · cases hv
                · cases hv
              · cases hv
              · cases hv
            · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @constMap Θ _ d d' K V A0 B0 kk w g tps hg hK hV hkt _ ihd =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihd := ihd.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA, feval_map_entriesA] at hv
    split at hv
    · next dv hd =>
      cases hv
      obtain ⟨hkd, dv', rd, Ne1, Ue1, e1⟩ := ihd Bf env env' hΓ hTy fuel hfn dv hd
      obtain ⟨A', B', hA', hc⟩ := hMerge.2.1 g hg dv' tps (env_types env')
      have ht : S.cmap.KeyTag A0 A' := by
        have hkt : (S.constKey g).any (S.keyTyB A0) = true := hkt
        cases hck : S.constKey g with
        | none => simp [hck] at hkt
        | some K' =>
          rw [hck, Option.any_some] at hkt
          rw [hA' K' hck]; exact LSig.keyTag_of_keyTyB hkt
      refine ⟨.mmap (fun a b h => by simp at h) (fun a b h => by simp at h) hkd
          (storedAt_resolve hO hTy hK) (storedAt_resolve hO hTy hV) rfl hSrc.keeps.coll.nil,
        .MapV A' B' [] dv', vk_nil_map ht rd, max (max Bf Ne1) 2,
        fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      simp only [fevalA, feval_listA, e1 f (by omega)]
      exact hc f (by omega)
    · cases hv
    · cases hv
  | @finiteMapCons Θ _ ps d x y m' x' y' K V A0 B0 kk w hok _ _ _ _ ihm ihx ihy =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihm := ihm.1
    replace ihx := ihx.1
    replace ihy := ihy.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next ys hys =>
      split at hv
      · next dv hd =>
        cases hv
        obtain ⟨xs, xv, yv, hxs, hx, hy, hput⟩ := feval_map_entriesA_append hys
        have hm : fevalA A Gs O Ps fuel env (.FiniteMap ps d K V) =
            .Ok (.MapV (O.resolve (env_types env) K) (O.resolve (env_types env) V) xs dv) := by
          simp only [fevalA, hxs, hd]
        obtain ⟨hkm, mv', rm, Ne1, Ue1, e1⟩ := ihm Bf env env' hΓ hTy fuel hfn _ hm
        obtain ⟨hkx, xv', rx, Ne2, Ue2, e2⟩ := ihx Bf env env' hΓ hTy fuel hfn xv hx
        obtain ⟨hky, yv', ry, Ne3, Ue3, e3⟩ := ihy Bf env env' hΓ hTy fuel hfn yv hy
        cases mv' <;> try (simp only [VK] at rm; done)
        next A' B' xs' d' =>
        obtain ⟨hh, ys', hys', hr⟩ := hSrc.keeps.put hok hkm rm ⟨hkx, rx⟩ ⟨hky, ry⟩ hput
        refine ⟨hh, _, hr, max Bf (max Ne1 (max Ne2 Ne3)),
          fun hu => by have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega,
          fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega), e3 f (by omega), hys',
          Inox.Bridge.map_put_fuel hO hC.noEq f fuel]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | fpLit hb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    have hbt : FpBits _ _ _ := ⟨hb.2, FpCanon.canon_canonical⟩
    exact ⟨.fp hbt.1 hbt.2, _, ⟨_, rfl, rfl, hbt⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | rmLit m =>
    refine ⟨?_, fun hp => by cases m <;> simp [Inox.FMono.propForm, rmExpr] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hm : v = .RoundingModeV m := by
      cases m <;> simp only [rmExpr, fevalA] at hv <;> cases hv <;> rfl
    subst hm
    exact ⟨.rm m, _, ⟨m, rfl, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | @fpCmp Θ _ c es ss g tps a a' b b' hg _ _ iha ihb =>
    refine ⟨?_, fun hp => by cases c <;> simp [Inox.FMono.propForm, FpCmp.expr] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [fevalA_cmp] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨-, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨x, rfl, rfl, -⟩ := ra
        obtain ⟨y, rfl, rfl, -⟩ := rb
        obtain ⟨r, rfl⟩ := fpCmp_bool hv
        refine ⟨.bool r, _, ⟨⟨_, rfl⟩, rfl⟩, max Bf (max (max Ne1 Ne2) 2),
          fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, feval_listA, e1 f (by omega), e2 f (by omega)]
        rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @fpCls Θ _ c es ss g tps a a' hg _ iha =>
    refine ⟨?_, fun hp => by cases c <;> simp [Inox.FMono.propForm, fpClassExpr] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [fevalA_cls] at hv
    split at hv
    · next va ha =>
      obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      obtain ⟨x, rfl, rfl, -⟩ := ra
      obtain ⟨r, rfl⟩ := fp_class_bool hv
      refine ⟨.bool r, _, ⟨⟨_, rfl⟩, rfl⟩, max Bf (max Ne1 2),
        fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      simp only [fevalA, feval_listA, e1 f (by omega)]
      rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
      exact hv
    · cases hv
    · cases hv
  | @fpUn Θ _ u es ss g tps a a' hg hes _ iha =>
    refine ⟨?_, fun hp => by cases u <;> simp [Inox.FMono.propForm, FpU.expr] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨e0, s0, x, ha, rfl⟩ := fevalA_un_ok hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨x', hx', rfl, -⟩ := ra
    cases hx'
    have hr := fp_res hes (fpU_range (u := u) hes (fp_arg hes (fp_has hka)))
    have hbt : FpBits _ _ _ := ⟨hr, fpU_canon hes⟩
    refine ⟨.fp hbt.1 hbt.2, _, ⟨_, rfl, rfl, hbt⟩, max Bf (max Ne1 2),
      fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    exact fpBits_ok hes hr
  | @fpBin Θ _ o es ss g tps a a' b b' hg hes _ _ iha ihb =>
    refine ⟨?_, fun hp => by cases o <;> simp [Inox.FMono.propForm, FpB.expr] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨va, vb, ha, hb, hv⟩ := fevalA_bin_ok hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hb
    obtain ⟨x, rfl, rfl, -⟩ := ra
    obtain ⟨y, rfl, rfl, -⟩ := rb
    obtain ⟨e0, s0, x0, y0, hx0, hy0, rfl⟩ := fp_binary_ok hv
    cases hx0
    cases hy0
    have hr := fp_res hes (FpRange.fp_op_range (op := o.op) (rm := .RNE) hes.1 hes.2
      (fp_arg hes (fp_has hka)) (fp_arg hes (fp_has hkb)))
    have hbt : FpBits _ _ _ := ⟨hr, FpCanon.fp_op_canon hes.1 hes.2⟩
    refine ⟨.fp hbt.1 hbt.2, _, ⟨_, rfl, rfl, hbt⟩, max Bf (max (max Ne1 Ne2) 2),
      fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e1 f (by omega), e2 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    exact fpBits_ok hes hr
  | @fpRUn Θ _ u es ss g tps r r' a a' hg hes _ _ ihr iha =>
    refine ⟨?_, fun hp => by cases u <;> simp [Inox.FMono.propForm, FpRU.expr] at hp⟩
    replace ihr := ihr.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨m, e0, s0, x, hrm, ha, rfl⟩ := fevalA_run_ok hv
    obtain ⟨-, vr', rr, Ne0, Ue0, e0'⟩ := ihr Bf env env' hΓ hTy fuel hfn _ hrm
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨m', hm', rfl⟩ := rr
    cases hm'
    obtain ⟨x', hx', rfl, -⟩ := ra
    cases hx'
    have hr := fp_res hes (fpRU_range (u := u) (m := m) hes (fp_arg hes (fp_has hka)))
    have hbt : FpBits _ _ _ := ⟨hr, fpRU_canon hes⟩
    refine ⟨.fp hbt.1 hbt.2, _, ⟨_, rfl, rfl, hbt⟩, max Bf (max (max Ne0 Ne1) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode]
    exact fpBits_ok hes hr
  | @fpRBin Θ _ o es ss g tps r r' a a' b b' hg hes _ _ _ ihr iha ihb =>
    refine ⟨?_, fun hp => by cases o <;> simp [Inox.FMono.propForm, FpRB.expr] at hp⟩
    replace ihr := ihr.1
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨m, va, vb, hrm, ha, hb, hv⟩ := fevalA_rbin_ok hv
    obtain ⟨-, vr', rr, Ne0, Ue0, e0'⟩ := ihr Bf env env' hΓ hTy fuel hfn _ hrm
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hb
    obtain ⟨m', hm', rfl⟩ := rr
    cases hm'
    obtain ⟨x, rfl, rfl, -⟩ := ra
    obtain ⟨y, rfl, rfl, -⟩ := rb
    obtain ⟨e0, s0, x0, y0, hx0, hy0, rfl⟩ := fp_binary_ok hv
    cases hx0
    cases hy0
    have hr := fp_res hes (FpRange.fp_op_range (op := o.op) (rm := m) hes.1 hes.2
      (fp_arg hes (fp_has hka)) (fp_arg hes (fp_has hkb)))
    have hbt : FpBits _ _ _ := ⟨hr, FpCanon.fp_op_canon hes.1 hes.2⟩
    refine ⟨.fp hbt.1 hbt.2, _, ⟨_, rfl, rfl, hbt⟩, max Bf (max (max Ne0 (max Ne1 Ne2)) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega), e2 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode]
    exact fpBits_ok hes hr
  | @fpFma Θ _ es ss g tps r r' a a' b b' c c' hg hes _ _ _ _ ihr iha ihb ihc =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihr := ihr.1
    replace iha := iha.1
    replace ihb := ihb.1
    replace ihc := ihc.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨m, e0, s0, x, y, z, hrm, ha, hb, hc, rfl⟩ := fevalA_fma_ok hv
    obtain ⟨-, vr', rr, Ne0, Ue0, e0'⟩ := ihr Bf env env' hΓ hTy fuel hfn _ hrm
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hb
    obtain ⟨hkc, vc', rc, Ne3, Ue3, e3⟩ := ihc Bf env env' hΓ hTy fuel hfn _ hc
    obtain ⟨m', hm', rfl⟩ := rr
    cases hm'
    obtain ⟨x', hx', rfl, -⟩ := ra
    cases hx'
    obtain ⟨y', hy', rfl, -⟩ := rb
    cases hy'
    obtain ⟨z', hz', rfl, -⟩ := rc
    cases hz'
    have hr := fp_res hes (FpRange.fp_fma_range (rm := m) (x := x) (y := y) hes.1 hes.2
      (fp_arg hes (fp_has hkc)))
    have hbt : FpBits _ _ _ := ⟨hr, FpCanon.fp_fma_canon hes.1 hes.2⟩
    refine ⟨.fp hbt.1 hbt.2, _, ⟨_, rfl, rfl, hbt⟩, max Bf (max (max (max Ne0 Ne1) (max Ne2 Ne3)) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega,
      fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega), e2 f (by omega),
      e3 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode]
    exact fpBits_ok hes hr
  | @fpCast Θ _ es ss e2 s2 g tps r r' a a' hg hes _ _ ihr iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihr := ihr.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨m, va, x, hrm, ha, hc, rfl⟩ := fevalA_cast_ok hv
    obtain ⟨-, vr', rr, Ne0, Ue0, e0'⟩ := ihr Bf env env' hΓ hTy fuel hfn _ hrm
    obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨m', hm', rfl⟩ := rr
    cases hm'
    obtain ⟨y, rfl, rfl, -⟩ := ra
    have hr := fp_res hes (FpRange.fp_cast_range hes.1 hes.2 (fun _ _ h => by cases h) hc)
    have hbt : FpBits _ _ _ := ⟨hr, FpCanon.fp_cast_canon hes.1 hes.2 (fun _ _ h => by cases h) hc⟩
    refine ⟨.fp hbt.1 hbt.2, _, ⟨_, rfl, rfl, hbt⟩, max Bf (max (max Ne0 Ne1) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode, fpCastBits, hc]
    exact fpBits_ok hes hr
  | @fpOfBv Θ _ sg w es ss g tps r r' a a' hg hes _ _ ihr iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihr := ihr.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨m, va, x, hrm, ha, hc, rfl⟩ := fevalA_cast_ok hv
    obtain ⟨-, vr', rr, Ne0, Ue0, e0'⟩ := ihr Bf env env' hΓ hTy fuel hfn _ hrm
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨m', hm', rfl⟩ := rr
    cases hm'
    obtain ⟨y, rfl, -⟩ := bv_has hka
    have hva : va' = .BVV sg w y := vk_prim_eq ra rfl
    subst hva
    have hr := fp_res hes (FpRange.fp_cast_range hes.1 hes.2 (fun _ _ h => by cases h) hc)
    have hbt : FpBits _ _ _ := ⟨hr, FpCanon.fp_cast_canon hes.1 hes.2 (fun _ _ h => by cases h) hc⟩
    refine ⟨.fp hbt.1 hbt.2, _, ⟨_, rfl, rfl, hbt⟩, max Bf (max (max Ne0 Ne1) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode, fpCastBits, hc]
    exact fpBits_ok hes hr
  | @fpOfReal Θ _ es ss g tps r r' a a' hg hes _ _ ihr iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihr := ihr.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨m, va, x, hrm, ha, hc, rfl⟩ := fevalA_cast_ok hv
    obtain ⟨-, vr', rr, Ne0, Ue0, e0'⟩ := ihr Bf env env' hΓ hTy fuel hfn _ hrm
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨m', hm', rfl⟩ := rr
    cases hm'
    obtain ⟨n, d, rfl, hq⟩ : ∃ n d, va = .RealV n d ∧ 0 < d := by
      cases hka with | real h => exact ⟨_, _, rfl, h.1⟩
    have hva := vk_prim_eq ra rfl
    subst hva
    have hr := fp_res hes (FpRange.fp_cast_range hes.1 hes.2
      (fun _ _ h => by cases h; omega) hc)
    have hbt : FpBits _ _ _ := ⟨hr, FpCanon.fp_cast_canon hes.1 hes.2 (fun _ _ h => by cases h; omega) hc⟩
    refine ⟨.fp hbt.1 hbt.2, _, ⟨_, rfl, rfl, hbt⟩, max Bf (max (max Ne0 Ne1) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode, fpCastBits, hc]
    exact fpBits_ok hes hr
  | @fpFromBits Θ _ sg es ss g tps a a' hg hes _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨sg', x, ha, rfl⟩ := fevalA_fromBits_ok hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨y, hy, hb⟩ := bv_has hka
    cases hy
    have hva : va' = .BVV sg (es + ss) x := vk_prim_eq ra rfl
    subst hva
    have hr := fp_res hes (FpRange.fp_canonical_range hes.1 hes.2 (fp_arg hes hb.2))
    have hbt : FpBits _ _ _ := ⟨hr, FpCanon.canon_canonical⟩
    refine ⟨.fp hbt.1 hbt.2, _, ⟨_, rfl, rfl, hbt⟩, max Bf (max Ne1 2),
      fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    exact fpBits_ok hes hr
  | @fpToReal Θ _ es ss g tps a a' hg _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨e0, s0, x, ha, hfx⟩ := fevalA_toReal_ok hv
    obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨x', hx', rfl, -⟩ := ra
    cases hx'
    have hp := fpToReal_prim hfx
    refine ⟨fpToReal_rat hfx, v, vk_self (T := S.kinds) (Cd := Cd) rfl (fpToReal_rat hfx), max Bf (max Ne1 2),
      fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    exact hfx
  | @fpToBvU Θ _ w es ss g tps r r' a a' hg hes _ _ ihr iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihr := ihr.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨m, e0, s0, x, hrm, ha, rfl⟩ := fevalA_toBv_ok hv
    obtain ⟨-, vr', rr, Ne0, Ue0, e0'⟩ := ihr Bf env env' hΓ hTy fuel hfn _ hrm
    obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨m', hm', rfl⟩ := rr
    cases hm'
    obtain ⟨x', hx', rfl, -⟩ := ra
    cases hx'
    have hb := bv_mod_range (x := fpToInt m false w es ss x) hes.2.2
    rw [show bv false w (fp_to_int m es ss x (fpToBvLo false w) (fpToBvHi false w - 1)) =
      .BVV false w (fpToInt m false w es ss x % pow2 w) from rfl]
    refine ⟨.bv ⟨hes.2.2, hb⟩, _, ⟨⟨_, rfl, hes.2.2, hb⟩, rfl⟩, max Bf (max (max Ne0 Ne1) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode]
    rw [bvBits_ok hes.2.2 hb]
  | @fpToBvS Θ _ w es ss g tps r r' a a' hg hes _ _ ihr iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihr := ihr.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨m, e0, s0, x, hrm, ha, rfl⟩ := fevalA_toBv_ok hv
    obtain ⟨-, vr', rr, Ne0, Ue0, e0'⟩ := ihr Bf env env' hΓ hTy fuel hfn _ hrm
    obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨m', hm', rfl⟩ := rr
    cases hm'
    obtain ⟨x', hx', rfl, -⟩ := ra
    cases hx'
    have hb := bv_mod_range (x := fpToInt m true w es ss x) hes.2.2
    rw [show bv true w (fp_to_int m es ss x (fpToBvLo true w) (fpToBvHi true w - 1)) =
      .BVV true w (fpToInt m true w es ss x % pow2 w) from rfl]
    refine ⟨.bv ⟨hes.2.2, hb⟩, _, ⟨⟨_, rfl, hes.2.2, hb⟩, rfl⟩, max Bf (max (max Ne0 Ne1) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode]
    rw [bvBits_ok hes.2.2 hb]
  | @fpToBvEnc Θ _ w es ss sg r a a' e' k hes _ _ _ iha ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hfmt : ∀ e1 s1 x, fevalA A Gs O Ps fuel env a = .Ok (.FPV e1 s1 x) →
        e1 = es ∧ s1 = ss := by
      intro e1 s1 x hx
      have := (iha.1 Bf env env' hΓ hTy fuel hfn _ hx).1
      cases this; exact ⟨rfl, rfl⟩
    exact ih.1 Bf env env' hΓ hTy fuel hfn v (fevalA_toBvEnc hes hfmt hv)
  | @lam Θ Γ ps b c k hl args hvar _ =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    exact lam_eval (S := S) (Θ := Θ) hLamC hvar hΓ hl hTy (Inox.FMono.fevalA_le hO hAle hv)
  | @lamLet Θ Γ a b0 x c k hl args hvar _ _ =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    exact lam_eval (S := S) (Θ := Θ) hLamC hvar hΓ hl hTy (Inox.FMono.fevalA_le hO hAle hv)
  | not _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next b hb =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb)
      rw [vk_bool_eq r1] at e1
      cases hv
      exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf
          => by simp [fevalA, feval_boolA, e1 f (by omega)]⟩
    · cases hv
    · cases hv
  | notGt _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    obtain ⟨va, vb, r, ha, hb, hr, hrv⟩ :=
      cmp_ok (c := .GreaterThan) (op := fun va vb => arith_lt vb va)
        (fun _ _ => by simp only [fevalA]; rfl) hc
    cases hrv
    obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨_, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    have hp := (fun h => (lt_args h).symm) hr
    rw [any_prim (vk_opK S ra) hp.1] at e1; rw [any_prim (vk_opK S rb) hp.2] at e2
    refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, e1 f (by omega), e2 f (by omega), arith_le, hr]
  | notGe _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    obtain ⟨va, vb, r, ha, hb, hr, hrv⟩ :=
      cmp_ok (c := .GreaterEquals) (op := fun va vb => arith_le vb va)
        (fun _ _ => by simp only [fevalA]; rfl) hc
    cases hrv
    obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨_, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    have hp := (fun h => (le_args h).symm) hr
    rw [any_prim (vk_opK S ra) hp.1] at e1; rw [any_prim (vk_opK S rb) hp.2] at e2
    refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, e1 f (by omega), e2 f (by omega), le_lt hr]
  | notLt _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    obtain ⟨va, vb, r, ha, hb, hr, hrv⟩ :=
      cmp_ok (c := .LessThan) (op := arith_lt)
        (fun _ _ => by simp only [fevalA]; rfl) hc
    cases hrv
    obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨_, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    have hp := lt_args hr
    rw [any_prim (vk_opK S ra) hp.1] at e1; rw [any_prim (vk_opK S rb) hp.2] at e2
    refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, e1 f (by omega), e2 f (by omega), arith_le, hr]
  | notLe _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    obtain ⟨va, vb, r, ha, hb, hr, hrv⟩ :=
      cmp_ok (c := .LessEquals) (op := arith_le)
        (fun _ _ => by simp only [fevalA]; rfl) hc
    cases hrv
    obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨_, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    have hp := le_args hr
    rw [any_prim (vk_opK S ra) hp.1] at e1; rw [any_prim (vk_opK S rb) hp.2] at e2
    refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, e1 f (by omega), e2 f (by omega), le_lt hr]
  | notNot _ _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    obtain ⟨d, hd, hdc⟩ := not_ok hc
    cases hdc
    obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hd
    rw [vk_bool_eq r1] at e1
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
        by simp [e1 f (by omega)]⟩
  | notTrue _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (not_of hc)
    rw [vk_bool_eq r1] at e1
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
        by simp [fevalA, feval_boolA, e1 f (by omega)]⟩
  | implOr _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (not_of (eval_bool_ok
          hc))
      rw [vk_bool_eq r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        split at hv
        · next d hd =>
          obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hd)
          rw [vk_bool_eq r2] at e2
          cases hv
          refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA]
          rw [feval_orA, feval_orA, feval_orA]
          cases d <;> simp [feval_boolA, e1 f (by omega), e2 f (by omega)]
        · cases hv
        · cases hv
      | false =>
        simp at hv
        cases hv
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA]
        rw [feval_orA]
        simp [feval_boolA, e1 f (by omega)]
    · cases hv
    · cases hv
  | iteOr hh _ _ ihc iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihc := ihc.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ihc Bf env env' hΓ hTy fuel hfn _ (not_of (eval_bool_ok
          hc))
      rw [vk_bool_eq r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨d, rfl⟩ := boolHead_bool hh hv
        obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := iha Bf env env' hΓ hTy fuel hfn _ hv
        rw [vk_bool_eq r2] at e2
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA]
        rw [feval_orA, feval_orA, feval_orA]
        cases d <;> simp [feval_boolA, e1 f (by omega), e2 f (by omega)]
      | false =>
        simp at hv
        cases hv
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA]
        rw [feval_orA]
        simp [feval_boolA, e1 f (by omega)]
    · cases hv
    · cases hv
  | iteOrElse hh _ _ ihc ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihc := ihc.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ihc Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hc)
      rw [vk_bool_eq r1] at e1
      cases c with
      | true =>
        simp at hv
        cases hv
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA]
        rw [feval_orA]
        simp [feval_boolA, e1 f (by omega)]
      | false =>
        simp only [Bool.false_eq_true, dite_false] at hv
        obtain ⟨d, rfl⟩ := boolHead_bool hh hv
        obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hv
        rw [vk_bool_eq r2] at e2
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA]
        rw [feval_orA, feval_orA, feval_orA]
        cases d <;> simp [feval_boolA, e1 f (by omega), e2 f (by omega)]
    · cases hv
    · cases hv
  | notImpl _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    simp only [fevalA] at hc
    split at hc
    · next x hx =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hx)
      rw [vk_bool_eq r1] at e1
      cases x with
      | true =>
        simp only [dite_true] at hc
        split at hc
        · next d hd =>
          obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _
            (not_of (eval_bool_ok hd))
          rw [vk_bool_eq r2] at e2
          have hcd : d = c := by cases hc; rfl
          subst hcd
          refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA]
          rw [feval_andA, feval_andA, feval_andA]
          cases d <;> simp [feval_boolA, e1 f (by omega), e2 f (by omega)]
        · cases hc
        · cases hc
      | false =>
        simp at hc
        cases hc
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA]
        rw [feval_andA]
        simp [feval_boolA, e1 f (by omega)]
    · cases hc
    · cases hc
  | implTrue _ ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hb : ∃ c, v = .BoolV c := by
      simp only [fevalA] at hv
      split at hv
      · split at hv
        · split at hv
          · cases hv; exact ⟨_, rfl⟩
          · cases hv
          · cases hv
        · cases hv; exact ⟨_, rfl⟩
      · cases hv
      · cases hv
    obtain ⟨c, rfl⟩ := hb
    obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn _ hv
    rw [vk_bool_eq r1] at e1
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
        by simp [fevalA, feval_boolA, e1 f (by omega)]⟩
  | notAndNil =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    simp only [fevalA] at hc
    rw [feval_andA] at hc
    cases hc
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, Bf, fun hu => by omega,
        fun _ _ => by simp only [fevalA]; rw [feval_orA]; rfl⟩
  | notAndCons _ _ iha ihr =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihr := ihr.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    simp only [fevalA] at hc
    rw [feval_andA] at hc
    split at hc
    · next b hb =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (not_of (eval_bool_ok
          hb))
      rw [vk_bool_eq r1] at e1
      cases b with
      | true =>
        simp only [dite_true] at hc
        obtain ⟨_, v', r2, Ne2, Ue2, e2⟩ := ihr Bf env env' hΓ hTy fuel hfn _
          (not_of (by simp only [fevalA]; exact hc))
        rw [vk_bool_eq r2] at e2
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        have h2 := e2 f (by omega)
        simp only [fevalA] at h2 ⊢
        rw [feval_orA]
        simp [feval_boolA, e1 f (by omega), h2]
      | false =>
        simp at hc
        cases hc
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA]
        rw [feval_orA]
        simp [feval_boolA, e1 f (by omega)]
    · cases hc
    · cases hc
  | implies _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next a ha =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok ha)
      rw [vk_bool_eq r1] at e1
      cases a with
      | true =>
        simp only [dite_true] at hv
        split at hv
        · next b hb =>
          obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb)
          rw [vk_bool_eq r2] at e2
          cases hv
          exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
            simp [fevalA, feval_boolA, e1 f (by omega), e2 f (by omega)]⟩
        · cases hv
        · cases hv
      | false =>
        simp at hv
        cases hv
        exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf
            => by simp [fevalA, feval_boolA, e1 f (by omega)]⟩
    · cases hv
    · cases hv
  | andNil =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_andA] at hv
    cases hv
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, Bf, fun hu => by omega,
        fun _ _ => by simp only [fevalA]; rw [feval_andA]⟩
  | andCons _ _ iha ihr =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihr := ihr.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_andA] at hv
    split at hv
    · next b hb =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb)
      rw [vk_bool_eq r1] at e1
      cases b with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := ihr Bf env env' hΓ hTy fuel hfn v
            (by simp only [fevalA]; exact hv)
        refine ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        have h2 := e2 f (by omega)
        simp only [fevalA] at h2 ⊢
        rw [feval_andA]
        simp only [feval_boolA, e1 f (by omega), dite_true, h2]
      | false =>
        simp at hv
        cases hv
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA]
        rw [feval_andA]
        simp [feval_boolA, e1 f (by omega)]
    · cases hv
    · cases hv
  | andGuard _ _ _ iha ihc ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihc := ihc.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_andA] at hv
    split at hv
    · next b0 hb0 =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb0)
      rw [vk_bool_eq r1] at e1
      cases b0 with
      | true =>
        obtain ⟨_, _, rc, Nc, Uc, ec⟩ := ihc Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb0)
        rw [vk_bool_eq rc] at ec
        simp only [dite_true] at hv
        rw [feval_andA] at hv
        split at hv
        · next b1 hb1 =>
          obtain ⟨_, _, r2, N2, U2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _
            (eval_bool_ok hb1)
          rw [vk_bool_eq r2] at e2
          have hv' : v = .BoolV b1 := by
            cases b1 <;> simp at hv <;> first | (rw [feval_andA] at hv; cases hv; rfl) | (cases hv; rfl)
          subst hv'
          refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf (max Ne1 (max Nc N2))),
            fun hu => by have := Ue1 hu; have := Uc hu; have := U2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA]
          rw [feval_andA]
          simp only [feval_boolA, e1 f (by omega), dite_true]
          rw [feval_andA]
          simp only [feval_boolA, fevalA, ec f (by omega), e2 f (by omega)]
          cases b1 <;> simp [feval_andA]
        · cases hv
        · cases hv
      | false =>
        simp at hv
        cases hv
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA]
        rw [feval_andA]
        simp [feval_boolA, e1 f (by omega)]
    · cases hv
    · cases hv
  | orNil =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_orA] at hv
    cases hv
    exact ⟨.prim rfl, _, ⟨rfl, rfl⟩, Bf, fun hu => by omega,
        fun _ _ => by simp only [fevalA]; rw [feval_orA]⟩
  | orCons _ _ iha ihr =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihr := ihr.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_orA] at hv
    split at hv
    · next b hb =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb)
      rw [vk_bool_eq r1] at e1
      cases b with
      | false =>
        simp at hv
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := ihr Bf env env' hΓ hTy fuel hfn v
            (by simp only [fevalA]; exact hv)
        refine ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        have h2 := e2 f (by omega)
        simp only [fevalA] at h2 ⊢
        rw [feval_orA]
        simp [feval_boolA, e1 f (by omega), h2]
      | true =>
        simp only [dite_true] at hv
        cases hv
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA]
        rw [feval_orA]
        simp [feval_boolA, e1 f (by omega)]
    · cases hv
    · cases hv
  | orGuardLet hy hf hs _ ihy ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    refine ih.1 Bf env env' hΓ hTy fuel hfn v ?_
    rw [← feval_orGuardLet hAl (hC.dataSig _) (fun w hw => (ihy.1 Bf env env' hΓ hTy fuel hfn w hw).1)
      hf hs]
    exact hv
  | orGroup j _ ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    exact ih.1 Bf env env' hΓ hTy fuel hfn v (by rw [feval_or_group]; exact hv)
  | andGroup j _ ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    exact ih.1 Bf env env' hΓ hTy fuel hfn v (by rw [feval_and_group]; exact hv)
  | known hp _ ih =>
    refine ⟨?_, fun hp' => by rw [hp] at hp'; cases hp'⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    exact ih.1 Bf env env' hΓ hTy fuel hfn v (by rw [LSig.at_at, known_same hC hAl hΓ]; exact hv)
  | ite _ _ _ ihc iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihc := ihc.1
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ihc Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hc)
      rw [vk_bool_eq r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := iha Bf env env' hΓ hTy fuel hfn v hv
        exact ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
          simp [fevalA, feval_boolA, e1 f (by omega), e2 f (by omega)]⟩
      | false =>
        simp at hv
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn v hv
        exact ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
          simp [fevalA, feval_boolA, e1 f (by omega), e2 f (by omega)]⟩
    · cases hv
    · cases hv
  | @iteVar Θ Γ x _ _ _ _ _ _ _ _ _ ihc iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihc := ihc.1
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ihc Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hc)
      rw [vk_bool_eq r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        have hx := eval_bool_ok hc
        simp only [fevalA] at hx
        have hΓ' : EnvOk G O P S.cmap C S.kinds Cd Bf (trueCtx Γ x) env env' CT := by
          intro z y k' hz
          unfold trueCtx at hz
          split at hz
          · next hzx =>
            subst hzx
            simp only [Option.some.injEq, Prod.mk.injEq] at hz
            obtain ⟨rfl, rfl⟩ := hz
            exact ⟨_, hx, .bool true, _, ⟨⟨_, rfl⟩, rfl⟩, fun f _ => by simp [fevalA]⟩
          · exact hΓ z y k' hz
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := iha Bf env env' hΓ' hTy fuel hfn v hv
        exact ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
          simp [fevalA, feval_boolA, e1 f (by omega), e2 f (by omega)]⟩
      | false =>
        simp at hv
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn v hv
        exact ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
          simp [fevalA, feval_boolA, e1 f (by omega), e2 f (by omega)]⟩
    · cases hv
    · cases hv
  | assume _ _ ihp ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihp := ihp.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ihp Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hc)
      rw [vk_bool_eq r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn v hv
        exact ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
          simp [fevalA, feval_boolA, e1 f (by omega), e2 f (by omega)]⟩
      | false =>
        simp at hv
    · cases hv
    · cases hv
  | dropAssume _ _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next c hc =>
      cases c with
      | true =>
        simp only [dite_true] at hv
        exact iha Bf env env' hΓ hTy fuel hfn v hv
      | false =>
        simp at hv
    · cases hv
    · cases hv
  | dropPropAssume _ _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    exact iha Bf env env' hΓ hTy fuel hfn v (Inox.FMono.feval_propAssume_body hv)
  | @forallQ Θ Γ ps ps' ks gs b b' hl hT hqt hn hb ihb =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, vk_any.mpr (.prop _ _ _ _), Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
    · intro Bf env env' hΓ hTy fuel hfn r hr
      rw [ftruthA] at hr
      cases hq : A env ps b with
      | none => rw [hq] at hr; cases hr
      | some c =>
        rw [hq] at hr
        cases hr
        have := hA hl hT hqt hn hb Bf env env' hΓ hTy r hq
        exact ⟨Bf, fun _ => by omega, fun f _ => by rw [ftruthA, this]⟩
  | @propNot Θ Γ a a' _ iha =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, vk_any.mpr (.prop _ _ _ _), Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
    · intro Bf env env' hΓ hTy fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next c hc =>
        cases hr
        obtain ⟨B', bd, em⟩ := operand_truth (iha.1 Bf env env' hΓ hTy)
          (fun hp => iha.2 hp Bf env env' hΓ hTy) fuel hfn c hc
        exact ⟨B', bd, fun f hf => by rw [ftruthA, em f hf]⟩
      · cases hr
      · cases hr
  | @propAssume Θ Γ p p' a a' k _ hpL _ _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next hc =>
      obtain ⟨hk, v', r2, B2, bd2, e2⟩ := iha.1 Bf env env' hΓ hTy fuel hfn v hv
      have hc' := hAs (Θ := Θ) hpL Bf env env' hΓ hTy true hc
      exact ⟨hk, v', r2, B2, bd2, fun f hf => by simp only [fevalA, hc', e2 f hf]⟩
    · cases hv
    · cases hv
  | @lemmaAssume Θ Γ f g ks tps tps' es es' a a' k _ hf hfr _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hlem := hSrc.lem f g ks hf
    simp only [fevalA] at hv
    split at hv
    · next hc =>
      obtain ⟨m, vs, hvs, hleaf⟩ := lemma_leaf hO (hAle.2 _ _ _ hc)
      have hvsA : fevalA A Gs O Ps fuel env (.Tuple es) = .Ok (.TupleV vs) := by
        rw [Inox.FMono.fevalA_tuple_fuelFree (A' := asmC Gs O Ps) hO fuel m hfr]; exact hvs
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hvsA
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      have hq := hlem vs vs' hHas hvrs tps tps' (env_types env) (env_types env') m true hleaf
      obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn v hv
      refine ⟨hk, v', r2, max 1 (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f' hf' => ?_⟩
      simp only [fevalA, feval_boolA, eval_tuple_inv (e1 f' (by omega)), hq f' (by omega),
        ↓reduceIte, dite_true, e2 f' (by omega)]
    · cases hv
    · cases hv
  | @propImplies Θ Γ a a' b b' _ _ iha ihb =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, vk_any.mpr (.prop _ _ _ _), Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
    · intro Bf env env' hΓ hTy fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next c hc =>
        obtain ⟨B1, bd1, e1⟩ := operand_truth (iha.1 Bf env env' hΓ hTy)
          (fun hp => iha.2 hp Bf env env' hΓ hTy) fuel hfn c hc
        split at hr
        · next hct =>
          subst hct
          obtain ⟨B2, bd2, e2⟩ := operand_truth (ihb.1 Bf env env' hΓ hTy)
            (fun hp => ihb.2 hp Bf env env' hΓ hTy) fuel hfn r hr
          exact ⟨max B1 B2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by rw [ftruthA, e1 f (by omega)]; exact e2 f (by omega)⟩
        · next hct =>
          cases hr
          exact ⟨B1, bd1, fun f hf => by rw [ftruthA, e1 f hf]; simp [hct]⟩
      · cases hr
      · cases hr
  | @propEquals Θ Γ a a' b b' _ _ iha ihb =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, vk_any.mpr (.prop _ _ _ _), Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
    · intro Bf env env' hΓ hTy fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next c hc =>
        split at hr
        · next d hd =>
          cases hr
          obtain ⟨B1, bd1, e1⟩ := operand_truth (iha.1 Bf env env' hΓ hTy)
            (fun hp => iha.2 hp Bf env env' hΓ hTy) fuel hfn c hc
          obtain ⟨B2, bd2, e2⟩ := operand_truth (ihb.1 Bf env env' hΓ hTy)
            (fun hp => ihb.2 hp Bf env env' hΓ hTy) fuel hfn d hd
          exact ⟨max B1 B2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by rw [ftruthA, e1 f (by omega), e2 f (by omega)]⟩
        · cases hr
        · cases hr
      · cases hr
      · cases hr
  | @propIf Θ Γ c c' a a' b b' _ _ _ ihc iha ihb =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, vk_any.mpr (.prop _ _ _ _), Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
    · intro Bf env env' hΓ hTy fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next t ht =>
        obtain ⟨B1, bd1, e1⟩ := operand_truth (ihc.1 Bf env env' hΓ hTy)
          (fun hp => ihc.2 hp Bf env env' hΓ hTy) fuel hfn t ht
        split at hr
        · next htt =>
          subst htt
          obtain ⟨B2, bd2, e2⟩ := operand_truth (iha.1 Bf env env' hΓ hTy)
            (fun hp => iha.2 hp Bf env env' hΓ hTy) fuel hfn r hr
          exact ⟨max B1 B2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by rw [ftruthA, e1 f (by omega)]; exact e2 f (by omega)⟩
        · next htt =>
          obtain ⟨B2, bd2, e2⟩ := operand_truth (ihb.1 Bf env env' hΓ hTy)
            (fun hp => ihb.2 hp Bf env env' hΓ hTy) fuel hfn r hr
          exact ⟨max B1 B2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by rw [ftruthA, e1 f (by omega)]; simp only [htt]; exact e2 f (by omega)⟩
      · cases hr
      · cases hr
  | propAndNil =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, vk_any.mpr (.prop _ _ _ _), Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
    · intro Bf env env' hΓ hTy fuel hfn r hr
      rw [ftruthA, ftruth_allA] at hr
      cases hr
      exact ⟨Bf, fun _ => by omega, fun f _ => by rw [ftruthA, ftruth_allA]⟩
  | @propAndCons Θ Γ a a' es es' _ _ iha ihr =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, vk_any.mpr (.prop _ _ _ _), Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
    · intro Bf env env' hΓ hTy fuel hfn r hr
      rw [ftruthA, ftruth_allA] at hr
      split at hr
      · next c hc =>
        obtain ⟨B1, bd1, e1⟩ := operand_truth (iha.1 Bf env env' hΓ hTy)
          (fun hp => iha.2 hp Bf env env' hΓ hTy) fuel hfn c hc
        split at hr
        · next hct =>
          subst hct
          obtain ⟨B2, bd2, e2⟩ := ihr.2 rfl Bf env env' hΓ hTy fuel hfn r (by rw [ftruthA]; exact hr)
          exact ⟨max B1 B2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by
              have e2' := e2 f (by omega)
              rw [ftruthA] at e2'
              rw [ftruthA, ftruth_allA, e1 f (by omega)]
              exact e2'⟩
        · next hct =>
          cases hr
          exact ⟨B1, bd1, fun f hf => by rw [ftruthA, ftruth_allA, e1 f hf]; simp [hct]⟩
      · cases hr
      · cases hr
  | propOrNil =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, vk_any.mpr (.prop _ _ _ _), Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
    · intro Bf env env' hΓ hTy fuel hfn r hr
      rw [ftruthA, ftruth_anyA] at hr
      cases hr
      exact ⟨Bf, fun _ => by omega, fun f _ => by rw [ftruthA, ftruth_anyA]⟩
  | @propOrCons Θ Γ a a' es es' _ _ iha ihr =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, vk_any.mpr (.prop _ _ _ _), Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
    · intro Bf env env' hΓ hTy fuel hfn r hr
      rw [ftruthA, ftruth_anyA] at hr
      split at hr
      · next c hc =>
        obtain ⟨B1, bd1, e1⟩ := operand_truth (iha.1 Bf env env' hΓ hTy)
          (fun hp => iha.2 hp Bf env env' hΓ hTy) fuel hfn c hc
        split at hr
        · next hct =>
          cases hr
          exact ⟨B1, bd1, fun f hf => by rw [ftruthA, ftruth_anyA, e1 f hf]; simp [hct]⟩
        · next hct =>
          obtain ⟨B2, bd2, e2⟩ := ihr.2 rfl Bf env env' hΓ hTy fuel hfn r (by rw [ftruthA]; exact hr)
          exact ⟨max B1 B2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by
              have e2' := e2 f (by omega)
              rw [ftruthA] at e2'
              rw [ftruthA, ftruth_anyA, e1 f (by omega)]
              simp only [hct]
              exact e2'⟩
      · cases hr
      · cases hr
  | tupleNil =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA, feval_listA] at hv
    cases hv
    exact ⟨.tupleNil, .TupleV [], trivial, Bf, fun hu => by omega,
        fun _ _ => by simp only [fevalA, feval_listA]⟩
  | tupleCons _ _ ihe ihr =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    replace ihr := ihr.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_listA] at hv
    split at hv
    · next vs hvs =>
      cases hv
      split at hvs
      · next w hw =>
        split at hvs
        · next ws hws =>
          cases hvs
          obtain ⟨hk1, w', r1, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn w hw
          obtain ⟨hk2, t', r2, Ne2, Ue2, e2⟩ :=
            ihr Bf env env' hΓ hTy fuel hfn (.TupleV ws) (by simp only [fevalA, hws])
          obtain ⟨ws', rfl, hws'⟩ := vk_tuple_inv r2
          refine ⟨.tupleCons hk1 hk2, .TupleV (w' :: ws'), ⟨r1, hws'⟩, (max Bf (max Ne1 Ne2)), fun
              hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA]
          rw [feval_listA]
          simp only [e1 f (by omega), eval_tuple_inv (e2 f (by omega))]
        · cases hvs
        · cases hvs
      · cases hvs
      · cases hvs
    · cases hv
    · cases hv
  | @call Θ _ f g ks k tps tps' es es' o hf hi _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rcases hGf : Gs f with _ | hs
    swap
    · obtain ⟨gg, hgg, hans⟩ := hSrc.ans f _ g ks k hs hf hGf
      simp only [fevalA] at hv
      split at hv
      · next vs hvs =>
        obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
          iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        have hpos : ¬ fuel ≤ 0 := by
          intro h0; rw [fcallA, dite_eq_left h0] at hv; cases hv
        rw [fcallA, dite_eq_right_of_eq_false (eq_false hpos), hGf] at hv
        obtain ⟨hk, v', rv, hv'⟩ := (hans vs vs' hHas hvrs).1 v hv
        refine ⟨hk, v', rv, max Bf Ne1, fun hu => by have := Ue1 hu; omega, fun f' hf' => ?_⟩
        simp only [fevalA, eval_tuple_inv (e1 f' (by omega))]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hv'
      · cases hv
      · cases hv
    rcases hG f o g ks k hf hGf with hGn | ⟨gg, hgg, hans⟩
    swap
    · simp only [fevalA] at hv
      split at hv
      · next vs hvs =>
        have hcall : fcall Gs O Ps fuel f tps (env_types env) vs = .Ok v :=
          (Inox.FMono.fcall_mono_allA hO hAle (Int.le_refl fuel) _ _ _ _).ok hv
        obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
          iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        obtain ⟨hk, v', rv, hv'⟩ := (hans Θ tps (env_types env) vs vs' hTy hi hHas hvrs fuel).1 v hcall
        refine ⟨hk, v', rv, max 1 (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f' hf' => ?_⟩
        simp only [fevalA, eval_tuple_inv (e1 f' (by omega))]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hv'
      · cases hv
      · cases hv
    obtain ⟨tparams, params, params', body, body1, body', hFS, hFP, hnd, hl1, hl2, hTo, hlow⟩ :=
      hF f o g ks k hf hGf
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv hGf hFS hv
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs
      cases n with
      | zero => omega
      | succ m =>
      have hTyf : TyOk O ((S.at Θ).scope o tparams).tenv
          (Env.Env (bind_types tparams tps (env_types env)) bs) := tyOk_scope hO hTy hi
      obtain ⟨v1, hv1, hsame⟩ :=
        (hTo A hLv (hLv.local hO) hC.kindsIn Cd hLamC.pred (bind_types tparams tps (env_types env)) vs bs hHas hbs hTyf
          (fuel - 1)).1 v hbody
      obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := (ihn m (Nat.lt_succ_self m) hlow).1 0
        (Env.Env (bind_types tparams tps (env_types env)) bs)
        (Env.Env (bind_types [] tps' (env_types env')) bs') (envOk_params hl 0)
        hTyf (fuel - 1)
        (by omega) v1 hv1
      obtain ⟨hk, rv⟩ := sameV_back hsame hk rv
      refine ⟨hk, v', rv, (max Bf (max Ne1 (Ne2 + 1))),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f' hf' => ?_⟩
      simp only [fevalA, eval_tuple_inv (e1 f' (by omega))]
      rw [fcall_fun hGn hFP (by omega) _ _ hbs']
      exact e2 (f' - 1) (by omega)
    · cases hv
    · cases hv
  | @callG Θ _ f g ks k tps tps' es es' hf _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hcall : fcall Gs O Ps fuel f tps (env_types env) vs = .Ok v := by
        simp only [fevalA, hvsC] at hvC; exact hvC
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, v', rv, gg, hgg, hggv⟩ :=
        hGF f g ks k hf fuel tps (env_types env) vs vs' v hHas hvrs hcall
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; rw [fcallA, dite_eq_left h0] at hcall; cases hcall
      refine ⟨hkr, v', rv, max fuel (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      simp only [fevalA, es]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      exact hggv
    · cases hv
    · cases hv
  | @app Θ _ f f2 g ks k tps' es es' _ hg _ ihf iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihf := ihf.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next w hw =>
      obtain ⟨hk, w', hr, Nf, Uf, h2⟩ := ihf Bf env env' hΓ hTy fuel hfn w hw
      cases hk with
      | code hcd =>
      split at hv
      · next vs hvs =>
        obtain ⟨hpos, ps, b, e0, rfl⟩ := fapply_applies S hv
        obtain ⟨_, _, _, j, _, h0, rfl, hc, hb⟩ := vk_code_clo hr
        cases h0
        obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
          iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
          hAppI g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel hfn v
            ((Inox.FMono.fapply_mono_allA hO hAle (Int.le_refl _) _ _).ok hv)
        refine ⟨hkr, r', rr, (max Bf (max Nf Ne1)),
          fun hu => by have := Uf hu; have := Ue1 hu; omega, fun f' hf' => ?_⟩
        have ey := h2 f' (by omega)
        have es := eval_tuple_inv (e1 f' (by omega))
        simp only [fevalA, feval_listA, ey, es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @appFn Θ _ f f2 h m ks k es es' _ hg hm _ ihf iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihf := ihf.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next w hw =>
      obtain ⟨hk, w', hr, Nf, Uf, h2⟩ := ihf Bf env env' hΓ hTy fuel hfn w hw
      cases hk with
      | fn hcd =>
      split at hv
      · next vs hvs =>
        obtain ⟨hpos, ps, b, e0, rfl⟩ := fapply_applies S hv
        obtain ⟨j, qs, hr, rfl, hnd, hlen⟩ := hr
        cases hr with
        | mk hc hb =>
        obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
          iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
          hAppI h ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel hfn v
            ((Inox.FMono.fapply_mono_allA hO hAle (Int.le_refl _) _ _).ok hv)
        have hl := vks_length hvrs
        refine ⟨hkr, r', rr, max (max Bf (max Nf Ne1)) 2,
          fun hu => by have := Uf hu; have := Ue1 hu; omega, fun f' hf' => ?_⟩
        have ey := h2 f' (by omega)
        have es := eval_tuple_inv (e1 f' (by omega))
        simp only [fevalA, ey, es]
        rw [fapply_mkClo hgg hnd j (by omega) (by omega)]
        exact hggv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @unint Θ _ f c g ks k tps' tpc es es' hu hg _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEval Gs O Ps fuel f vs = .Ok v := by
        rw [← feval_unint hO hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEval, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, -⟩ := hUn f c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hAppI g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel hfn v hfa
      refine ⟨hkr, r', rr, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f' hf' => ?_⟩
      have ey : feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok (.IntV j) := by
        simp only [fevalA, feval_listA]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
        exact hgcv
      have es := eval_tuple_inv (e1 f' (by omega))
      simp only [fevalA, feval_listA, ey, es]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      exact hggv
    · cases hv
    · cases hv
  | @unintT Θ _ f c g ks k tps θ tps' tpc es es' hu ht hte hg _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Ok v := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy ht, hte]) hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEvalAt, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv⟩ := hUnT f θ c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hAppI g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel hfn v hfa
      refine ⟨hkr, r', rr, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f' hf' => ?_⟩
      have ey : feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok (.IntV j) := by
        simp only [fevalA, feval_listA]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
        exact hgcv
      have es := eval_tuple_inv (e1 f' (by omega))
      simp only [fevalA, feval_listA, ey, es]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      exact hggv
    · cases hv
    · cases hv
  | @uconst Θ _ f c g k tps θ tpc hu ht hte hg =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    have hu' : unintEvalAt Gs O Ps fuel f θ [] = .Ok v := by
      rw [← feval_unintAt (es := []) (vs := []) (by rw [tysAt_resolve hO hTy ht, hte]) (by simp only [feval_listA])]
      exact hvC
    have hpos : ¬ fuel ≤ 0 := by
      intro h0; simp [unintEvalAt, h0] at hu'
    obtain ⟨gc, hgc, hok, -⟩ := hSrc.uconst f θ c g k hu hg
    obtain ⟨hkr, r', rr, hgcv⟩ := hok fuel v hu'
    refine ⟨hkr, r', rr, Bf, fun _ => by omega, fun f' hf' => ?_⟩
    simp only [fevalA, feval_listA]
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
    exact hgcv
  | @uconstRef Θ _ f c g r xs k tps θ tpc pred p' m _ hu ht hte hg hr hpq hp _ =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    have hu' : unintEvalAt Gs O Ps fuel f θ [] = .Ok v := by
      rw [← feval_unintAt (es := []) (vs := []) (by rw [tysAt_resolve hO hTy ht, hte])
        (by simp only [feval_listA])]
      exact hvC
    have hpos : ¬ fuel ≤ 0 := by
      intro h0; simp [unintEvalAt, h0] at hu'
    obtain ⟨gc, hgc, hok, -, -, hrf⟩ := hSrc.uconst f θ c g k hu hg
    obtain ⟨hkr, r', rr, hgcv⟩ := hok fuel v hu'
    have ecall : ∀ f', fuel ≤ f' → feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok r' := by
      intro f' hf'
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hgcv
    have hne : S.urefs ≠ [] := by
      intro h; simp [LSig.uref, LSig.at, h] at hr
    obtain ⟨fuel0, hpred, -⟩ := hrf xs r pred hr fuel v hu'
    have hE := envOk_ref (B := fuel) (xs := []) (ks := []) (es' := []) (r := r) (tys := []) (vs := [])
      (vs' := []) (bs := []) (G := G) (O := O) (P := P) .tupleNil trivial
      (fun f' _ => by simp only [feval_listA]) (by simp [bind_all]) hkr rr ecall
    obtain ⟨_, pv, rp, Bp, hp'⟩ := (hBase hne).1 m _ _ _ _ hp _ _ _ hE fuel0 _ (hpred hpq)
    rw [vk_bool_eq rp] at hp'
    refine ⟨hkr, r', rr, max fuel Bp, fun hu => absurd hu hne, fun f' hf' => ?_⟩
    simp [fevalA, feval_boolA, hp' f' (by omega), ecall f' (by omega)]
  | @uconstRefProp Θ _ f c g r xs k tps θ tpc pred p' m hu ht hte hg hr hpq hp _ =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    have hu' : unintEvalAt Gs O Ps fuel f θ [] = .Ok v := by
      rw [← feval_unintAt (es := []) (vs := []) (by rw [tysAt_resolve hO hTy ht, hte])
        (by simp only [feval_listA])]
      exact hvC
    have hpos : ¬ fuel ≤ 0 := by
      intro h0; simp [unintEvalAt, h0] at hu'
    obtain ⟨gc, hgc, hok, -, -, hrf⟩ := hSrc.uconst f θ c g k hu hg
    obtain ⟨hkr, r', rr, hgcv⟩ := hok fuel v hu'
    have ecall : ∀ f', fuel ≤ f' → feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok r' := by
      intro f' hf'
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hgcv
    have hne : S.urefs ≠ [] := by
      intro h; simp [LSig.uref, LSig.at, h] at hr
    have hE := envOk_ref (B := fuel) (xs := []) (ks := []) (es' := []) (r := r) (tys := []) (vs := [])
      (vs' := []) (bs := []) (G := G) (O := O) (P := P) .tupleNil trivial
      (fun f' _ => by simp only [feval_listA]) (by simp [bind_all]) hkr rr ecall
    obtain ⟨Bp, hp'⟩ := refProp_truth (g := none) (es := []) (vs := []) (B0 := 0) (hBase hne) hpq hp hE
      (fun f' _ => by simp only [feval_listA]) (fun _ => hrf xs r pred hr fuel v hu')
      fun ts h => by cases h
    refine ⟨hkr, r', rr, fuel, fun hu => absurd hu hne, fun f' hf' => ?_⟩
    rw [show p' = guardedProp none [] p' from rfl, propAssume_eval hO (hp' Bp (Int.le_refl _))]
    exact ecall f' (by omega)
  | @unintRef Θ _ f c g r xs ks k tps θ tps' tpc es es' pred p' m
      hu htt hte hg hr hpq _ hp _ hug iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Ok v := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEvalAt, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, -⟩ := hUnA f θ c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hAppI g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel hfn v hfa
      have ecall : ∀ f', max fuel (max Bf Ne1) ≤ f' → feval G O P f' env'
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es')) = .Ok r' := by
        intro f' hf'
        have ey : feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok (.IntV j) := by
          simp only [fevalA, feval_listA]
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
          exact hgcv
        have es := eval_tuple_inv (e1 f' (by omega))
        simp only [fevalA, feval_listA, ey, es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggv
      have hne : S.urefs ≠ [] := by
        intro h; simp [LSig.uref, LSig.at, h] at hr
      obtain ⟨bs, hbs, hpl, -, -⟩ :=
        (hRef.1 f θ xs r pred hr c g ks k hu hg).2 fuel vs v hHas hu'
      obtain ⟨fuel0, hpred, -⟩ := hpl hug
      have hE := envOk_ref (B := max fuel (max Bf Ne1)) (r := r) (tys := []) hHas hvrs
        (fun f' hf' => eval_tuple_inv (e1 f' (by omega))) hbs hkr rr ecall
      obtain ⟨_, pv, rp, Bp, hp'⟩ := (hBase hne).1 m _ _ _ _ hp _ _ _ hE fuel0 _ (hpred hpq)
      rw [vk_bool_eq rp] at hp'
      refine ⟨hkr, r', rr, max (max Bf Ne1) Bp, fun hu => absurd hu hne, fun f' hf' => ?_⟩
      simp [fevalA, feval_boolA, hp' f' (by omega), ecall f' (by omega)]
    · cases hv
    · cases hv
  | @unintRefGuard Θ _ f c g r xs ks k tps θ tps' tpc es es' pred p' m ts
      hu htt hte hg hr hpq _ hp _ hug iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Ok v := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEvalAt, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, -⟩ := hUnA f θ c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hAppI g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel hfn v hfa
      have ecall : ∀ f', max fuel (max Bf Ne1) ≤ f' → feval G O P f' env'
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es')) = .Ok r' := by
        intro f' hf'
        have ey : feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok (.IntV j) := by
          simp only [fevalA, feval_listA]
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
          exact hgcv
        have es := eval_tuple_inv (e1 f' (by omega))
        simp only [fevalA, feval_listA, ey, es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggv
      have hne : S.urefs ≠ [] := by
        intro h; simp [LSig.uref, LSig.at, h] at hr
      obtain ⟨bs, hbs, -, -, hgd⟩ :=
        (hRef.1 f θ xs r pred hr c g ks k hu hg).2 fuel vs v hHas hu'
      obtain ⟨gs, hgs, hpred⟩ := hgd ts hug vs' hvrs
      have hE := envOk_ref (B := max fuel (max Bf Ne1)) (r := r) (tys := []) hHas hvrs
        (fun f' hf' => eval_tuple_inv (e1 f' (by omega))) hbs hkr rr ecall
      have hq : ∃ Bp, gs.all id = true → ∀ f', Bp ≤ f' →
          feval G O P f' env' p' = .Ok (.BoolV true) := by
        by_cases hall : gs.all id = true
        · obtain ⟨fuel0, hpred, -⟩ := hpred hall
          obtain ⟨_, pv, rp, Bp, hp'⟩ := (hBase hne).1 m _ _ _ _ hp _ _ _ hE fuel0 _ (hpred hpq)
          rw [vk_bool_eq rp] at hp'
          exact ⟨Bp, fun _ => hp'⟩
        · exact ⟨0, fun h => absurd h hall⟩
      obtain ⟨Bp, hp'⟩ := hq
      refine ⟨hkr, r', rr, max (max Bf Ne1) Bp, fun hu => absurd hu hne, fun f' hf' => ?_⟩
      have himp := implies_eval (andE_eval (guardCalls_eval (P := P) (O := O) (fuel := f')
        (by omega) (eval_tuple_inv (e1 f' (by omega))) hgs)) fun h => hp' h f' (by omega)
      rw [fevalA, feval_boolA, himp]
      exact ecall f' (by omega)
    · cases hv
    · cases hv
  | @unintRefLet Θ _ f c g r r' xs ys ks k tps θ tps' tpc es es' pred p' m p0
      hu htt hte hg hr hpq _ hy hl hfr hp hug hto iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Ok v := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEvalAt, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, -⟩ := hUnA f θ c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r1, rr, gg, hgg, hggv⟩ :=
        hAppI g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel hfn v hfa
      cases env' with
      | Env tys' l' =>
      simp only [List.nodup_cons] at hy
      have hln := list_length (eval_tuple_inv (e1 (max fuel (max Bf Ne1)) (by omega)))
      have hlk := letEnv_lookups (l := l') (vs := vs') hy.2 (by have := vks_length hvrs; omega)
      have ecall : ∀ f', fuel ≤ f' → feval G O P f' (.Env tys' (letEnv ys vs' l'))
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: ys.map .Variable)) = .Ok r1 := by
        intro f' hf'
        have ey : feval G O P f' (.Env tys' (letEnv ys vs' l')) (.FunctionInvocation c tpc []) =
            .Ok (.IntV j) := by
          simp only [fevalA, feval_listA]
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
          exact hgcv
        simp only [fevalA, feval_listA, ey,
          vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := f') (tys := tys') hlk]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggv
      have hne : S.urefs ≠ [] := by
        intro h; simp [LSig.uref, LSig.at, h] at hr
      obtain ⟨bs, hbs, hpl, hty, -⟩ :=
        (hRef.1 f θ xs r pred hr c g ks k hu hg).2 fuel vs v hHas hu'
      obtain ⟨fuel0, hpred, -⟩ := hpl hug
      have hE := envOk_ref (B := Bf) (r := r) (tys := []) (env' := .Env tys' (.Binding r' r1 ::
          letEnv ys vs' l')) (es' := ys.map .Variable) (call := .Variable r') hHas hvrs
        (fun f' _ => vars_eval (A := asmC G O P) (lookups_bind hy.1 hlk)) hbs hkr rr
        (fun f' _ => by simp [fevalA, env_vars, lookup_var])
      obtain ⟨_, pv, rp, Bp, hp'⟩ := (hBase hne).1 m _ _ _ _ hp _ _ _ hE fuel0 _ (hpred hpq)
      rw [any_prim rp rfl] at hp'
      replace hp' := typedRef_eval (B := max Bp fuel) hto (fun t ht => (hty t ht).imp fun gt h => ⟨h.1, h.2 r1 rr⟩)
        (fun f' => by simp [fevalA, env_vars, lookup_var]) (by omega) fun f' hf' => hp' f' (by omega)
      refine ⟨hkr, r1, rr, max (max Bf Ne1) (max Bp fuel), fun hu => absurd hu hne,
        fun f' hf' => ?_⟩
      rw [lets_ok hfr hl (eval_tuple_inv (e1 f' (by omega)))]
      simp only [fevalA, ecall f' (by omega), env_bind]
      simp [feval_boolA, hp' f' (by omega), env_vars, lookup_var]
    · cases hv
    · cases hv
  | @unintRefGuardLet Θ _ f c g r r' xs ys ks k tps θ tps' tpc es es' pred p' m ts p0
      hu htt hte hg hr hpq _ hy hl hfr hp hug hto iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Ok v := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEvalAt, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, -⟩ := hUnA f θ c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r1, rr, gg, hgg, hggv⟩ :=
        hAppI g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel hfn v hfa
      cases env' with
      | Env tys' l' =>
      simp only [List.nodup_cons] at hy
      have hln := list_length (eval_tuple_inv (e1 (max fuel (max Bf Ne1)) (by omega)))
      have hlk := letEnv_lookups (l := l') (vs := vs') hy.2 (by have := vks_length hvrs; omega)
      have ecall : ∀ f', fuel ≤ f' → feval G O P f' (.Env tys' (letEnv ys vs' l'))
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: ys.map .Variable)) = .Ok r1 := by
        intro f' hf'
        have ey : feval G O P f' (.Env tys' (letEnv ys vs' l')) (.FunctionInvocation c tpc []) =
            .Ok (.IntV j) := by
          simp only [fevalA, feval_listA]
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
          exact hgcv
        simp only [fevalA, feval_listA, ey,
          vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := f') (tys := tys') hlk]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggv
      have hne : S.urefs ≠ [] := by
        intro h; simp [LSig.uref, LSig.at, h] at hr
      obtain ⟨bs, hbs, -, hty, hgd⟩ :=
        (hRef.1 f θ xs r pred hr c g ks k hu hg).2 fuel vs v hHas hu'
      obtain ⟨gs, hgs, hpred⟩ := hgd ts hug vs' hvrs
      have hE := envOk_ref (B := Bf) (r := r) (tys := []) (env' := .Env tys' (.Binding r' r1 ::
          letEnv ys vs' l')) (es' := ys.map .Variable) (call := .Variable r') hHas hvrs
        (fun f' _ => vars_eval (A := asmC G O P) (lookups_bind hy.1 hlk)) hbs hkr rr
        (fun f' _ => by simp [fevalA, env_vars, lookup_var])
      have hq : ∃ Bp, gs.all id = true → ∀ f', Bp ≤ f' →
          feval G O P f' (.Env tys' (.Binding r' r1 :: letEnv ys vs' l')) p' = .Ok (.BoolV true) := by
        by_cases hall : gs.all id = true
        · obtain ⟨fuel0, hpred, -⟩ := hpred hall
          obtain ⟨_, pv, rp, Bp, hp'⟩ := (hBase hne).1 m _ _ _ _ hp _ _ _ hE fuel0 _ (hpred hpq)
          rw [vk_bool_eq rp] at hp'
          exact ⟨max Bp fuel, fun _ => typedRef_eval hto
            (fun t ht => (hty t ht).imp fun gt h => ⟨h.1, h.2 r1 rr⟩)
            (fun f' => by simp [fevalA, env_vars, lookup_var]) (by omega) fun f' hf' => hp' f' (by omega)⟩
        · exact ⟨0, fun h => absurd h hall⟩
      obtain ⟨Bp, hp'⟩ := hq
      refine ⟨hkr, r1, rr, max (max Bf Ne1) (max Bp fuel), fun hu => absurd hu hne,
        fun f' hf' => ?_⟩
      rw [lets_ok hfr hl (eval_tuple_inv (e1 f' (by omega)))]
      have himp := implies_eval (andE_eval (guardCalls_eval (P := P) (O := O) (fuel := f')
        (env := (.Env tys' (.Binding r' r1 :: letEnv ys vs' l'))) (by omega)
        (vars_eval (A := asmC G O P) (lookups_bind hy.1 hlk)) hgs)) fun h => hp' h f' (by omega)
      rw [fevalA, ecall f' (by omega)]
      simp only [env_bind]
      rw [fevalA, feval_boolA, himp]
      simp [fevalA, env_vars, lookup_var]
    · cases hv
    · cases hv
  | @unintRefProp Θ _ f c g r xs ks k tps θ tps' tpc es es' pred p' m
      hu htt hte hg hr hpq _ hp _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Ok v := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEvalAt, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, -⟩ := hUnA f θ c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hAppI g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel hfn v hfa
      have ecall : ∀ f', max fuel (max Bf Ne1) ≤ f' → feval G O P f' env'
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es')) = .Ok r' := by
        intro f' hf'
        have ey : feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok (.IntV j) := by
          simp only [fevalA, feval_listA]
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
          exact hgcv
        have es := eval_tuple_inv (e1 f' (by omega))
        simp only [fevalA, feval_listA, ey, es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggv
      have hne : S.urefs ≠ [] := by
        intro h; simp [LSig.uref, LSig.at, h] at hr
      obtain ⟨bs, hbs, hpl, -, hgd⟩ :=
        (hRef.1 f θ xs r pred hr c g ks k hu hg).2 fuel vs v hHas hu'
      have hE := envOk_ref (B := max fuel (max Bf Ne1)) (r := r) (tys := []) hHas hvrs
        (fun f' hf' => eval_tuple_inv (e1 f' (by omega))) hbs hkr rr ecall
      obtain ⟨Bp, hp'⟩ := refProp_truth (hBase hne) hpq hp hE
        (fun f' hf' => eval_tuple_inv (e1 f' hf')) hpl fun ts h => hgd ts h vs' hvrs
      refine ⟨hkr, r', rr, max fuel (max Bf Ne1), fun hu => absurd hu hne, fun f' hf' => ?_⟩
      rw [show (S.at []).uguard f θ = S.uguard f θ from rfl,
        propAssume_eval hO (hp' Bp (Int.le_refl _))]
      exact ecall f' (by omega)
    · cases hv
    · cases hv
  | @unintRefPropLet Θ _ f c g r r' xs ys ks k tps θ tps' tpc es es' pred p' m
      hu htt hte hg hr hpq _ hy hl hfr hp iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Ok v := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEvalAt, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, -⟩ := hUnA f θ c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r1, rr, gg, hgg, hggv⟩ :=
        hAppI g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel hfn v hfa
      cases env' with
      | Env tys' l' =>
      simp only [List.nodup_cons] at hy
      have hln := list_length (eval_tuple_inv (e1 (max fuel (max Bf Ne1)) (by omega)))
      have hlk := letEnv_lookups (l := l') (vs := vs') hy.2 (by have := vks_length hvrs; omega)
      have ecall : ∀ f', fuel ≤ f' → feval G O P f' (.Env tys' (letEnv ys vs' l'))
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: ys.map .Variable)) = .Ok r1 := by
        intro f' hf'
        have ey : feval G O P f' (.Env tys' (letEnv ys vs' l')) (.FunctionInvocation c tpc []) =
            .Ok (.IntV j) := by
          simp only [fevalA, feval_listA]
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
          exact hgcv
        simp only [fevalA, feval_listA, ey,
          vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := f') (tys := tys') hlk]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggv
      have hne : S.urefs ≠ [] := by
        intro h; simp [LSig.uref, LSig.at, h] at hr
      obtain ⟨bs, hbs, hpl, -, hgd⟩ :=
        (hRef.1 f θ xs r pred hr c g ks k hu hg).2 fuel vs v hHas hu'
      have hes : ∀ f', Bf ≤ f' → feval_list G O P f' (.Env tys' (.Binding r' r1 ::
          letEnv ys vs' l')) (ys.map .Variable) = .Ok vs' := fun f' _ =>
        vars_eval (A := asmC G O P) (lookups_bind hy.1 hlk)
      have hE := envOk_ref (B := Bf) (r := r) (tys := []) (env' := .Env tys' (.Binding r' r1 ::
          letEnv ys vs' l')) (es' := ys.map .Variable) (call := .Variable r') hHas hvrs
        hes hbs hkr rr (fun f' _ => by simp [fevalA, env_vars, lookup_var])
      obtain ⟨Bp, hp'⟩ := refProp_truth (hBase hne) hpq hp hE hes hpl
        fun ts h => hgd ts h vs' hvrs
      refine ⟨hkr, r1, rr, max (max Bf Ne1) fuel, fun hu => absurd hu hne, fun f' hf' => ?_⟩
      rw [lets_ok hfr hl (eval_tuple_inv (e1 f' (by omega)))]
      rw [fevalA, ecall f' (by omega)]
      simp only [env_bind]
      rw [show (S.at []).uguard f θ = S.uguard f θ from rfl,
        propAssume_eval hO (hp' Bp (Int.le_refl _))]
      simp [fevalA, env_vars, lookup_var]
    · cases hv
    · cases hv
  | @unintRefTyp Θ _ f c g r t xs ks k tps θ tps' tpc tps2 tpc2 tpt es es' es2 ps' pred m hu htt hte hg hr hpq ht
      _ _ hp _ _ _ iha iha2 _ =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace iha2 := iha2.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Ok v := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEvalAt, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, -⟩ := hUnA f θ c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hAppI g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel hfn v hfa
      obtain ⟨-, t2, rt2, Ne2, Ue2, e2⟩ :=
        iha2 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs2, rfl, hvrs2⟩ := vk_tuple_inv rt2
      obtain ⟨-, r2, rr2, gg2, hgg2, hggv2⟩ :=
        hAppI g ks k hg _ hcd j _ hc hb vs vs2 hHas hvrs2 fuel hfn v hfa
      have ey : ∀ f', ¬ f' ≤ 0 →
          feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok (.IntV j) := by
        intro f' hf'
        simp only [fevalA, feval_listA]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false hf'), hgc]
        exact hgcv
      have ey2 : ∀ f', ¬ f' ≤ 0 →
          feval G O P f' env' (.FunctionInvocation c tpc2 []) = .Ok (.IntV j) := by
        intro f' hf'
        simp only [fevalA, feval_listA]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false hf'), hgc]
        exact hgcv
      have ecall : ∀ f', max fuel (max Bf Ne1) ≤ f' → feval G O P f' env'
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es')) = .Ok r' := by
        intro f' hf'
        have es := eval_tuple_inv (e1 f' (by omega))
        simp only [fevalA, feval_listA, ey f' (by omega), es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggv
      have ecall2 : ∀ f', max fuel (max Bf Ne2) ≤ f' → feval G O P f' env'
          (.FunctionInvocation g tps2 (.FunctionInvocation c tpc2 [] :: es2)) = .Ok r2 := by
        intro f' hf'
        have es := eval_tuple_inv (e2 f' (by omega))
        simp only [fevalA, feval_listA, ey2 f' (by omega), es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg2]
        exact hggv2
      have hne : S.urefs ≠ [] := by
        intro h; simp [LSig.uref, LSig.at, h] at hr
      obtain ⟨bs, hbs, hpl, hty, hgd⟩ :=
        (hRef.1 f θ xs r pred hr c g ks k hu hg).2 fuel vs v hHas hu'
      obtain ⟨gt, hgt, hgtv⟩ := hty t ht
      replace hgtv := hgtv r2 rr2
      have etyp : ∀ f', max fuel (max Bf Ne2) ≤ f' → feval G O P f' env'
          (.FunctionInvocation t tpt
            [.FunctionInvocation g tps2 (.FunctionInvocation c tpc2 [] :: es2)]) =
            .Ok (.BoolV true) := by
        intro f' hf'
        simp only [fevalA, feval_listA, ecall2 f' hf']
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
        exact hgtv
      have hE := envOk_ref (B := max fuel (max Bf Ne1)) (r := r) (tys := []) hHas hvrs
        (fun f' hf' => eval_tuple_inv (e1 f' (by omega))) hbs hkr rr ecall
      have hand : ∀ fuel0,
          feval Gs O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) →
          ∃ Bp, ∀ f', Bp ≤ f' → feval_and G O P f' env' ps' = .Ok (.BoolV true) := by
        intro fuel0 hpred
        rcases hp with hp | ⟨q', rfl, hp⟩
        · obtain ⟨_, pv, rp, Bp, hp'⟩ := (hBase hne).1 m _ _ _ _ hp _ _ _ hE fuel0 _ hpred
          rw [vk_bool_eq rp] at hp'
          exact ⟨Bp, fun f' hf' => by have := hp' f' hf'; simpa only [fevalA] using this⟩
        · obtain ⟨_, pv, rp, Bp, hp'⟩ := (hBase hne).1 m _ _ _ _ hp _ _ _ hE fuel0 _ hpred
          rw [vk_bool_eq rp] at hp'
          refine ⟨Bp, fun f' hf' => ?_⟩
          rw [feval_andA]
          simp only [feval_boolA, hp' f' hf', dite_true]
          simp [feval_andA]
      have hcond : ∀ f', max fuel (max Bf Ne2) ≤ f' →
          feval_and G O P f' env' ps' = .Ok (.BoolV true) →
          feval G O P f' env' (.And (.FunctionInvocation t tpt
            [.FunctionInvocation g tps2 (.FunctionInvocation c tpc2 [] :: es2)] :: ps')) =
            .Ok (.BoolV true) := by
        intro f' hf' h
        simp only [fevalA]
        rw [feval_andA]
        simp only [feval_boolA, etyp f' hf', dite_true]
        exact h
      have hgd' : ∃ Bp, ∀ f', max (max fuel (max (max Bf Ne1) Ne2)) Bp ≤ f' →
          feval G O P f' env' (guardedRef (S.uguard f θ) es' (.And (.FunctionInvocation t tpt
            [.FunctionInvocation g tps2 (.FunctionInvocation c tpc2 [] :: es2)] :: ps'))) =
            .Ok (.BoolV true) := by
        cases hug : S.uguard f θ with
        | none =>
          obtain ⟨fuel0, hpred, -⟩ := hpl hug
          obtain ⟨Bp, h⟩ := hand fuel0 (hpred hpq)
          exact ⟨Bp, fun f' hf' => hcond f' (by omega) (h f' (by omega))⟩
        | some ts =>
          obtain ⟨gs, hgs, hpred⟩ := hgd ts hug vs' hvrs
          have hq : ∃ Bp, gs.all id = true → ∀ f', Bp ≤ f' →
              feval_and G O P f' env' ps' = .Ok (.BoolV true) := by
            by_cases hall : gs.all id = true
            · obtain ⟨fuel0, hpred, -⟩ := hpred hall
              obtain ⟨Bp, h⟩ := hand fuel0 (hpred hpq)
              exact ⟨Bp, fun _ => h⟩
            · exact ⟨0, fun h => absurd h hall⟩
          obtain ⟨Bp, hq⟩ := hq
          exact ⟨Bp, fun f' hf' => implies_eval (andE_eval (guardCalls_eval (P := P) (O := O)
            (fuel := f') (by omega) (eval_tuple_inv (e1 f' (by omega))) hgs))
            fun h => hcond f' (by omega) (hq h f' (by omega))⟩
      obtain ⟨Bp, hgd'⟩ := hgd'
      refine ⟨hkr, r', rr, max (max (max Bf Ne1) Ne2) Bp, fun hu => absurd hu hne, fun f' hf' => ?_⟩
      rw [fevalA, feval_boolA, show (S.at []).uguard f θ = S.uguard f θ from rfl, hgd' f' (by omega)]
      exact ecall f' (by omega)
    · cases hv
    · cases hv
  | @unintTyp Θ _ f c g t k tps θ tpt tpc es e' hu htt hte ht _ ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', rv, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Ok v := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEvalAt, h0] at hu'
      obtain ⟨-, j, -, -, -, -, -, gc, hgc, hgcv, hty⟩ := hUnA f θ c g hu fuel vs v hu'
      obtain ⟨gt, hgt, hgtv⟩ := hty.1 t ht
      refine ⟨hk, v', rv, Ne1, Ue1, fun f' hf' => ?_⟩
      have ey : feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok (.IntV j) := by
        simp only [fevalA, feval_listA]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
        exact hgcv
      have ecnd : feval G O P f' env'
          (.FunctionInvocation t tpt [.FunctionInvocation c tpc []]) = .Ok (.BoolV true) := by
        simp only [fevalA, feval_listA, ey]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
        exact hgtv
      simp [fevalA, feval_boolA, ecnd, e1 f' hf']
    · cases hv
    · cases hv
  | @valTyp Θ _ t kk k tpt e x' e' hp ht _ _ ihx ih =>
    refine ⟨?_, fun h => by rw [hp] at h; cases h⟩
    replace ihx := ihx.1
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', rv, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk2, w', rw', Ne2, Ue2, e2⟩ := ihx Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨gt, hgt, hgtv⟩ := hLamC.typ t kk ht
    refine ⟨hk, v', rv, max 1 (max Ne1 Ne2), fun hu => by
      have := Ue1 hu; have := Ue2 hu; omega, fun f' hf' => ?_⟩
    have ecnd : feval G O P f' env' (.FunctionInvocation t tpt [x']) = .Ok (.BoolV true) := by
      simp only [fevalA, feval_listA, e2 f' (by omega)]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
      exact hgtv v w' hk2 rw'
    simp [fevalA, feval_boolA, ecnd, e1 f' (by omega)]
  | @guardTyp Θ _ k ts ks as as' p e e' hpf hts _ hat _ _ iha ih ihp =>
    refine ⟨?_, fun h => by rw [hpf] at h; cases h⟩
    replace iha := iha.1
    replace ih := ih.1
    replace ihp := ihp.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨vs, hvs⟩ : ∃ vs, fevalA A Gs O Ps fuel env (.Tuple as) = .Ok (.TupleV vs) := by
      rcases hat with hat | ⟨-, f, es, rfl, hsub⟩
      · exact total_tuple hO (envOk_all hΓ).has hat fuel
      · simp only [fevalA] at hv
        split at hv
        · split at hv
          · next ws hws => exact tuple_sub hws hsub
          · cases hv
          · cases hv
        · cases hv
        · cases hv
    obtain ⟨hk, v', rv, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨-, v1, rv1, Ne2, Ue2, e2⟩ := ihp Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨-, t', rt, Ne3, Ue3, e3⟩ := iha Bf env env' hΓ hTy fuel hfn _ hvs
    obtain ⟨vs', rfl, -⟩ := vk_tuple_inv rt
    refine ⟨hk, v', rv, max 1 (max Ne1 (max Ne2 Ne3)), fun hu => by
      have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega, fun f' hf' => ?_⟩
    obtain ⟨b, hb⟩ := guard_ok (P := P) (O := O) (fuel := f') (by omega)
      (fun t ht => hLamC.bool t (hts t ht)) (eval_tuple_inv (e3 f' (by omega)))
    have hpt : feval_bool G O P f' env' p = .Ok true := by
      have h2 := e2 f' (by omega)
      simp only [fevalA] at h2
      cases hp : feval_bool G O P f' env' p with
      | Ok c => rw [hp] at h2; cases c <;> simp at h2 ⊢
      | Stuck => rw [hp] at h2; cases h2
      | OutOfFuel => rw [hp] at h2; cases h2
    have himp : feval_bool G O P f' env' (.Implies (andE (guardCalls ts as')) p) = .Ok true := by
      rw [feval_boolA]
      cases b <;> simp [fevalA, feval_boolA, hb, hpt]
    rw [fevalA, himp]
    exact e1 f' (by omega)
  | @varTyp Θ _ t y kk k tpt e x' e' hp hy ht _ ih =>
    refine ⟨?_, fun h => by rw [hp] at h; cases h⟩
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', rv, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨w, -, hk2, w', rw', e2⟩ := hΓ y x' kk hy
    obtain ⟨gt, hgt, hgtv⟩ := hLamC.typ t kk ht
    refine ⟨hk, v', rv, max 1 (max Ne1 Bf), fun hu => by
      have := Ue1 hu; omega, fun f' hf' => ?_⟩
    have ecnd : feval G O P f' env' (.FunctionInvocation t tpt [x']) = .Ok (.BoolV true) := by
      simp only [fevalA, feval_listA, e2 f' (by omega)]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
      exact hgtv w w' hk2 rw'
    simp [fevalA, feval_boolA, ecnd, e1 f' (by omega)]
  | @appTyp Θ _ t kk k tpt g x' e' es ht _ _ ihx ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihx := ihx.1
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', rv, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next w hw =>
      obtain ⟨hk2, w', rw', Ne2, Ue2, e2⟩ := ihx Bf env env' hΓ hTy fuel hfn w hw
      obtain ⟨gt, hgt, hgtv⟩ := hLamC.typ t kk ht
      refine ⟨hk, v', rv, max 1 (max Ne1 Ne2), fun hu => by
        have := Ue1 hu; have := Ue2 hu; omega, fun f' hf' => ?_⟩
      have ecnd : feval G O P f' env' (.FunctionInvocation t tpt [x']) = .Ok (.BoolV true) := by
        simp only [fevalA, feval_listA, e2 f' (by omega)]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
        exact hgtv w w' hk2 rw'
      simp [fevalA, feval_boolA, ecnd, e1 f' (by omega)]
    · cases hv
    · cases hv
  | @appResTyp Θ _ t g ks k0 k tpt f f' x' e' es es' hg ht _ _ _ _ ihf iha ihx ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihf := ihf.1
    replace iha := iha.1
    replace ihx := ihx.1
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', rv, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨-, w', rw', Ne2, Ue2, e2⟩ := ihx Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next w hw =>
      obtain ⟨hkf, -⟩ := ihf Bf env env' hΓ hTy fuel hfn w hw
      cases hkf with
      | code hcd =>
      split at hv
      · next vs hvs =>
        obtain ⟨hHas, -⟩ := iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨gt, hgt, hgtv⟩ := hLamC.app g t ht ks k0 hg
        refine ⟨hk, v', rv, max 1 (max Ne1 Ne2), fun hu => by
          have := Ue1 hu; have := Ue2 hu; omega, fun f' hf' => ?_⟩
        have ecnd : feval G O P f' env' (.FunctionInvocation t tpt [x']) = .Ok (.BoolV true) := by
          simp only [fevalA, feval_listA, e2 f' (by omega)]
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
          exact hgtv w vs fuel v w' hcd hHas
            ((Inox.FMono.fapply_mono_allA hO hAle (Int.le_refl _) _ _).ok hv) rw'
        simp [fevalA, feval_boolA, ecnd, e1 f' (by omega)]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @unintRes Θ _ f c g t ks k k' tps θ tpt tps' tpc es es2 e' hu htt hte hg ht _ _ hts _ _ _ iha ih _ =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', rv, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Ok v := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEvalAt, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, -, hty⟩ := hUnA f θ c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne2, Ue2, e2⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨-, r', rr, gg, hgg, hggv⟩ :=
        hAppI g ks k' hg _ hcd j _ hc hb vs vs' hHas hvrs fuel hfn v hfa
      have hty := hty t ht ks k' hg hHas r' rr
      refine ⟨hk, v', rv, max (max Bf Ne1) Ne2, fun hu => by
        have := Ue1 hu; have := Ue2 hu; omega, fun f' hf' => ?_⟩
      have ey : feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok (.IntV j) := by
        simp only [fevalA, feval_listA]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
        exact hgcv
      have es := eval_tuple_inv (e2 f' (by omega))
      have ecall : feval G O P f' env'
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es2)) = .Ok r' := by
        simp only [fevalA, feval_listA, ey, es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggv
      have ecnd_of : (∃ gt, G t = some gt ∧ gt [r'] = .Ok (.BoolV true)) →
          feval G O P f' env' (.FunctionInvocation t tpt
            [.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es2)]) =
            .Ok (.BoolV true) := fun ⟨gt, hgt, hgtv⟩ => by
        simp only [fevalA, feval_listA, ecall]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
        exact hgtv
      have hgd' : feval G O P f' env' (guardedRef ((S.at []).uguard f θ) es2
          (.FunctionInvocation t tpt
            [.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es2)])) =
          .Ok (.BoolV true) := by
        cases hug : (S.at []).uguard f θ with
        | none => exact ecnd_of (hty.1 hug)
        | some ts =>
          simp only [guardedRef]
          by_cases hlen : ts.length = vs'.length
          · obtain ⟨gs, hgs⟩ := guardVals_of_len hlen fun u hu' =>
              hLamC.bool u (hts ts hug u hu')
            exact implies_eval (andE_eval (guardCalls_eval (P := P) (O := O)
              (fuel := f') (by omega) es hgs)) fun hall =>
                ecnd_of ((hty.2 ts hug vs' hvrs).1 hlen gs hgs hall)
          · obtain ⟨b, hb'⟩ := guard_ok (P := P) (O := O) (fuel := f') (by omega)
              (fun u hu' => hLamC.bool u (hts ts hug u hu')) es
            exact implies_eval hb' fun _ => ecnd_of ((hty.2 ts hug vs' hvrs).2 hlen)
      rw [fevalA, feval_boolA, hgd']
      exact e1 f' (by omega)
    · cases hv
    · cases hv
  | @inline Θ Γ f tps es e' k ps body hf hl _ _ ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨tparams, hFS, hFT⟩ := hInl f ps body hf
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv (hSrc.inl _ _ _ hf) hFS hv
      have hE : EnvOk G O P S.cmap C S.kinds Cd Bf (inlineCtx Γ ps es)
          (Env.Env (bind_types tparams tps (env_types env)) bs) env' CT := envOk_inline hΓ hvs hbs
      have hTy0 := tyOk_inlEnv hO S hFT hTy tps bs
      obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb Bf _ env' hE hTy0 (fuel - 1) (by omega) v hbody
      exact ⟨hk, v', rv, (max Bf Ne2), fun hu => by have := Ue2 hu; omega, fun f' hf' => e2 f'
          (by omega)⟩
    · cases hv
    · cases hv
  | @inlineArgs Θ Γ ω f tps es e' k ps body E st b0 hf hl hz _ _ _ _ iha ihb _ =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨tparams, hFS, hFT⟩ := hInl f ps body hf
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv (hSrc.inl _ _ _ hf) hFS hv
      obtain ⟨B1, hB1, hu1, hE⟩ := envOk_args (tys := bind_types tparams tps (env_types env)) hΓ hvs
        hbs hz fun p a k hp => (iha p a k hp).1 Bf env env' hΓ hTy fuel hfn
      have hTy0 := tyOk_inlEnv hO S hFT hTy tps bs
      obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb B1 _ env' hE hTy0 (fuel - 1) (by omega) v hbody
      exact ⟨hk, v', rv, (max Bf Ne2), fun hu => by have := Ue2 hu; have := hu1 hu; omega,
        fun f' hf' => e2 f' (by omega)⟩
    · cases hv
    · cases hv
  | @beta Θ Γ ps b es e' k hβ _ _ _ ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    cases env with
    | Env tys vars =>
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      simp only [capture, (LSig.Applies.beta (S := S) ps b _ hβ).2,
        fapplyA_unfold (LSig.Applies.beta (S := S) ps b _ hβ).1] at hv
      split at hv
      · cases hv
      · next hpos =>
        split at hv
        · next bs hbs =>
          have hE : EnvOk G O P S.cmap C S.kinds Cd Bf (betaCtx Γ (param_ids ps) es (.Lambda ps b))
              (Env.Env tys (append_env bs (sort_bindings (trim_vars (.Lambda ps b) [] vars)))) env' CT := by
            intro p y k' hp
            unfold betaCtx at hp
            split at hp
            · next hmem =>
              unfold inlineCtx at hp
              split at hp
              · next x hx =>
                obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
                obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ x y k' hp
                simp only [fevalA, h1, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using lookup_append_of _ hw1, h2, u', h3, h4⟩
              · next i hx =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hp
                obtain ⟨rfl, rfl⟩ := hp
                obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
                simp only [fevalA, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using lookup_append_of _ hw1, .int i, _,
                  ⟨⟨_, rfl⟩, rfl⟩, fun _ _ => by simp only [fevalA]⟩
              · cases hp
            · next hmem =>
              split at hp
              · next hfr =>
                obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ p y k' hp
                refine ⟨u, ?_, h2, u', h3, h4⟩
                simp only [env_vars] at h1 ⊢
                rw [lookup_append_not _ hbs hmem, Inox.Canon.lookup_sort_trim hfr]
                exact h1
              · cases hp
          obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb Bf _ env' hE hTy (fuel - 1) (by omega) v hv
          exact ⟨hk, v', rv, (max Bf Ne2), fun hu => by have := Ue2 hu; omega, fun f' hf' => e2 f'
              (by omega)⟩
        · cases hv
        · cases hv
    · cases hv
    · cases hv
  | @betaInl Θ Γ f tps ps b es e' k hf hβ _ _ _ ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨tparams, hFS, hFT⟩ := hInl f [] (.Lambda ps b) hf
    simp only [fevalA] at hv
    split at hv
    · next cl hcl =>
      split at hv
      · next vs hvs =>
        split at hcl
        · next ws hws =>
          obtain ⟨_, bs0, hbs0, hbody⟩ := fcall_inv (hSrc.inl _ _ _ hf) hFS hcl
          simp only [bind_all] at hbs0
          cases ws with
          | cons _ _ => simp at hbs0
          | nil =>
          simp only [Result.Ok.injEq] at hbs0
          subst hbs0
          simp only [fevalA, Result.Ok.injEq] at hbody
          subst hbody
          simp only [capture, (LSig.Applies.beta (S := S) ps b _ hβ).2,
        fapplyA_unfold (LSig.Applies.beta (S := S) ps b _ hβ).1] at hv
          split at hv
          · cases hv
          · next hpos =>
            split at hv
            · next bs hbs =>
              have hE : EnvOk G O P S.cmap C S.kinds Cd Bf (inlineCtx Γ (param_ids ps) es)
                  (Env.Env (bind_types tparams tps (env_types env)) (append_env bs [])) env' CT := by
                intro p y k' hp
                unfold inlineCtx at hp
                split at hp
                · next x hx =>
                  obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
                  obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ x y k' hp
                  simp only [fevalA, h1, Result.Ok.injEq] at hw2
                  subst hw2
                  exact ⟨_, by simpa [env_vars] using lookup_append_of [] hw1, h2, u', h3, h4⟩
                · next i hx =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hp
                  obtain ⟨rfl, rfl⟩ := hp
                  obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
                  simp only [fevalA, Result.Ok.injEq] at hw2
                  subst hw2
                  exact ⟨_, by simpa [env_vars] using lookup_append_of [] hw1, .int i, _,
                    ⟨⟨_, rfl⟩, rfl⟩, fun _ _ => by simp only [fevalA]⟩
                · cases hp
              have hTy0 := tyOk_inlEnv hO S (hFT · ·) hTy tps (append_env bs [])
              obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb Bf _ env' hE hTy0 (fuel - 1) (by omega) v hv
              exact ⟨hk, v', rv, (max Bf Ne2), fun hu => by have := Ue2 hu; omega,
                fun f' hf' => e2 f' (by omega)⟩
            · cases hv
            · cases hv
        · cases hcl
        · cases hcl
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @tupleSel Θ Γ es i e e' k hi _ _ ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next t ht =>
      split at hv
      · exact ih Bf env env' hΓ hTy fuel hfn v (nth_eval es
          (eval_tuple_inv (by simp only [fevalA]; exact ht)) hi hv)
      · cases hv
    · cases hv
    · cases hv
  | @tupSel Θ Γ e e' i _ ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next t ht =>
      split at hv
      · obtain ⟨_, t', rt, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn _ ht
        obtain ⟨vs', rfl, hvrs⟩ := any_tuple_inv rt
        obtain ⟨v', hv', rv⟩ := nth_anyRs hvrs hv
        refine ⟨.any _, v', vk_any.mpr rv, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf' => ?_⟩
        simp only [fevalA, e1 f (by omega), hv']
      · cases hv
    · cases hv
    · cases hv
  | @tupSelK Θ Γ e e' i ks k _ hk ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next t ht =>
      split at hv
      · next vs =>
        obtain ⟨hh, t', rt, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn _ ht
        obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
        obtain ⟨hkv, v', hv', rv⟩ := nth_vks hh hvks hk hv
        refine ⟨hkv, v', rv, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf' => ?_⟩
        simp only [fevalA, e1 f (by omega), hv']
      · cases hv
    · cases hv
    · cases hv
  | @tdSel Θ Γ e e' i c f' fs ks k _ hc hf hk ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨ps, hP, rfl, hnd⟩ := hC.tctor c fs hc
    simp only [fevalA] at hv
    split at hv
    · next t ht =>
      split at hv
      · next vs =>
        obtain ⟨hh, t', rt, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn _ ht
        cases hh with
        | tupd hh =>
        cases t' <;> simp only [VK] at rt
        obtain ⟨rfl, hvks⟩ := rt
        obtain ⟨hkv, v', hv', rv⟩ := nth_vks hh hvks hk hv
        refine ⟨hkv, v', rv, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf' => ?_⟩
        cases P with
        | Program fns' cs' ss' is' eqs' _ =>
        obtain ⟨s', tp0', eq0', hcs', _⟩ := hP
        simp only [fevalA, e1 f (by omega), hcs', select_nth hnd hf hv', Graph.Reads.sel]
      · cases hv
    · cases hv
    · cases hv
  | @tdMk Θ _ c fs ks es es' tps' _ hc iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨ps, hP, -, -⟩ := hC.tctor c fs hc
    obtain ⟨hks, t', rt, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      cases hv
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      refine ⟨.tupd hks, .ADTV c (erase_all (O.resolve_all (env_types env') tps')) vs',
        ⟨rfl, hvks⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      simp only [fevalA, eval_tuple_inv (e1 f (by omega))]
      rw [construct_of hP]
    all_goals cases hv
  | @tupAny Θ Γ ks es es' _ hp iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      cases hv
      obtain ⟨_, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      exact ⟨.any _, .TupleV vs', vks_any hp hvks, Ne1, Ue1, e1⟩
    all_goals cases hv
  | @adt Θ _ c c' ks tps tps' es es' hc _ hp _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hown := hSrc.own c hc.1
    have hbd : S.builds c = true := hc.2.2
    replace hc := ctorAt_val hO hC hTy hc
    obtain ⟨_, fs, fs', hS, hP, _⟩ := hC.ctor c _ c' hc
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      cases fconstruct_ok hv
      obtain ⟨_, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hvrs := vks_anyRs hp hvks
      refine ⟨.any _, .ADTV c' (erase_all (O.resolve_all (env_types env') tps')) vs', vk_any.mpr (.adt hc (by rw [hown]; exact hvrs)),
        (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      simp only [fevalA, eval_tuple_inv (e1 f (by omega))]
      rw [construct_of hP]
    · cases hv
    · cases hv
  | @adtInvLet Θ _ c c' p fields B I J n0 ks k0 tps tps' es es' xs hc hv0 hq hx hl hlk hfr hI _ _ hk0
      ihi iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihi := ihi.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hq0 : S.quots c = false := hc.1
    have hown := hSrc.own c hc.1
    have hbd : S.builds c = true := hc.2.2
    replace hc := ctorAt_val hO hC hTy hc
    obtain ⟨_, fs, fs', _, hP, _⟩ := hC.ctor c _ c' hc
    obtain ⟨fns, cs, ss, is, eqm, ft, c0, s, s0, tpsS, eq, inv, tparams, hPs, hcs, hss, hfun⟩ :=
      hC.inv c p fields B hv0
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hw := hv
      cases fconstruct_ok hw
      obtain ⟨hks, t', rt, Ne2, Ue2, e2⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hln := vks_length hvks
      have hvx : feval_listA A Gs O Ps fuel (.Env (env_types env) (letEnv xs vs []))
          (xs.map .Variable) = .Ok vs := vars_eval (letEnv_lookups hx (by omega))
      subst hPs
      rw [fconstructA] at hv
      simp only [hcs, hss] at hv
      have hI0 := fun (r : Result Value) (hB : fevalA A Gs O
          (.Program fns cs ss is eqm ft) fuel (Env.Env (bind_types tparams tps (env_types env))
            [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)]) B = r) =>
        (instInv_eval (f1 := fuel) (tps := erase_all (O.resolve_all (env_types env) tps))
          (env1 := Env.Env (bind_types tparams tps (env_types env))
            [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
          (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ hvx rfl
            (fun _ _ h => LSig.Selects.none (Gs := Gs) _ (LSig.plainFields_pick hq h)) n0 B I
            hI).symm.trans hB
      cases env' with
      | Env tys' l' =>
      have hE : EnvOk G O P S.cmap C S.kinds Cd Bf (varsCtx xs ks)
          (.Env (env_types env) (letEnv xs vs [])) (.Env tys' (letEnv xs vs' l')) CT :=
        envOk_vars hx hlk hks hvks
      have hTx : TyOk O Θ (.Env (env_types env) (letEnv xs vs [])) :=
        tyOk_types hTy rfl
      split at hv
      · next holds hcall =>
        split at hv
        · obtain ⟨_, bs, hbs, hB⟩ := fcall_inv (hSrc.inv _ _ hv0 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hcs hss) hfun hcall
          simp only [bind_all, Result.Ok.injEq] at hbs
          subst hbs
          replace hB := hI0 _ ((Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).ok hB)
          obtain ⟨_, w', r1, Ne1, Ue1, e1⟩ := ihi Bf _ _ hE hTx fuel hfn _ hB
          rw [vk_bool_eq r1] at e1
          have hk : Has S.kinds Cd k0 (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)
              := by
            rcases hk0 with ⟨rfl, -⟩ | ⟨s1, rfl, hs1, hcl⟩
            · exact .any _
            · have hs1' := (congrArg (fun l => S.kinds c (erase_all l)) (resolve_all_tyAt hO hTy hcl)).trans hs1
              exact .data hs1' hks (hSrc.good (.inl hbd) (fun h => absurd (hq0.symm.trans h) (by simp)) hAle hw hs1' hks)
          refine ⟨hk, .ADTV c' (erase_all (O.resolve_all tys' tps')) vs',
            (by
              rcases hk0 with ⟨rfl, hp⟩ | ⟨s1, rfl, hs1, hcl⟩
              · exact vk_any.mpr (.adt hc (by rw [hown]; exact vks_anyRs hp hvks))
              · exact vk_data.mpr (.mk hc (by rw [resolve_all_tyAt hO hTy hcl]; exact hs1)
                  (vks_rels.mp (by rw [hown]; exact hvks)))), (max Bf
                (max Ne1 Ne2)), fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          have hl2 := list_length (eval_tuple_inv (e2 f (by omega)))
          rw [lets_ok hfr hl (eval_tuple_inv (e2 f (by omega)))]
          simp only [fevalA, feval_boolA, e1 f (by omega), dite_true,
            vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := f) (tys := tys')
              (letEnv_lookups (vs := vs') (l := l') hx (by omega))]
          rw [construct_of hP]
          rfl
        · obtain ⟨_, bs, hbs, hB⟩ := fcall_inv (hSrc.inv _ _ hv0 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hcs hss) hfun hcall
          simp only [bind_all, Result.Ok.injEq] at hbs
          subst hbs
          replace hB := hI0 _ ((Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).ok hB)
          obtain ⟨hkI, -⟩ := ihi Bf _ _ hE hTx fuel hfn _ hB
          cases hkI with
          | prim h => simp [IsPrim] at h
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @adtInvCall Θ _ c c' f q J ks k0 tps tps' es es' xs hc hf0 hsep hx hl hlk hfr _ _ hk0 ihi iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihi := ihi.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hc0 := hc
    have hbd : S.builds c = true := hc.2.2
    replace hc := ctorAt_val hO hC hTy hc
    obtain ⟨_, fs, fs', _, hP, _⟩ := hC.ctor c _ c' hc
    obtain ⟨fns, cs, ss, is, eqm, ft, c1, s, fs1, s0, tpsS, eq, hPs, hcs, hss⟩ := hC.invFn c f hf0
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hw := hv
      cases fconstruct_ok hw
      obtain ⟨hks, t', rt, Ne2, Ue2, e2⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hln := vks_length hvks
      cases env' with
      | Env tys' l' =>
      obtain ⟨hk, hvk⟩ := invCall_val (tys' := tys') (tps' := tps') hO hC hSrc hTy hc0 hf0 hsep hk0 hks hvks
      have hE := envOk_one (G := G) (O := O) (P := P) (B := Bf) (q := q)
        (tys := env_types env) hk hvk (fun n _ => eval_ctor_vars (l' := l') hP hx (by omega) n)
      have hTx : TyOk O Θ (.Env (env_types env)
          [.Binding q (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)]) :=
        tyOk_types hTy rfl
      subst hPs
      rw [fconstructA] at hv
      simp only [hcs, hss] at hv
      split at hv
      · next holds hcall =>
        have hB : fevalA A Gs O (.Program fns cs ss is eqm ft) fuel (.Env (env_types env)
            [.Binding q (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
            (.FunctionInvocation f tps [.Variable q]) = .Ok holds := by
          rw [eval_call_var]; exact hcall
        split at hv
        · obtain ⟨_, w', r1, Ne1, Ue1, e1⟩ := ihi Bf _ _ hE hTx fuel hfn _ hB
          rw [vk_bool_eq r1] at e1
          refine ⟨hk, _, hvk, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          have hl2 := list_length (eval_tuple_inv (e2 f (by omega)))
          rw [lets_ok hfr hl (eval_tuple_inv (e2 f (by omega)))]
          simp only [fevalA, feval_boolA, e1 f (by omega), dite_true,
            vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := f) (tys := tys')
              (letEnv_lookups (vs := vs') (l := l') hx (by omega))]
          rw [construct_of hP]
          rfl
        · obtain ⟨hkI, -⟩ := ihi Bf _ _ hE hTx fuel hfn _ hB
          cases hkI with
          | prim h => simp [IsPrim] at h
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @adtInvCallB Θ _ c c' f q J ks k0 tps tps' es es' xs n1 hc hf0 hsep hx hl hlk hfr hi _ hk0 iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hc0 := hc
    have hq0 : S.quots c = false := hc.1
    have hbd : S.builds c = true := hc.2.2
    replace hc := ctorAt_val hO hC hTy hc
    obtain ⟨_, fs, fs', _, hP, _⟩ := hC.ctor c _ c' hc
    obtain ⟨fns, cs, ss, is, eqm, ft, c1, s, fs1, s0, tpsS, eq, hPs, hcs, hss⟩ := hC.invFn c f hf0
    have hlow : Lowers (S.invB.at Θ) _ _ _ _ := (lowers_sound _ n1).1 _ _ _ _ hi
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hw := hv
      cases fconstruct_ok hw
      obtain ⟨hks, t', rt, Ne2, Ue2, e2⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hln := vks_length hvks
      have hkC : Has S.kinds Cd k0 (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) := by
        rcases hk0 with ⟨rfl, -⟩ | ⟨s1, rfl, hs1, hcl⟩
        · exact .any _
        · have hs1' := (congrArg (fun l => S.kinds c (erase_all l)) (resolve_all_tyAt hO hTy hcl)).trans hs1
          exact .data hs1' hks (hSrc.good (.inl hbd) (fun h => absurd (hq0.symm.trans h) (by simp)) hAle hw hs1' hks)
      cases env' with
      | Env tys' l' =>
      obtain ⟨hk, hvk⟩ := invCallB_val (tys' := tys') (tps' := tps') hO hC hSrc hTy hc0 hk0 hks hvks
      have hE := envOk_one (G := G) (O := O) (P := P) (B := Bf) (q := q)
        (tys := env_types env) hk hvk (fun n _ => eval_ctor_vars (l' := l') hP hx (by omega) n)
      have hTx : TyOk O Θ (.Env (env_types env)
          [.Binding q (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)]) :=
        tyOk_types hTy rfl
      have hI := hSrc.call hsep hlow Bf _ _ hE hTx
      subst hPs
      rw [fconstructA] at hv
      simp only [hcs, hss] at hv
      split at hv
      · next holds hcall =>
        have hB : feval Gs O (.Program fns cs ss is eqm ft) fuel (.Env (env_types env)
            [.Binding q (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
            (.FunctionInvocation f tps [.Variable q]) = .Ok holds := by
          rw [eval_call_var]; exact (Inox.FMono.fcall_mono_allA hO hAle (Int.le_refl _) _ _ _ _).ok hcall
        split at hv
        · obtain ⟨w', r1, Ne1, hNe1, e1⟩ := hI.1 fuel _ hB
          rw [vk_bool_eq r1] at e1
          refine ⟨hkC, _, hvk, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue2 hu; omega, fun f hf => ?_⟩
          have hl2 := list_length (eval_tuple_inv (e2 f (by omega)))
          rw [lets_ok hfr hl (eval_tuple_inv (e2 f (by omega)))]
          simp only [fevalA, feval_boolA, e1 f (by omega), dite_true,
            vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := f) (tys := tys')
              (letEnv_lookups (vs := vs') (l := l') hx (by omega))]
          rw [construct_of hP]
          rfl
        · obtain ⟨w', r1, -⟩ := hI.1 fuel _ hB
          have h1 := r1.1
          simp [IsPrim] at h1
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @adtInvProp Θ _ c c' f g ks k0 kp tps tps' es es' xs hc hf0 hg0 hkp hsep _ hx hl hlk hfr _ hk0 iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hc0 := hc
    replace hc := ctorAt_val hO hC hTy hc
    obtain ⟨_, fs, fs', _, hP, _⟩ := hC.ctor c _ c' hc
    obtain ⟨fns, cs, ss, is, eqm, ft, c1, s, fs1, s0, tpsS, eq, hPs, hcs, hss⟩ := hC.invFn c f hf0
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hw := hv
      cases fconstruct_ok hw
      obtain ⟨hks, t', rt, Ne2, Ue2, e2⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hln := vks_length hvks
      cases env' with
      | Env tys' l' =>
      obtain ⟨hk, hvk⟩ := invCall_val (tys' := tys') (tps' := tps') hO hC hSrc hTy hc0 hf0 hsep hk0 hks hvks
      obtain ⟨-, hdec⟩ := hSrc.invP (tenv' := tys') hf0 hg0 hkp hk hvk
      have hJ : (asmC G O P).as (.Env tys' (letEnv xs vs' l'))
          (.FunctionInvocation g [] [.ADT c' tps' (xs.map .Variable)]) = some true := by
        rw [as_invProp hO hP hx (by omega)]
        subst hPs
        rw [fconstructA] at hv
        simp only [hcs, hss] at hv
        split at hv
        · next holds hcall =>
          have hcallC := (Inox.FMono.fcall_mono_allA hO hAle (Int.le_refl _) _ _ _ _).ok hcall
          refine (hdec fuel holds hcallC).2 true ?_
          split at hv
          · rfl
          · next t penv =>
            split at hv
            · next ht => exact hAle.2 _ _ _ ht
            · cases hv
            · cases hv
          · cases hv
        · cases hv
        · cases hv
      refine ⟨hk, _, hvk, max Bf Ne2, fun hu => by have := Ue2 hu; omega, fun f' hf' => ?_⟩
      rw [lets_ok hfr hl (eval_tuple_inv (e2 f' (by omega)))]
      rw [fevalA, hJ]
      exact eval_ctor_vars hP hx (by omega) f'
    · cases hv
    · cases hv
  | @setLet Θ _ t b' es es' e ef xs ks k0 hok hs hef hx hl hlk hfr _ _ _ iha ihb =>
    refine ⟨?_, fun hp => by
      cases t <;> simp [setArgs] at hs <;> simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨vs, hvs⟩ := set_ok_list hs hv
    obtain ⟨hks, t', rt, Ne2, Ue2, e2⟩ :=
      iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
    obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
    have hln := vks_length hvks
    cases env' with
    | Env tys' l' =>
    have hE : EnvOk G O P S.cmap C S.kinds Cd Bf (varsCtx xs ks)
        (.Env (env_types env) (letEnv xs vs [])) (.Env tys' (letEnv xs vs' l')) CT :=
      envOk_vars hx hlk hks hvks
    have hTx : TyOk O Θ (.Env (env_types env) (letEnv xs vs [])) :=
      tyOk_types hTy rfl
    have hv2 : fevalA A Gs O Ps fuel (.Env (env_types env) (letEnv xs vs []))
        (setFillR t xs.reverse) = .Ok v := by
      cases env with
      | Env tys l =>
      simp only [env_types]
      rw [← set_vars rfl hs hvs (letEnv_lookups (vs := vs) (l := []) hx (by omega))]
      exact hv
    obtain ⟨hk, w', r1, Ne1, Ue1, e1⟩ := ihb Bf _ _ hE hTx fuel hfn _ hv2
    refine ⟨hk, w', r1, max Bf (max Ne1 Ne2), fun hu => by have := Ue1 hu; have := Ue2 hu; omega,
      fun f hf => ?_⟩
    rw [lets_ok hfr hl (eval_tuple_inv (e2 f (by omega)))]
    exact e1 f (by omega)
  | @finiteMapLet Θ _ ps d b' K V kk kf ws z es' ks k0 hok hkf hx hl hlk hw hfr _ _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨vs, hvs⟩ := map_ok_list hv
    obtain ⟨hks, t', rt, Ne2, Ue2, e2⟩ :=
      iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
    obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
    have hln := vks_length hvks
    have hl1 := list_length hvs
    cases env' with
    | Env tys' l' =>
    have hE : EnvOk G O P S.cmap C S.kinds Cd Bf (varsCtx (ws ++ [z]) ks)
        (.Env (env_types env) (letEnv (ws ++ [z]) vs [])) (.Env tys' (letEnv (ws ++ [z]) vs' l')) CT :=
      envOk_vars hx hlk hks hvks
    have hTx : TyOk O Θ (.Env (env_types env) (letEnv (ws ++ [z]) vs [])) :=
      tyOk_types hTy rfl
    have hv2 : fevalA A Gs O Ps fuel (.Env (env_types env) (letEnv (ws ++ [z]) vs []))
        (.FiniteMap (pairVars ws) (.Variable z) K V) = .Ok v := by
      rw [← map_vars (env := env) (env' := .Env (env_types env) (letEnv (ws ++ [z]) vs []))
        (by simp [env_types]) hvs
        (letEnv_lookups (vs := vs) (l := []) hx (by simp [pairArgs_length] at hl1 ⊢; omega))]
      exact hv
    obtain ⟨hk, w', r1, Ne1, Ue1, e1⟩ := ihb Bf _ _ hE hTx fuel hfn _ hv2
    refine ⟨hk, w', r1, max Bf (max Ne1 Ne2), fun hu => by have := Ue1 hu; have := Ue2 hu; omega,
      fun f hf => ?_⟩
    rw [lets_ok hfr hl (eval_tuple_inv (e2 f (by omega)))]
    exact e1 f (by omega)
  | @adtInv Θ _ c c' p fields B I J n0 ks k0 tps tps' es es' hc hv0 hq hI _ _ hk0 _ ihi iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihi := ihi.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hq0 : S.quots c = false := hc.1
    have hown := hSrc.own c hc.1
    have hbd : S.builds c = true := hc.2.2
    replace hc := ctorAt_val hO hC hTy hc
    obtain ⟨_, fs, fs', _, hP, _⟩ := hC.ctor c _ c' hc
    obtain ⟨fns, cs, ss, is, eqm, ft, c0, s, s0, tpsS, eq, inv, tparams, hPs, hcs, hss, hfun⟩ :=
      hC.inv c p fields B hv0
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hw := hv
      cases fconstruct_ok hw
      subst hPs
      rw [fconstructA] at hv
      simp only [hcs, hss] at hv
      split at hv
      · next holds hcall =>
        split at hv
        · obtain ⟨_, bs, hbs, hB⟩ := fcall_inv (hSrc.inv _ _ hv0 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hcs hss) hfun hcall
          simp only [bind_all, Result.Ok.injEq] at hbs
          subst hbs
          have hI' :
              fevalA A Gs O (.Program fns cs ss is eqm ft) fuel env I = .Ok (.BoolV true) := by
            replace hB := (Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).ok hB
            rw [← instInv_eval (f1 := fuel) (tps := erase_all (O.resolve_all (env_types env)
                tps))
              (env1 := Env.Env (bind_types tparams tps (env_types env))
                [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
              (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ hvs rfl
            (fun _ _ h => LSig.Selects.none (Gs := Gs) _ (LSig.plainFields_pick hq h)) n0 B I hI]
            exact hB
          obtain ⟨_, w', r1, Ne1, Ue1, e1⟩ := ihi Bf env env' hΓ hTy fuel hfn _ hI'
          rw [vk_bool_eq r1] at e1
          obtain ⟨hks, t', rt, Ne2, Ue2, e2⟩ :=
            iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
          obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
          have hk : Has S.kinds Cd k0 (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)
              := by
            rcases hk0 with ⟨rfl, -⟩ | ⟨s1, rfl, hs1, hcl⟩
            · exact .any _
            · have hs1' := (congrArg (fun l => S.kinds c (erase_all l)) (resolve_all_tyAt hO hTy hcl)).trans hs1
              exact .data hs1' hks (hSrc.good (.inl hbd) (fun h => absurd (hq0.symm.trans h) (by simp)) hAle hw hs1' hks)
          refine ⟨hk, .ADTV c' (erase_all (O.resolve_all (env_types env') tps')) vs',
            (by
              rcases hk0 with ⟨rfl, hp⟩ | ⟨s1, rfl, hs1, hcl⟩
              · exact vk_any.mpr (.adt hc (by rw [hown]; exact vks_anyRs hp hvks))
              · exact vk_data.mpr (.mk hc (by rw [resolve_all_tyAt hO hTy hcl]; exact hs1)
                  (vks_rels.mp (by rw [hown]; exact hvks)))), (max Bf
                (max Ne1 Ne2)), fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, feval_boolA, e1 f (by omega), dite_true,
            eval_tuple_inv (e2 f (by omega))]
          rw [construct_of hP]
        · -- an invariant that is a proposition has no lowering
          obtain ⟨_, bs, hbs, hB⟩ := fcall_inv (hSrc.inv _ _ hv0 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hcs hss) hfun hcall
          simp only [bind_all, Result.Ok.injEq] at hbs
          subst hbs
          replace hB := (Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).ok hB
          rw [instInv_eval (f1 := fuel) (tps := erase_all (O.resolve_all (env_types env)
                tps))
              (env1 := Env.Env (bind_types tparams tps (env_types env))
                [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
              (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ hvs rfl
            (fun _ _ h => LSig.Selects.none (Gs := Gs) _ (LSig.plainFields_pick hq h)) n0 B I hI]
            at hB
          obtain ⟨hkI, -⟩ := ihi Bf env env' hΓ hTy fuel hfn _ hB
          cases hkI with
          | prim h => simp [IsPrim] at h
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @isCtor Θ _ e e' c c' hc _ ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn va ha
      cases va with
      | ADTV d tps ws =>
        obtain ⟨d', tps', ws', θ, rfl, hd, -⟩ := any_adt_inv ra
        simp only at hv
        cases hv
        have hiff : (c = d) ↔ (c' = d') := by
          constructor
          · intro h; subst h; exact Option.some.inj ((hC.ctor1 c c' hc _).symm.trans hd)
          · intro h; subst h; exact hC.ctorInj _ [] _ _ _ (hC.ctor1 c c' hc _) hd
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA, e1 f (by omega)]
        simp [hiff]
      | _ => simp at hv
    · cases hv
    · cases hv
  | @isCtorData Θ _ e e' c c' s0 hc _ ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn va ha
      cases vk_data.mp ra with
      | @mk d d' tps tps' _ _ ws ws' hd hdk _ =>
        cases hka with
        | @data _ _ _ ks _ hck _ _ =>
        obtain rfl := hC.kindsFn hck hdk
        have hc : S.ctors c tps = some c' := hC.targs _ _ _ _ hck ▸ hc
        simp only at hv
        cases hv
        have hiff : (c = d) ↔ (c' = d') := by
          constructor
          · intro h; subst h; exact Option.some.inj (hc.symm.trans hd)
          · intro h; subst h; exact hC.ctorInj _ _ _ _ _ hc hd
        refine ⟨.prim rfl, _, ⟨rfl, rfl⟩, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA, e1 f (by omega)]
        simp [hiff]
    · cases hv
    · cases hv
  | @sel Θ _ e e' f0 f0' hf hqf _ ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA, LSig.Selects.none (Gs := Gs) _ hqf] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn va ha
      cases va with
      | ADTV c tps ws =>
        obtain ⟨c', tps', ws', θ, rfl, hc, hr⟩ := any_adt_inv ra
        obtain ⟨s1, fs, fs', hS, hP, hfs, hs1⟩ := hC.ctor c _ c' hc
        have hfq := hC.quotF c fs hS
        cases Ps with
        | Program fns cs ss is eqs _ =>
        cases P with
        | Program fns' cs' ss' is' eqs' _ =>
        obtain ⟨s, hcs⟩ := hS
        obtain ⟨s', tp0', eq0', hcs', _⟩ := hP
        simp only [hcs] at hv
        obtain ⟨hf, hsk⟩ := (hC.field1 _ _ hf s1).1.resolve_right
          fun hn => select_none hfs hn hv
        rw [own_of_select hSrc.own hfq hqf hv] at hr
        obtain ⟨v', hv', rv⟩ := select_any (hC.fieldInj s1) hfs (fun s0 ks hck => by
          obtain rfl := hs1 _ _ hck
          obtain ⟨fs0, ⟨_, hcs0⟩, hfk⟩ := hC.kinds c s0 _ ks hck
          rw [hcs] at hcs0
          cases hcs0
          exact hfk) hr hf hsk hv
        refine ⟨.any _, v', rv, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf' => ?_⟩
        simp only [fevalA, e1 f (by omega), hcs', hv', Graph.Reads.sel]
      | _ => simp at hv
    · cases hv
    · cases hv
  | @adtData Θ _ c c' s ks tps tps' es es' hc hk hcl _ _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hq0 : S.quots c = false := hc.1
    have hown := hSrc.own c hc.1
    have hbd : S.builds c = true := hc.2.2
    replace hc := ctorAt_val hO hC hTy hc
    obtain ⟨_, fs, fs', hS, hP, _⟩ := hC.ctor c _ c' hc
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      cases fconstruct_ok hv
      obtain ⟨hks, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hk' := (congrArg (fun l => S.kinds c (erase_all l)) (resolve_all_tyAt hO hTy hcl)).trans hk
      refine ⟨.data hk' hks (hSrc.good (.inl hbd) (fun h => absurd (hq0.symm.trans h) (by simp)) hAle hv hk' hks),
        .ADTV c' (erase_all (O.resolve_all (env_types env') tps')) vs',
        vk_data.mpr (.mk hc (by rw [resolve_all_tyAt hO hTy hcl]; exact hk) (vks_rels.mp (by rw [hown]; exact hvks))), (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      simp only [fevalA, eval_tuple_inv (e1 f (by omega))]
      rw [construct_of hP]
    · cases hv
    · cases hv
  | @selData Θ _ e e' f0 f0' s0 k0 hf hk hqf _ ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA, LSig.Selects.none (Gs := Gs) _ hqf] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn va ha
      cases vk_data.mp ra with
      | @mk c c' tps tps' _ _ ws ws' hc hck0 hws =>
        cases hka with
        | @data _ _ _ ks _ hck hks _ =>
        obtain rfl := hC.kindsFn hck hck0
        obtain ⟨s1, fs, fs', hS, hP, hfs, hs1⟩ := hC.ctor c _ c' hc
        obtain rfl := hs1 _ _ hck
        obtain ⟨fs0, hS0, hfk⟩ := hC.kinds c s0 _ ks hck
        have hfq := hC.quotF c fs hS
        cases Ps with
        | Program fns cs ss is eqs _ =>
        cases P with
        | Program fns' cs' ss' is' eqs' _ =>
        obtain ⟨s, hcs⟩ := hS
        obtain ⟨_, hcs0⟩ := hS0
        obtain ⟨s', tp0', eq0', hcs', _⟩ := hP
        rw [hcs] at hcs0
        cases hcs0
        simp only [hcs] at hv
        cases hck0.symm.trans hck
        rw [own_of_select hSrc.own hfq hqf hv] at hws
        obtain ⟨v', hv', rv⟩ := select_data (hC.fieldInj _) hfs hfk (vks_rels.mpr hws) hf hk hv
        refine ⟨select_has hfk hks hk hv, v', rv, (max Bf Ne1),
            fun hu => by have := Ue1 hu; omega, fun f hf' => ?_⟩
        simp only [fevalA, e1 f (by omega), hcs', hv', Graph.Reads.sel]
    · cases hv
    · cases hv
  | @quot Θ _ c c' g s k tps tps' tps0 a a' hq htp hc _ _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      cases fconstruct_ok hv
      simp only [feval_listA] at hvs
      split at hvs
      · next x hx =>
        cases hvs
        obtain ⟨hkx, x', rx, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn x hx
        obtain ⟨-, hT, gg, hgg, hab⟩ := hSrc.abs c _ g s k hq
        obtain ⟨_, _, _, -, hP, -⟩ := hC.ctor c _ c' hc
        have hT' := (congrArg (fun l => S.kinds c (erase_all l)) (resolve_all_tyAt hO hTy htp)).trans hT
        have hks := Has.tupleCons hkx .tupleNil
        have hgd := hSrc.good (.inr ⟨_, _, hq⟩) (fun _ => ⟨_, _, hq⟩) hAle hv hT' hks
        rw [resolve_all_tyAt hO hTy htp] at hgd ⊢
        obtain ⟨w', hw, rw'⟩ := hab x x' hkx hgd rx
        refine ⟨.data hT hks hgd, w', rw', max Bf (max Ne1 1),
          fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, feval_listA, e1 f (by omega), construct_of hP]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hw _ _ hc
      · cases hvs
      · cases hvs
    · cases hv
    · cases hv
  | @quotInv Θ _ c c' f g q s k tps tps' tps0 a a' b' J xs es' _ hq htp hc hf0 hb _ _ ihi iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihi := ihi.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨fns, cs, ss, is, eqm, ft, c1, s1, fs1, s0, tpsS, eq, hPs, hcs, hss⟩ := hC.invFn c f hf0
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hw := hv
      cases fconstruct_ok hw
      simp only [feval_listA] at hvs
      split at hvs
      · next x hx =>
        cases hvs
        obtain ⟨hkx, x', rx, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn x hx
        obtain ⟨-, hT, gg, hgg, hab⟩ := hSrc.abs c _ g s k hq
        obtain ⟨_, _, _, -, hP, -⟩ := hC.ctor c _ c' hc
        have hT' := (congrArg (fun l => S.kinds c (erase_all l)) (resolve_all_tyAt hO hTy htp)).trans hT
        have hks := Has.tupleCons hkx .tupleNil
        have hgd := hSrc.good (.inr ⟨_, _, hq⟩) (fun _ => ⟨_, _, hq⟩) hAle hw hT' hks
        have hgd' := hgd
        rw [resolve_all_tyAt hO hTy htp] at hgd'
        obtain ⟨w', hw', rw'⟩ := hab x x' hkx hgd' rx
        rw [← resolve_all_tyAt hO hTy htp] at rw'
        have hkv : Has S.kinds Cd (.data s) (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) [x]) :=
          .data hT' hks hgd
        -- the environment of the lowered assumption, where the representation has its value
        obtain ⟨env1, hlow, eb⟩ := repEnv_ok hb e1
        have eg : ∀ f', max (max fuel Ne1) 1 ≤ f' → feval G O P f' env1
            (.FunctionInvocation g tps' [.ADT c' tps0 [b']]) = .Ok w' := fun f' hf' => by
          simp only [fevalA, feval_listA, eb f' (by omega), construct_of hP]
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
          exact hw' _ _ hc
        have hE := envOk_one (G := G) (O := O) (P := P) (B := max Bf (max (max fuel Ne1) 1)) (q := q)
          (tys := env_types env) hkv rw' (fun n hn => eg n (by omega))
        have hTx : TyOk O Θ (.Env (env_types env)
            [.Binding q (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) [x])]) :=
          tyOk_types hTy rfl
        subst hPs
        rw [fconstructA] at hv
        simp only [hcs, hss] at hv
        split at hv
        · next holds hcall =>
          have hB : fevalA A Gs O (.Program fns cs ss is eqm ft) fuel (.Env (env_types env)
              [.Binding q (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) [x])])
              (.FunctionInvocation f tps [.Variable q]) = .Ok holds := by
            rw [eval_call_var]; exact hcall
          split at hv
          · obtain ⟨_, w1, r1, Ne2, Ue2, e2⟩ := ihi _ _ _ hE hTx fuel hfn _ hB
            rw [vk_bool_eq r1] at e2
            refine ⟨hkv, w', rw', max Bf (max Ne2 (max (max fuel Ne1) 1)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f' hf' => ?_⟩
            rw [hlow _ f' (by omega), fevalA]
            simp only [feval_boolA, e2 f' (by omega), dite_true, eg f' (by omega)]
          · obtain ⟨hkI, -⟩ := ihi _ _ _ hE hTx fuel hfn _ hB
            cases hkI with
            | prim h => simp [IsPrim] at h
          · cases hv
        · cases hv
        · cases hv
      · cases hvs
      · cases hvs
    · cases hv
    · cases hv
  | @read Θ _ f f' s k tps a a' hr _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hs, hGs, hrd⟩ := hSrc.read f s f' k hr
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      simp only [feval_listA] at hvs
      split at hvs
      · next x hx =>
        cases hvs
        obtain ⟨hkx, x', rx, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn x hx
        have hpos : ¬ fuel ≤ 0 := by
          intro h0; rw [fcallA, dite_eq_left h0] at hv; cases hv
        rw [fcallA, dite_eq_right_of_eq_false (eq_false hpos), hGs] at hv
        obtain ⟨r, r', h1, h2, h3, h4⟩ := hrd x x' hkx rx
        dsimp only at hv
        rw [h1] at hv
        cases hv
        refine ⟨h2, r', h3, Ne1, Ue1, fun f hf => ?_⟩
        rw [feval_select (e1 f hf)]
        exact h4
      · cases hvs
      · cases hvs
    · cases hv
    · cases hv

  | @selRead Θ _ f f' s k a a' hr _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hs, hGs, hrd⟩ := hSrc.selRead f s f' k hr
    rw [fevalA_select] at hv
    split at hv
    · next x hx =>
      obtain ⟨hkx, x', rx, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn x hx
      obtain ⟨r, r', h1, h2, h3, h4⟩ := hrd x x' hkx rx
      simp only [Graph.select, hGs, h1] at hv
      cases hv
      exact ⟨h2, r', h3, Ne1, Ue1, fun f hf => by rw [feval_select (e1 f hf)]; exact h4⟩
    · cases hv
    · cases hv

/-- `lowers_bothN` where the applications of the codes are known at all fuels. -/
theorem lowers_both [G.Reads] [S.Selects Gs] [G.Unfolds] [S.Applies Gs] {A : Asm} (hO : O.Sound) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : UnintsOk Gs G O Ps C Cd S CT)
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : GfCalls Gs G O Ps S C Cd CT)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hLv : Inox.FMono.Lv Gs O Ps A)
    (hA : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {ps ps' : List Param}
      {ks : List LK} {gs : List (Option Id)} {b b' : Expr}, S.loose = false →
      QuantPs S.qtys Θ ps ps' ks gs → S.quants = true →
      (guardsE (param_ids ps') gs = [] ∨ (param_ids ps').Nodup) →
      Lowers (S.at Θ) (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b'
        (propK b) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ r, A env ps b = some r →
          asmC G O P env' ps' (quantBody (Inox.FMono.propForm b) (guardsE (param_ids ps') gs) b') = some r)
    (hAs : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' : Expr},
      Lowers (S.at Θ) Γ p p' (propK p) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ r, A.as env p = some r →
          (asmC G O P).as env' p' = some r) :
    ∀ (n : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      (∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value),
          fevalA A Gs O Ps fuel env e = .Ok v →
          Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.cmap C k v v' CT ∧
            ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
              ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v') ∧
      (Inox.FMono.propForm e = true → ∀ (B : Int) (env env' : Env),
        EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool),
          ftruthA A Gs O Ps fuel env e = .Ok r →
            ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
              ∀ fuel' : Int, max fuel B' ≤ fuel' → ftruth G O P fuel' env' e' = .Ok r)  :=
  fun n => lowers_bothN (N := n) hO hF hC hG hSrc
    (fun _ _ _ g ks k hg w hcd j B hc hb vs vs' hHas hvrs fuel _ r hr =>
      hApp g ks k hg w hcd j B hc hb vs vs' hHas hvrs fuel r hr)
    hUn hUnT hGF hLamC hInl hRef hMerge hBase hLv hA hAs n (Nat.le_refl n)

end Evaluation

end Inox.Lowered
