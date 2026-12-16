/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Eval
import Inox.Lowered.MapEq
import Inox.Lowered.EqKinds
import Inox.Lowered.FpRange
import Inox.Lowered.FpToInt
import Inox.Lowered.FpCanon
import Inox.FLocal
import Inox.Lowered.CheckSound

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

section Evaluation
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}

theorem has_prop_any {T : Id → Option (Id × List Ty × List LK)} {k : LK} {p : Expr} {env : Env}
    (h : Has T Cd k (.PropV p env)) : k = .any ∨ (∃ g, k = .code g) ∨ ∃ g n, k = .fn g n := by
  cases h with
  | any _ => exact .inl rfl
  | prim h => simp [IsPrim] at h
  | code _ => exact .inr (.inl ⟨_, rfl⟩)
  | fn _ => exact .inr (.inr ⟨_, _, rfl⟩)

theorem vk_prop_vr {T : Id → Option (Id × List Ty × List LK)} {K : Id → Option Id} {k : LK}
    {p : Expr} {env : Env} {v' : Value} (h : Has T Cd k (.PropV p env))
    (hR : VK K C k (.PropV p env) v' CT) :
    VR K C (.PropV p env) v' ∨ ∃ g ps j, v' = mkClo g ps j := by
  rcases has_prop_any h with rfl | ⟨g, rfl⟩ | ⟨g, n, rfl⟩
  · exact .inl hR
  · exact .inl (vk_code.mp hR).1
  · obtain ⟨j, ps, -, rfl, -⟩ := hR
    exact .inr ⟨_, _, _, rfl⟩

theorem ftinstance_one {A : Asm} {Q : Program} {fuel : Int} {tys : List TypeBinding}
    {vars : List Binding} {x : Id} {T : Ty} {w : Value} {b : Expr} :
    ftinstanceA A G O Q fuel (.Env tys vars) [.Param x T] [w] b =
      ftruthA A G O Q fuel (.Env tys (.Binding x w :: vars)) b := by
  simp [ftinstanceA, param_ids, bind_all, append_env]

/-- The typing of the values of the parameter of a quantifier over the integers or the Booleans
has an answer. -/
theorem pht_one_wf (hO : O.Sound) {Q : Program} {env : Env} {x : Id} {T : Ty} {k : LK}
    (hT : (T = .IntegerType ∧ k = .int) ∨ (T = .BooleanType ∧ k = .prim)) (vs : List Value) :
    O.WF (.params_have_types Q env vs [.Param x T]) := by
  have hw : ∀ w, O.WF (.has_type Q env w T) := by
    intro w; rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> wf_leaf
  match vs with
  | [] => wf_leaf
  | w :: rest => exact wf_params_cons (hO.det_answer (hw w)) fun _ => by cases rest <;> wf_leaf

/-- The truth of an operand of a proposition, which is a proposition or has a primitive value,
from what the lowering keeps of its value and of its truth. -/
theorem operand_truth {A : Asm} {a a' : Expr} {n : Nat} {Bf : Int} {env env' : Env}
    {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)}
    (h1 : ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value), fevalA A noGraph O Ps fuel env a = .Ok v →
      Has T Cd (propK a) v ∧ ∃ v' : Value, VK K C (propK a) v v' CT ∧
        ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) Bf) ∧
          ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' a' = .Ok v')
    (h2 : Inox.FMono.propForm a = true → ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool),
      ftruthA A noGraph O Ps fuel env a = .Ok r →
        ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) Bf) ∧
          ∀ fuel' : Int, max fuel B' ≤ fuel' → ftruth G O P fuel' env' a' = .Ok r) :
    ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool), ftruthA A noGraph O Ps fuel env a = .Ok r →
      ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) Bf) ∧
        ∀ fuel' : Int, max fuel B' ≤ fuel' → ftruth G O P fuel' env' a' = .Ok r := by
  intro fuel hfn r hr
  by_cases hf : Inox.FMono.propForm a = true
  · exact h2 hf fuel hfn r hr
  · have hf' : Inox.FMono.propForm a = false := by simpa using hf
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf'] at hr
    cases hv : fevalA A noGraph O Ps fuel env a with
    | Ok v =>
      obtain ⟨hk, v', hR, B', bd, e⟩ := h1 fuel hfn v hv
      rw [hv] at hr
      simp only [propK, hf', Bool.false_eq_true, ite_false] at hk hR
      cases hk with
      | prim hp =>
      rw [vr_prim hR hp] at e
      cases v <;> simp [Inox.FMono.leafT, IsPrim] at hr hp
      subst hr
      exact ⟨B', bd, fun f hf => Inox.FMono.ftruth_of_bool (e f hf)⟩
    | Stuck => rw [hv] at hr; cases hr
    | OutOfFuel => rw [hv] at hr; cases hr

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

theorem bv_has {T : Id → Option (Id × List Ty × List LK)} {sg : Bool} {w : Int} {v : Value}
    (h : Has T Cd (.bv sg w) v) : ∃ x, v = .BVV sg w x ∧ 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat := by
  cases h; exact ⟨_, rfl, ‹_›⟩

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

/-- The real numbers that the semantics makes are reduced fractions of positive denominators. -/
theorem real_rat {T : Id → Option (Id × List Ty × List LK)} {n d : Int} {v : Value}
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
theorem fevalA_ratBin {T : Id → Option (Id × List Ty × List LK)} {A : Asm} {G : Graph}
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
theorem neg_rat {T : Id → Option (Id × List Ty × List LK)} {va v : Value}
    (hf : arith_neg va = .Ok v) (ha : Has T Cd .real va) : Has T Cd .real v := by
  cases ha with
  | real h =>
    simp only [arith_neg] at hf
    cases hf
    refine .real ⟨h.1, ?_⟩
    rw [sem_abs_nat, show ((0 : Int) - _) = -_ from Int.zero_sub _, Int.natAbs_neg,
      ← sem_abs_nat]
    exact h.2

theorem fpToReal_rat {T : Id → Option (Id × List Ty × List LK)} {e s x : Int} {v : Value}
    (h : fpToReal e s x = .Ok v) : Has T Cd .real v := by
  unfold fpToReal at h
  split at h
  · cases h
  · split at h
    exact real_rat h

theorem fp_has {T : Id → Option (Id × List Ty × List LK)} {e s x : Int}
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

/-- A call without type arguments doesn't read the types of its environment. -/
theorem fcall_nil_tenv {G : Graph} {O : Oracle} {P : Program} {n : Int} (f : Id)
    (tenv : List TypeBinding) (vs : List Value) :
    fcall G O P n f [] tenv vs = fcall G O P n f [] [] vs := by
  rw [fcallA, fcallA]
  have : ∀ ids : List Id, bind_types ids [] tenv = bind_types ids [] [] := fun ids => by
    cases ids <;> rfl
  simp only [this]

theorem tyL_types {S : LSig} {O : Oracle} {Θ : List (Id × Ty)} {env env' : Env}
    (h : TyOk O Θ env ∧ LamTy S env) (he : env_types env' = env_types env) :
    TyOk O Θ env' ∧ LamTy S env' := ⟨tyOk_types h.1 he, lamTy_types h.2 he⟩

/-- Where the signature lowers lambdas, the functions have no type parameters. -/
def NoTP (S : LSig) (Ps : Program) : Prop :=
  (∀ c, S.lams c = none ∧ S.lamsC c = none) ∨ ∀ f tparams ps b, FunIn f tparams ps b Ps → tparams = []

theorem lamTy_bind {S : LSig} {Ps : Program} (hNT : NoTP S Ps) {f : Id} {tparams ps : List Id}
    {b : Expr} (hf : FunIn f tparams ps b Ps) (tps : List Ty) (tys : List TypeBinding)
    (bs : List Binding) : LamTy S (.Env (bind_types tparams tps tys) bs) := by
  rcases hNT with h | h
  · exact .inr h
  · rw [h f tparams ps b hf]; exact .inl (by simp [env_types, bind_types])

/-- The environment of the body of a function that is inlined: its parameters are bound to the
values of its arguments, which the variables or integer literals among them have in the query. -/
theorem envOk_inline {A : Asm} {C : Codes} {Cd : Id → Value → Prop} {Bf : Int}
    {Γ : Id → Option (Expr × LK)} {ps : List Id} {es : List Expr} {env env' : Env} {fuel : Int}
    {vs : List Value} {bs : List Binding} {tys : List TypeBinding}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd Bf Γ env env' CT)
    (hvs : feval_listA A noGraph O Ps fuel env es = .Ok vs) (hbs : bind_all ps vs = .Ok bs) :
    EnvOk G O P S.ctors C S.kinds Cd Bf (inlineCtx Γ ps es) (Env.Env tys bs) env' CT := by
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
    exact ⟨_, by simpa [env_vars] using hw1, .int i, _, .prim rfl,
      fun _ _ => by simp only [fevalA]⟩
  · cases hp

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

/-- A set that is built of elements (`flat`) of a kind of `EK` has the stored type of the finite
set it starts from, and its elements are distinct where they are primitive. -/
theorem flat_eval_ok {Am : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {Q : Program}
    {fuel : Int} {env : Env} {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {e : EK} :
    ∀ (t : Expr) {es : List Expr} {B : Ty} {vs : List Value} {v : Value},
      flat t = some es → flatTy t = some B → fevalA Am G O Q fuel env t = .Ok v →
      feval_listA Am G O Q fuel env es = .Ok vs → (∀ x ∈ vs, Has T Cd e.lk x) →
      ∃ A xs, v = .SetV A xs ∧ A = O.resolve (env_types env) B ∧ e.Distinct xs
  | .FiniteSet es0 B0, es, B, vs, v, hf, hB, hv, hl, hh => by
    simp only [flat, Option.some.injEq] at hf
    simp only [flatTy, Option.some.injEq] at hB
    subst hf hB
    simp only [fevalA] at hv
    split at hv
    · next vs' hvs =>
      rw [hvs] at hl
      cases hl
      split at hv
      · next xs hxs =>
        cases hv
        exact ⟨_, xs, rfl, rfl, distinct_set_insert_all hO hh (by simp) (EK.distinct_nil e) hxs⟩
      all_goals cases hv
    all_goals cases hv
  | .SetAdd t a, es0, B, vs, v, hf, hB, hv, hl, hh => by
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
              obtain ⟨vs1, A1, xs1, hl1, hw1, hm⟩ := flat_eval hO t hes hw
              cases hw1
              rw [feval_listA] at hl
              simp only [ha, hl1, Result.Ok.injEq] at hl
              subst hl
              obtain ⟨A2, xs2, h2, hA, hn⟩ :=
                flat_eval_ok hO t hes hB hw hl1 (fun x hx => hh x (.tail _ hx))
              cases h2
              simp only [set_elems] at hys
              exact ⟨_, ys, rfl, hA, distinct_set_insert hO (fun x hx => hh x (.tail _ (hm.1 x hx)))
                hn (hh va (.head _)) hys⟩
            · cases hsv
          all_goals cases hsv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

set_option maxHeartbeats 1600000 in
/-- Where an expression of the input evaluates to a value with some fuel, the expression that it
is lowered to evaluates to a value that relates to it with that fuel or more, when the variables
have their values with the fuel `B` or more, and the value is of the kind of the relation. A
lowered proposition holds where the proposition does, and fails where it does. The quantifiers
of the input are read with any assignment `A` below their truth that says no more of them than
the truth of quantifiers says of the lowered ones (`hA`). -/
theorem lowers_both {A : Asm} (hO : O.Sound) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
    (hAle : A.Le (asmC noGraph O Ps))
    (hA : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {ps ps' : List Param}
      {ks : List LK} {b b' : Expr}, PrimPs Θ ps ps' ks →
      S.urefs = [] → Lowers (S.at Θ) (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b'
        (propK b) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env ∧ LamTy S env → ∀ r, A env ps b = some r →
          asmC G O P env' ps' b' = some r)
    (hAs : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' : Expr},
      Lowers (S.at Θ) Γ p p' (propK p) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env ∧ LamTy S env → ∀ r, A.as env p = some r →
          (asmC G O P).as env' p' = some r) :
    ∀ (n : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      (∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env ∧ LamTy S env → ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value),
          fevalA A noGraph O Ps fuel env e = .Ok v →
          Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.ctors C k v v' CT ∧
            ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
              ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v') ∧
      (Inox.FMono.propForm e = true → ∀ (B : Int) (env env' : Env),
        EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env ∧ LamTy S env → ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool),
          ftruthA A noGraph O Ps fuel env e = .Ok r →
            ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
              ∀ fuel' : Int, max fuel B' ≤ fuel' → ftruth G O P fuel' env' e' = .Ok r) := by
  have hQ : ∀ {e : EK}, e.ok S.eqSorts = true → EqOn O Ps P (VH S.kinds Cd S.ctors C e) :=
    fun h => vh_eq hO hC.ctorInj hC.eqKinds hC.eqSrc hC.noEq h
  have hNC : ∀ {e : EK}, e.ok S.eqSorts = true → NoClo (VH S.kinds Cd S.ctors C e) :=
    fun h => vh_no_closure hC.eqKinds h
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro Θ Γ e e' k h
  induction h with
  | var hx =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨w, h1, hk, w', hr, h2⟩ := hΓ _ _ _ hx
    simp only [fevalA, h1] at hv
    cases hv
    exact ⟨hk, w', hr, Bf, fun hu => by omega, fun f hf => h2 f (by omega)⟩
  | letIn _ _ iha ihb =>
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
        (tyL_types hTy (by cases env; rfl))
        fuel hfn v hv
      exact ⟨hk, v', rv, (max Bf (max Ne1 Ne2)),
          fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => e2 f (by omega)⟩
    · cases hv
    · cases hv
  | letDrop _ ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · exact ihb Bf _ env' (envOk_letDrop hΓ) (tyL_types hTy (by cases env; rfl)) fuel hfn v hv
    · cases hv
    · cases hv
  | letLam hs _ ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    rw [Inox.Simplified.subst_evalA (by simp only [fevalA]) _ _ _ hs] at hv
    exact ihb Bf env env' hΓ hTy fuel hfn v hv
  | int n =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.int n, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | bool b =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.bool b, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | frac n d =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    exact ⟨real_rat hv, v, .prim (real_prim hv),
      Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]; exact hv⟩
  | error e' k =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
  | bvLit s w x =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.prim rfl, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | bvSignedLit w x =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.prim rfl, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | toUnsigned _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨w, x, rfl, ha⟩ := toUnsigned_inv hv
    obtain ⟨_, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    rw [vr_prim r1 rfl] at e1
    exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
      unsigned_of (fun f hf => e1 f (by omega))⟩
  | toSigned _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨w, x, rfl, ha⟩ := toSigned_inv hv
    obtain ⟨_, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    rw [vr_prim r1 rfl] at e1
    exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
        by simp only [fevalA, e1 f (by omega)]⟩
  | sbvOf _ iha =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      rcases has_prop_any hk with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | bv hb =>
      rw [vr_prim r1 rfl] at e1
      exact ⟨.sbv hb, _, ⟨_, rfl, rfl⟩, Ne1, Ue1, unsigned_of e1⟩
  | ofSbv _ iha =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      rcases has_prop_any hk with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | sbv hb =>
      obtain ⟨x', h1, rfl⟩ := r1
      cases h1
      exact ⟨.bv hb, _, .prim rfl, Ne1, Ue1, fun f hf => toSigned_ok (e1 f hf)⟩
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
        rw [vr_prim ra hpa] at e1; rw [vr_prim rb hpb] at e2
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
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
    rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
    refine ⟨.prim pv, v, .prim pv, (max Bf (max Ne1 Ne2)),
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
    rw [vr_prim ra hpa] at e1; rw [vr_prim rb hpb] at e2
    obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
    obtain ⟨wb, xb, rfl, _⟩ := toSigned_inv (e2 _ (Int.le_refl _))
    have ea := unsigned_of e1
    have eb := unsigned_of e2
    obtain ⟨r, rfl, hr⟩ := bin_signed hv
    refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
      rw [vr_prim ra pa] at e1
      refine ⟨.prim pv, v, .prim pv, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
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
      rw [vr_prim ra hpa] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      have ea := unsigned_of e1
      obtain ⟨r, rfl, hr⟩ := un_signed ho hv
      refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => toSigned_ok ?_⟩
      rw [feval_un, ea f (by omega)]
      exact hr
    · cases hv
    · cases hv
  | @narrowSigned _ a a' u w0 _ hw hvu iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [show Expr.BVNarrowingCast a w0 = (BvUn.narrow w0).e a from rfl, feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | prim hpa =>
      rw [vr_prim ra hpa] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      have ea := unsigned_of e1
      have hwu := widthE_val hw (ea _ (Int.le_refl _))
      subst hwu
      simp only [BvUn.f, bv_cast, bv, bv_int, dite_true] at hv
      cases hv
      refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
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
    exact ⟨.char hc, _, ⟨_, rfl, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | unitLit =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.unit, _, ⟨rfl, rfl⟩, Bf, fun hu => by omega,
      fun _ _ => by simp only [fevalA, feval_listA]⟩
  | eqConv hk _ _ iha ihb =>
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
          have hr' : O.value_eq P fuel va' vb' = .Ok r := by
            rw [← hr]
            rcases hk with rfl | rfl
            · obtain ⟨x, rfl, rfl⟩ := ra
              obtain ⟨y, rfl, rfl⟩ := rb
              rw [hO.value_eq, hO.value_eq (P := Ps)]
              simp
            · obtain ⟨rfl, rfl⟩ := ra
              obtain ⟨rfl, rfl⟩ := rb
              rw [hO.value_eq, hO.value_eq (P := Ps)]
              simp only [decide_true]
              rw [hO.values_eq]
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hr', Inox.Bridge.value_eq_fuel hO hC.noEq f fuel]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | bvLitW hb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.bv hb, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | bvSignedLitW hb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.bv hb, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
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
    rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
    obtain ⟨r, rfl, hr⟩ := bin_bits hxa hxb.2 hv
    refine ⟨.bv hr, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
    rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
    have ea := unsigned_of e1
    have eb := unsigned_of e2
    obtain ⟨r, rfl, hr⟩ := bin_signed hv
    obtain ⟨r', hre, hr'⟩ := bin_bits hxa hxb.2 hr
    cases hre
    refine ⟨.bv hr', _, .prim rfl, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => toSigned_ok ?_⟩
    rw [feval_bin, ea f (by omega), eb f (by omega)]
    exact hr
  | neutral o hn _ ih =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      rcases has_prop_any hk with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | bv hx =>
    rw [vr_prim r1 rfl] at e1
    refine ⟨.bv hx, _, .prim rfl, Ne1, Ue1, fun f hf => ?_⟩
    rw [feval_bin, e1 f hf]
    simp only [fevalA]
    exact unit_bits hn hx
  | neutralSigned o hn _ ih =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      rcases has_prop_any hk with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | bv hx =>
    rw [vr_prim r1 rfl] at e1
    have ea := unsigned_of e1
    refine ⟨.bv hx, _, .prim rfl, Ne1, Ue1, fun f hf => toSigned_ok ?_⟩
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
      rw [vr_prim ra rfl] at e1
      obtain ⟨r, rfl, hr⟩ := un_bits hw hxa hv
      refine ⟨.bv hr, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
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
      rw [vr_prim ra rfl] at e1
      have ea := unsigned_of e1
      obtain ⟨r, rfl, hr⟩ := un_signed ho hv
      obtain ⟨r', hre, hr'⟩ := un_bits (BvUn.width_flips ho _) hxa hr
      cases hre
      refine ⟨.bv hr', _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => toSigned_ok ?_⟩
      rw [feval_un, ea f (by omega)]
      exact hr
    · cases hv
    · cases hv
  | @narrowSignedW _ a a' u w0 _ hv0 hvu iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [show Expr.BVNarrowingCast a w0 = (BvUn.narrow w0).e a from rfl, feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | bv hxa =>
      rw [vr_prim ra rfl] at e1
      have ea := unsigned_of e1
      simp only [BvUn.f, bv_cast, bv, bv_int, dite_true] at hv
      cases hv
      refine ⟨.bv ⟨hv0, bits_emod hv0 _⟩, _, .prim rfl, (max Bf Ne1),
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
      rcases vk_prop_vr hk hR with hR | ⟨g, ps, j, rfl⟩
      · cases hR with
        | prim _ => cases h
        | prop _ _ _ _ => cases h
      · simp [mkClo] at h
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    exact ⟨hk, v', r1, Ne1, Ue1, fun f hf => ite_signed (e1 f hf)⟩
  | resign _ hs iha =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      rcases has_prop_any hk with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | prim hp =>
    rw [vr_prim r1 hp] at e1
    obtain ⟨w, x, rfl⟩ := signedOut_val hs (e1 _ (Int.le_refl _))
    exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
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
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_plus] at hv; cases hv
        refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_plus] at hv
        refine ⟨real_rat hv, _, .prim (real_prim hv), (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_plus] at hv; cases hv
        refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
      rw [vr_prim ra rfl] at e1
      refine ⟨.int _, _, .prim rfl, max Bf Ne1, fun hu => by have := Ue1 hu; omega,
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
        rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
        refine ⟨.prim (plus_prim hv), v, .prim (plus_prim hv), (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_minus] at hv; cases hv
        refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
        refine ⟨.prim (minus_prim hv), v, .prim (minus_prim hv), (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_times] at hv; cases hv
        refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
        refine ⟨.prim (times_prim hv), v, .prim (times_prim hv), (max Bf (max Ne1 Ne2)),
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
      rw [vr_prim ra rfl] at e1
      simp only [arith_neg] at hv; cases hv
      exact ⟨.int _, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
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
      rw [vr_prim ra rfl] at e1
      simp only [arith_minus] at hv; cases hv
      exact ⟨.int _, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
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
      · rw [vr_prim ra rfl] at e1
        cases hv
        exact ⟨.int _, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
          fun f hf => by simp only [fevalA, e1 f (by omega)]⟩
      · cases hv
    · cases hv
    · cases hv
  | @int2bv _ a _ w s _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next i hi =>
      have ha : fevalA A noGraph O Ps fuel env a = .Ok (.IntV i) := by
        rw [feval_intA] at hi
        split at hi
        · next va hva =>
          split at hi
          · cases hi; exact hva
          · cases hi
        · cases hi
        · cases hi
      obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
      rw [vr_prim ra rfl] at e1
      cases hv
      exact ⟨.prim (by simp [bv, IsPrim]), _, .prim (by simp [bv, IsPrim]), (max Bf Ne1),
        fun hu => by have := Ue1 hu; omega,
        fun f hf => by simp only [fevalA, feval_intA, e1 f (by omega)]⟩
    · cases hv
    · cases hv
  | strLit cs =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨.prim rfl, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | @strConcat _ a _ b _ _ _ iha ihb =>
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
        rw [vr_prim ra rfl] at e1
        rw [vr_prim rb rfl] at e2
        cases hv
        exact ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
          fun hu => by have := Ue1 hu; have := Ue2 hu; omega,
          fun f hf => by simp only [fevalA, feval_stringA, e1 f (by omega), e2 f (by omega)]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @concatNil _ a _ b _ _ _ iha ihb =>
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
        rw [vr_prim ra rfl] at e1
        rw [vr_prim rb rfl] at e2
        cases hv
        exact ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
          fun hu => by have := Ue1 hu; have := Ue2 hu; omega,
          fun f hf => by
            simp only [fevalA, feval_stringA, e1 f (by omega), e2 f (by omega), append_nil]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @strLen _ a _ _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next x hx =>
      obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (fstr_of hx)
      rw [vr_prim ra rfl] at e1
      cases hv
      exact ⟨.int _, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => by simp only [fevalA, feval_stringA, e1 f (by omega)]⟩
    · cases hv
    · cases hv
  | @substr _ a _ b _ c _ _ _ _ iha ihb ihc =>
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
          rw [vr_prim ra rfl] at e1
          rw [vr_prim rb rfl] at e2
          rw [vr_prim rc rfl] at e3
          have hp : IsPrim v = true := by split at hv <;> (cases hv; rfl)
          exact ⟨.prim hp, _, .prim hp, (max Bf (max Ne1 (max Ne2 Ne3))),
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
  | @int2bvSigned _ a _ w _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next i hi =>
      have ha : fevalA A noGraph O Ps fuel env a = .Ok (.IntV i) := by
        rw [feval_intA] at hi
        split at hi
        · next va hva =>
          split at hi
          · cases hi; exact hva
          · cases hi
        · cases hi
        · cases hi
      obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
      rw [vr_prim ra rfl] at e1
      cases hv
      exact ⟨.prim (by simp [bv, IsPrim]), _, .prim (by simp [bv, IsPrim]), (max Bf Ne1),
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
      rw [vr_prim ra (neg_args hv)] at e1
      exact ⟨.prim (neg_prim hv), v, .prim (neg_prim hv),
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
      rw [vr_prim ra (neg_args hv)] at e1
      exact ⟨neg_rat hv hka, v, .prim (neg_prim hv),
        (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => by simp only [fevalA, e1 f (by omega)]; exact hv⟩
    · cases hv
    · cases hv
  | ratBin _ ho _ _ ih iha ihb =>
    refine ⟨?_, fun hp => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      obtain ⟨-, v', rv, rest⟩ := ih.1 Bf env env' hΓ hTy fuel hfn v hv
      obtain ⟨va, vb, ha, hb, hr⟩ := fevalA_ratBin (T := (S.at Θ).kinds) (Cd := Cd) ho hv
      exact ⟨hr (iha.1 Bf env env' hΓ hTy fuel hfn va ha).1
        (ihb.1 Bf env env' hΓ hTy fuel hfn vb hb).1, v', rv, rest⟩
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
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_times] at hv
        refine ⟨real_rat hv, _, .prim (real_prim hv), (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_times] at hv; cases hv
        refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_div] at hv
        split at hv
        · cases hv
        · cases hv
          refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_mod] at hv
        split at hv
        · cases hv
        · cases hv
          refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_rem] at hv
        split at hv
        · cases hv
        · cases hv
          refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
        refine ⟨.prim (div_prim hv), v, .prim (div_prim hv), (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
        refine ⟨.prim (rem_prim hv), v, .prim (rem_prim hv), (max Bf (max Ne1 Ne2)),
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
        rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
        refine ⟨.prim (mod_prim hv), v, .prim (mod_prim hv), (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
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
             
             
             
          rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
          rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
          rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
          rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hr]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | eq _ _ iha ihb =>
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
          rw [vr_has ra hka (by simp)] at e1; rw [vr_has rb hkb (by simp)] at e2
          have hr' : O.value_eq P fuel va vb = .Ok r := by
            rw [← hr, hO.value_eq, hO.value_eq (P := Ps)]
            cases hka with
            | prim hp => clear hMerge; cases va <;> simp_all [IsPrim]
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hr', Inox.Bridge.value_eq_fuel hO hC.noEq f fuel]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @setAdd _ t t' a a' e hok _ _ iht iha =>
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
              simp only [set_elems] at hys
              obtain ⟨ys', hys', hy⟩ :=
                set_insert_pw (Ps := Ps) (P := P) hO (hQ hok) (hNC hok) (lk_vh hka ra)
                  (set_vh hsw rs) hys
              simp only [set_with]
              obtain ⟨hxs, hA, hn⟩ := has_set_inv hsw
              refine ⟨.set (vh_has hy) hA (distinct_set_insert hO hxs hn hka hys), .SetV A' ys',
                by simp only [VK]; exact vh_ves hy,
                (max Bf (max Ne1 Ne2)),
                fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hys',
                set_with, Inox.Bridge.set_insert_fuel hO hC.noEq f fuel]
            · cases hsv
          all_goals cases hsv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @setUnion _ a a' b b' e hok _ _ iha ihb =>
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
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    set_insert_all_pw (Ps := Ps) (P := P) hO (hQ hok) (hNC hok) (set_vh hsb' rb)
                      (set_vh hsa' ra) hzs
                  simp only [set_with]
                  obtain ⟨hxa, hA, hn⟩ := has_set_inv hsa'
                  refine ⟨.set (vh_has hz) hA
                      (distinct_set_insert_all hO (has_set_inv hsb').1 hxa hn hzs), .SetV A' zs',
                    by simp only [VK]; exact vh_ves hz,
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
  | @setInter _ a a' b b' e hok _ _ iha ihb =>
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
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    set_filter_pw (Ps := Ps) (P := P) hO (hQ hok) (set_vh hsa' ra)
                      (set_vh hsb' rb) hzs
                  simp only [set_with]
                  obtain ⟨-, hA, hn⟩ := has_set_inv hsa'
                  refine ⟨.set (vh_has hz) hA (distinct_set_filter hn hzs), .SetV A' zs',
                    by simp only [VK]; exact vh_ves hz,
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
  | @setDiff _ a a' b b' e hok _ _ iha ihb =>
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
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    set_filter_pw (Ps := Ps) (P := P) hO (hQ hok) (set_vh hsa' ra)
                      (set_vh hsb' rb) hzs
                  simp only [set_with]
                  obtain ⟨-, hA, hn⟩ := has_set_inv hsa'
                  refine ⟨.set (vh_has hz) hA (distinct_set_filter hn hzs), .SetV A' zs',
                    by simp only [VK]; exact vh_ves hz,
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
  | @finiteSet _ es es' T T' e hok hT _ ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      split at hv
      · next xs hxs =>
        cases hv
        obtain ⟨hks, t', rt, Ne1, Ue1, e1⟩ :=
          ih Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
        obtain ⟨xs', hxs', hx⟩ := set_insert_all_pw (Ps := Ps) (P := P) (xs := []) (xs' := [])
          hO (hQ hok) (hNC hok) (ves_of_vks hks hvks) trivial hxs
        refine ⟨.set (vh_has hx) (storedOk_resolve hO hT)
            (distinct_set_insert_all hO (vh_has (ves_of_vks hks hvks)) (by simp) (EK.distinct_nil e) hxs),
          .SetV (O.resolve (env_types env') T') xs',
          by simp only [VK]; exact vh_ves hx, Ne1, Ue1,
          fun f hf => ?_⟩
        simp only [fevalA, eval_tuple_inv (e1 f hf), hxs', Inox.Bridge.set_insert_all_fuel hO hC.noEq f fuel]
      all_goals cases hv
    all_goals cases hv
  | @member _ a a' t t' e hok _ _ iha iht =>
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
              have hc := set_contains_pw (fuel := fuel) (Ps := Ps) hO (hQ hok) (lk_vh hka ra) (set_vh hsw rs)
              simp only [set_elems] at hr
              refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
                  fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, ← hc, hr, Inox.Bridge.set_contains_fuel hO hC.noEq f fuel]
            · cases hsv
          · cases hsv
          · cases hsv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @memberM _ a a' t t' e hok _ _ iha iht =>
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
              cases hsw with
              | mset hxs hA hn =>
              have hc := set_contains_pm (fuel := fuel) (Ps := Ps) hO (hQ hok) (lk_vh hka ra) (pm_vh hxs rs)
              simp only [set_elems] at hr
              refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
                  fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, ← hc, hr, Inox.Bridge.set_contains_fuel hO hC.noEq f fuel]
            · cases hsv
          · cases hsv
          · cases hsv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @subsetM _ a a' b b' e hok _ _ iha ihb =>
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
                  cases hsa' with
                  | mset hxa hA hna =>
                  cases hsb' with
                  | mset hxb hB hnb =>
                  simp only [set_elems] at hr
                  rw [subset_pm hO (hQ hok) (pm_vh hxa ra) (pm_vh hxb rb)] at hr
                  refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
                    fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
                  simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hr, Inox.Bridge.subset_fuel hO hC.noEq f fuel]
                · cases hsb
              all_goals cases hsb
            · cases hsa
          all_goals cases hsa
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @eqSetM _ a a' b b' e hok _ _ iha ihb =>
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
        | mset hxa hA hna =>
        cases hkb with
        | mset hxb hB hnb =>
        cases va' <;> simp only [VK] at ra
        next A' xs' =>
        cases vb' <;> simp only [VK] at rb
        next B' ys' =>
        rw [seteq_pm hO (hQ hok) (A' := A') (B' := B') (pm_vh hxa ra) (pm_vh hxb rb)] at hv
        split at hv
        · next r hr =>
          cases hv
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hr,
            Inox.Bridge.value_eq_fuel hO hC.noEq f fuel]
        all_goals cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @eqMapM _ a a' b b' kk w hok hokw _ _ iha ihb =>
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
        | mmap hxk hxw hxd =>
        cases hkb with
        | mmap hyk hyw hyd =>
        cases va' <;> try (simp only [VK] at ra; done)
        next A' B' xs' d' =>
        cases vb' <;> try (simp only [VK] at rb; done)
        next A2' B2' ys' e' =>
        simp only [VK] at ra rb
        obtain ⟨rd, zs, hzs, hzst, rz, -⟩ := ra
        obtain ⟨re, ws, hws, hwst, rw', -⟩ := rb
        obtain ⟨q, q1, q2⟩ := mapeq_mmap hO (P := P) (fuel := fuel) hC.eqKinds hC.eqSrc hok hokw
          (hQ hok) (hQ hokw) (A' := A') (B' := B') (A2' := A2') (B2' := B2')
          (fun a b hm => ⟨hxk a b hm, hxw a b hm⟩) (fun a b hm => ⟨hyk a b hm, hyw a b hm⟩)
          hxd hyd hzs hzst hws hwst rz rw' rd re
        rw [q1] at hv
        cases hv
        refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega), q2,
          Inox.Bridge.value_eq_fuel hO hC.noEq f fuel]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @eqKept _ a a' b b' k hk _ _ iha ihb =>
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
          have hr' := eqK_of hO hC.eqKinds hC.eqSrc (fun h => hQ h) k hk hka hkb ra rb hr
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hr',
            Inox.Bridge.value_eq_fuel hO hC.noEq f fuel]
        all_goals cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @foldSet _ t t' es es1' es' e B hok hf hB hBo _ hf' h1 h2 ih =>
    refine (fun h1 => ⟨h1, fun hp B env env' hΓ hTy fuel hfn r _ => ?_⟩) ?_
    rotate_left
    · obtain ⟨hk, v', hR, B', _, e⟩ :=
        h1 B env env' hΓ hTy fuel hfn _ (Inox.FMono.feval_propForm hp)
      rcases has_prop_any hk with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨vs, A, xs, hl, rfl, hxs⟩ := flat_eval hO t hf hv
    obtain ⟨hks, tv', rt, Ne1, Ue1, e1⟩ :=
      ih Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hl])
    obtain ⟨vs1', rfl, hvks⟩ := vk_tuple_inv rt
    have pv := ves_of_vks hks hvks
    have hvs := vh_has pv
    have hpm := pw_pm pv
    have h0 := eval_tuple_inv (e1 (max fuel Ne1) (Int.le_refl _))
    obtain ⟨ws, hw1, hw2, hw3⟩ := list_sub h0 es' h1
    have hpw : Pm (VH S.kinds Cd S.ctors C e) vs ws := by
      refine ⟨fun x hx => ?_, fun w hw => hpm.2 w (hw1 w hw)⟩
      obtain ⟨w', hw', r⟩ := hpm.1 x hx
      obtain ⟨y, hy, hye⟩ := list_unpick h0 w' hw'
      obtain ⟨w, hw, hwe⟩ := hw3 y (h2 y hy)
      rw [hye] at hwe
      cases hwe
      exact ⟨w', hw, r⟩
    obtain ⟨A', zs, hzs, hev⟩ := flat_low hO hC.noEq (G := G) (env := env') t' hf'
      (eq_of_pm (hQ hok) hpw.2)
    have hr := pm_setOf (hQ hok) (fun hx he hy => vh_close (fuel := fuel) hO hC.eqKinds hC.eqSrc hok hx he hy)
      hvs hpw hxs hzs
    obtain ⟨A2, xs2, h2, hA2, hn2⟩ := flat_eval_ok hO t hf hB hv hl hvs
    cases h2
    refine ⟨.mset (fun x hx => hvs x (hxs.1 x hx)) (hA2 ▸ storedOk_resolve hO hBo) hn2,
      .SetV A' zs, ?_, Ne1, Ue1,
      fun f hf => hev f (hw2 f (eval_tuple_inv (e1 f hf)))⟩
    simp only [VK, MS]
    exact pm_mono (fun _ _ h => h.2) hr
  | @setAddM _ t t' a a' e hok _ _ iht iha =>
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
              cases hsw with
              | mset hxs hA hn =>
              simp only [set_elems] at hys
              obtain ⟨ys', hys', hy⟩ :=
                set_insert_pm (Ps := Ps) (P := P) hO (hQ hok) (hNC hok) (lk_vh hka ra)
                  (pm_vh hxs rs) hys
              simp only [set_with]
              refine ⟨.mset (pm_has hy) hA (distinct_set_insert hO hxs hn hka hys), .SetV A' ys', by
                  simp only [VK, MS]; exact pm_mono (fun _ _ h => h.2) hy,
                (max Bf (max Ne1 Ne2)),
                fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hys',
                set_with, Inox.Bridge.set_insert_fuel hO hC.noEq f fuel]
            · cases hsv
          all_goals cases hsv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @setUnionM _ a a' b b' e hok _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hcl := fun {x y y' : Value} (hx : Has S.kinds Cd e.lk x) he
      (hy : VH S.kinds Cd S.ctors C e y y') => vh_close (fuel := fuel) hO hC.eqKinds hC.eqSrc hok hx he hy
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
                  cases hsa' with
                  | mset hxa hA hna =>
                  cases hsb' with
                  | mset hxb hB hnb =>
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    set_insert_all_pm (Ps := Ps) (P := P) hO (hQ hok) hcl
                      (fun x hx => (List.mem_append.mp hx).elim (hxa x) (hxb x)) (pm_vh hxa ra)
                      (pm_vh hxb rb) hzs
                  simp only [set_with]
                  refine ⟨.mset (pm_has hz) hA (distinct_set_insert_all hO hxb hxa hna hzs), .SetV A' zs', by
                      simp only [VK, MS]; exact pm_mono (fun _ _ h => h.2) hz,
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
  | @setInterM _ a a' b b' e hok _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hcl := fun {x y y' : Value} (hx : Has S.kinds Cd e.lk x) he
      (hy : VH S.kinds Cd S.ctors C e y y') => vh_close (fuel := fuel) hO hC.eqKinds hC.eqSrc hok hx he hy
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
                  cases hsa' with
                  | mset hxa hA hna =>
                  cases hsb' with
                  | mset hxb hB hnb =>
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    set_filter_pm (Ps := Ps) (P := P) hO (hQ hok) (pm_vh hxa ra) (pm_vh hxb rb) hzs
                  simp only [set_with]
                  refine ⟨.mset (pm_has hz) hA (distinct_set_filter hna hzs), .SetV A' zs', by
                      simp only [VK, MS]; exact pm_mono (fun _ _ h => h.2) hz,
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
  | @setDiffM _ a a' b b' e hok _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hcl := fun {x y y' : Value} (hx : Has S.kinds Cd e.lk x) he
      (hy : VH S.kinds Cd S.ctors C e y y') => vh_close (fuel := fuel) hO hC.eqKinds hC.eqSrc hok hx he hy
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
                  cases hsa' with
                  | mset hxa hA hna =>
                  cases hsb' with
                  | mset hxb hB hnb =>
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    set_filter_pm (Ps := Ps) (P := P) hO (hQ hok) (pm_vh hxa ra) (pm_vh hxb rb) hzs
                  simp only [set_with]
                  refine ⟨.mset (pm_has hz) hA (distinct_set_filter hna hzs), .SetV A' zs', by
                      simp only [VK, MS]; exact pm_mono (fun _ _ h => h.2) hz,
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
  | @addEmpty _ a a' T T' e hok hT _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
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
          simp only [feval_setA, fevalA, feval_listA, set_insert_all] at hsv
          cases hsv
          simp only [set_elems] at hys
          obtain ⟨ys', hys', hy⟩ :=
            set_insert_pw (Ps := Ps) (P := P) (xs := []) (xs' := []) hO (hQ hok) (hNC hok)
              (lk_vh hka ra)
              trivial hys
          simp only [set_with]
          refine ⟨.set (vh_has hy) (storedOk_resolve hO hT)
              (distinct_set_insert hO (by simp) (EK.distinct_nil e) hka hys),
            .SetV (O.resolve (env_types env') T') ys',
            by simp only [VK]; exact vh_ves hy, Ne1, Ue1, fun f hf => ?_⟩
          simp only [fevalA, feval_listA, e1 f hf, set_insert_all, hys', Inox.Bridge.set_insert_fuel hO hC.noEq f fuel]
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @mapApply _ m m' x x' kk w hok _ _ ihm ihx =>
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
          obtain ⟨⟨rm1, rm2⟩, rmd⟩ := vk_map_iff.mp rm
          cases hkm with
          | map hmk hmw hmd =>
          obtain ⟨r', hg, hr⟩ := map_get_pw hO (hQ hok) (lk_vh hkx rx)
            (Rw := fun a b => VH S.kinds Cd S.ctors C w a b ∧ (CT.plain = true ∨ DF CT w.lk a b))
            ⟨⟨hmd, rm2⟩, rmd.elim .inl fun h => .inr h.2⟩
            (pwe_and_or (pwe_vh (fun a b hm => ⟨hmk a b hm, hmw a b hm⟩) rm1)
              (rmd.elim .inl fun h => .inr h.1)) hv
          refine ⟨hr.1.1, r', ve_vk hr.1.2 hr.2, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hg, Inox.Bridge.map_get_fuel hO hC.noEq f fuel]
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @mapUpdated _ m m' x x' y y' kk w hok _ _ _ ihm ihx ihy =>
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
              obtain ⟨⟨rm1, rm2⟩, rmd⟩ := vk_map_iff.mp rm
              cases hkm with
              | map hmk hmw hmd hmA hmB hmn =>
              obtain ⟨ys', hys', hr⟩ := map_put_pw hO (hQ hok) (lk_vh hkx rx)
                (Rw := fun a b => VH S.kinds Cd S.ctors C w a b ∧ (CT.plain = true ∨ DF CT w.lk a b))
                ⟨lk_vh hky ry, df_or_ek ry⟩
                (pwe_and_or (pwe_vh (fun a b hm => ⟨hmk a b hm, hmw a b hm⟩) rm1)
                  (rmd.elim .inl fun h => .inr h.1)) hys
              obtain ⟨hr1, hr2⟩ := pwe_and_or_inv hr
              have hh := vh_hasE hr1
              refine ⟨.map (fun a b h => (hh a b h).1) (fun a b h => (hh a b h).2) hmd hmA hmB
                  (distinct_map_put hO hmk hmn hkx hys),
                .MapV A' B' ys' d',
                vk_map_iff.mpr ⟨⟨vh_ventries hr1, rm2⟩,
                  hr2.elim .inl fun h => rmd.elim .inl fun h' => .inr ⟨h, h'.2⟩⟩,
                (max Bf (max Ne1 (max Ne2 Ne3))),
                fun hu => by have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega,
                fun f hf => ?_⟩
              simp only [fevalA, e1 f (by omega), e2 f (by omega), e3 f (by omega), hys', Inox.Bridge.map_put_fuel hO hC.noEq f fuel]
            all_goals cases hv
          cases hv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @mapApplyM _ m m' x x' kk w hok _ _ ihm ihx =>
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
          simp only [VK] at rm
          obtain ⟨rm2, zs, hsub, hst, rm1, rmd⟩ := rm
          cases hkm with
          | mmap hmk hmw hmd =>
          have hkey : open Classical in ∀ k b, MapEntry.MapEntry k b ∈ xs →
              O.value_eq Ps fuel k xv = .Ok (decide (keyNF k = keyNF xv)) := fun k b hm =>
            ek_veq_keyNF hO hC.eqKinds hC.eqSrc hok (hmk k b hm) hkx
          rw [← map_get_keyStableD hO hsub hst hkey] at hv
          obtain ⟨r', hg, hr⟩ := map_get_pw hO (hQ hok) (lk_vh hkx rx)
            (Rw := fun a b => VH S.kinds Cd S.ctors C w a b ∧ (CT.plain = true ∨ DF CT w.lk a b))
            ⟨⟨hmd, rm2⟩, rmd.elim .inl fun h => .inr h.2⟩
            (pwe_and_or (pwe_vh (fun a b hm =>
                ⟨hmk a b (hsub hm), hmw a b (hsub hm)⟩) rm1)
              (rmd.elim .inl fun h => .inr h.1)) hv
          refine ⟨hr.1.1, r', ve_vk hr.1.2 hr.2, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hg, Inox.Bridge.map_get_fuel hO hC.noEq f fuel]
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @mapUpdatedM _ m m' x x' y y' kk w hok _ _ _ ihm ihx ihy =>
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
              simp only [VK] at rm
              obtain ⟨rm2, zs, hsub, hst, rm1, rmd⟩ := rm
              cases hkm with
              | mmap hmk hmw hmd hmA hmB hmn =>
              have hdist := distinct_map_put hO hmk hmn hkx hys
              have hkey : open Classical in ∀ k b, MapEntry.MapEntry k b ∈ xs →
                  O.value_eq Ps fuel k xv = .Ok (decide (keyNF k = keyNF xv)) := fun k b hm =>
                ek_veq_keyNF hO hC.eqKinds hC.eqSrc hok (hmk k b hm) hkx
              have hput : open Classical in ∀ l : List MapEntry, (∀ k b, MapEntry.MapEntry k b ∈ l →
                  O.value_eq Ps fuel k xv = .Ok (decide (keyNF k = keyNF xv))) →
                  map_put O Ps fuel l xv yv = .Ok (.MapEntry xv yv :: l.eraseP (keyIs xv)) := by
                intro l hl
                simp only [map_put, map_remove_eraseP hl]
              rw [hput xs hkey] at hys
              cases hys
              have hmem : ∀ a b, MapEntry.MapEntry a b ∈ MapEntry.MapEntry xv yv :: xs.eraseP (keyIs xv) →
                  (a = xv ∧ b = yv) ∨ MapEntry.MapEntry a b ∈ xs := by
                intro a b h
                rcases List.mem_cons.mp h with h | h
                · cases h; exact .inl ⟨rfl, rfl⟩
                · exact .inr (List.mem_of_mem_eraseP h)
              obtain ⟨ys', hys', hr⟩ := map_put_pw hO (hQ hok) (lk_vh hkx rx)
                (Rw := fun a b => VH S.kinds Cd S.ctors C w a b ∧ (CT.plain = true ∨ DF CT w.lk a b))
                ⟨lk_vh hky ry, df_or_ek ry⟩
                (pwe_and_or (pwe_vh (fun a b hm =>
                    ⟨hmk a b (hsub hm), hmw a b (hsub hm)⟩) rm1)
                  (rmd.elim .inl fun h => .inr h.1))
                (hput zs fun k b hm => hkey k b (hsub hm))
              obtain ⟨hr1, hr2⟩ := pwe_and_or_inv hr
              refine ⟨.mmap (fun a b h => (hmem a b h).elim (fun h' => h'.1 ▸ hkx) (hmk a b))
                  (fun a b h => (hmem a b h).elim (fun h' => h'.2 ▸ hky) (hmw a b)) hmd hmA hmB
                  hdist,
                .MapV A' B' ys' d', ?_,
                (max Bf (max Ne1 (max Ne2 Ne3))),
                fun hu => by have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega,
                fun f hf => ?_⟩
              · simp only [VK]
                exact ⟨rm2, _, subset_put hsub hst, keyStableD_put rfl hst, vh_ventries hr1,
                  hr2.elim .inl fun h => rmd.elim .inl fun h' => .inr ⟨h, h'.2⟩⟩
              simp only [fevalA, e1 f (by omega), e2 f (by omega), e3 f (by omega), hys', Inox.Bridge.map_put_fuel hO hC.noEq f fuel]
            all_goals cases hv
          cases hv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @mapMergeM _ t t' a a' b b' kk w g tps hg hkk hwk _ _ _ iht iha ihb =>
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
                      simp only [VK] at r1
                      obtain ⟨r12, xr, hsub1, hst1, r11, r1d⟩ := r1
                      cases m2' <;> try (simp only [VK] at r2; done)
                      next kt' vt' ys' d2' =>
                      simp only [VK] at r2
                      obtain ⟨r22, yr, hsub2, hst2, r21, r2d⟩ := r2
                      simp only [set_elems] at hrest hzs
                      cases h10 with
                      | mmap h1k h1w h1d =>
                      cases h20 with
                      | mmap h2k h2w h2d h2A h2B h2n =>
                      have hks0 := (has_set_inv hu0).1
                      have hdist := distinct_map_merge hO h2k h2n hks0 hrest hzs
                      have hq : ∀ a b, Has S.kinds Cd kk.lk a → Has S.kinds Cd kk.lk b →
                          O.value_eq Ps fuel a b = .Ok (open Classical in decide (keyNF a = keyNF b)) :=
                        fun a b ha hb => ek_veq_keyNF hO hC.eqKinds hC.eqSrc (EK.ok_of_key hkk) ha hb
                      rw [map_without_filter hO fun k b hm x hx => hq _ _ (hks0 x hx) (h2k k b hm)]
                        at hrest
                      cases hrest
                      have hrestr := map_without_filter (fuel := fuel) (Ps := Ps) (ks := xs0) hO
                        fun k b hm x hx => hq _ _ (hks0 x hx) (h2k k b (hsub2 hm))
                      have hzs0 := hzs
                      obtain ⟨zsr, hzsr, hzsub, hstz⟩ := map_take_keyStableD hO hq hsub1 hst1 h1k hks0
                        (fun k b hm => h2k k b (List.mem_filter.mp hm).1)
                        (fun x hx => List.mem_filter.mpr
                          ⟨hsub2 (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩)
                        (keyStableD_outOf hst2 xs0) hzs
                      have h1e := fun a b hm => And.intro (h1k a b (hsub1 hm)) (h1w a b (hsub1 hm))
                      have h2e := fun a b hm => And.intro (h2k a b (hsub2 hm)) (h2w a b (hsub2 hm))
                      have hqk : EqOn O Ps P (VH S.kinds Cd S.ctors C kk) :=
                        hQ (EK.ok_of_key (E := S.eqSorts) hkk)
                      have ru' := set_vh hu0 ru
                      obtain ⟨rest', hrest', rr⟩ := map_without_pw hO hqk ru'
                        (pwe_and_or (pwe_vh h2e r21) (r2d.elim .inl fun h => .inr h.1)) hrestr
                      obtain ⟨zs', hzs', rz⟩ := map_take_pw hO hqk
                        (pwe_and_or (pwe_vh h1e r11) (r1d.elim .inl fun h => .inr h.1))
                        (Rw := fun a b => VH S.kinds Cd S.ctors C w a b ∧ (CT.plain = true ∨ DF CT w.lk a b))
                        ⟨⟨h1d, r12⟩, r1d.elim .inl fun h => .inr h.2⟩ ru' rr hzsr
                      obtain ⟨rz, rz2⟩ := pwe_and_or_inv rz
                      have hm : mergeRes O P fuel (.SetV A' xs0') (.MapV A1' B1' xs' d1')
                          (.MapV kt' vt' ys' d2') = .Ok (.MapV kt' vt' zs' d2') := by
                        simp only [mergeRes, set_elems, hrest', hzs']
                      have hzm := map_take_mem hO hzs0
                      refine ⟨.mmap (fun a b hm => ?_) (fun a b hm => ?_) h2d h2A h2B hdist,
                        .MapV kt' vt' zs' d2', ?_,
                        max (max Bf (max Ne1 (max Ne2 Ne3))) 2,
                        fun hu => by have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega,
                        fun f hf => ?_⟩
                      · rcases hzm a b hm with hm | ⟨hk, -⟩
                        · exact h2k a b (List.mem_filter.mp hm).1
                        · exact hks0 a hk
                      · rcases hzm a b hm with hm | ⟨-, rfl | ⟨x, hx⟩⟩
                        · exact h2w a b (List.mem_filter.mp hm).1
                        · exact h1d
                        · exact h1w x b hx
                      · simp only [VK]
                        exact ⟨r22, zsr, hzsub, hstz, vh_ventries rz,
                          rz2.elim .inl fun h => r2d.elim .inl fun h' => .inr ⟨h, h'.2⟩⟩
                      simp only [fevalA, feval_listA, e1 f (by omega), e2 f (by omega),
                        e3 f (by omega)]
                      exact hMerge.1 g kk hg w _ _ _ _ hkk hwk ⟨_, _, A', xs0, xs0', rfl, ru⟩
                        ⟨_, _, A1', B1', xr, xs', d1, d1', rfl, r11, r12⟩
                        ⟨_, _, kt', vt', yr, ys', d2, d2', rfl, r21, r22⟩ fuel hm f (by omega) _ _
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
  | @mapMerge _ t t' a a' b b' kk w g tps hg hkk hwk _ _ _ iht iha ihb =>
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
                      obtain ⟨⟨r11, r12⟩, r1d⟩ := vk_map_iff.mp r1
                      cases m2' <;> try (simp only [VK] at r2; done)
                      next kt' vt' ys' d2' =>
                      obtain ⟨⟨r21, r22⟩, r2d⟩ := vk_map_iff.mp r2
                      simp only [set_elems] at hrest hzs
                      cases h10 with
                      | map h1k h1w h1d =>
                      cases h20 with
                      | map h2k h2w h2d h2A h2B h2n =>
                      have h1e := fun a b hm => And.intro (h1k a b hm) (h1w a b hm)
                      have h2e := fun a b hm => And.intro (h2k a b hm) (h2w a b hm)
                      have hqk : EqOn O Ps P (VH S.kinds Cd S.ctors C kk) :=
                        hQ (EK.ok_of_key (E := S.eqSorts) hkk)
                      have ru' := set_vh hu0 ru
                      obtain ⟨rest', hrest', rr⟩ := map_without_pw hO hqk ru'
                        (pwe_and_or (pwe_vh h2e r21) (r2d.elim .inl fun h => .inr h.1)) hrest
                      obtain ⟨zs', hzs', rz⟩ := map_take_pw hO hqk
                        (pwe_and_or (pwe_vh h1e r11) (r1d.elim .inl fun h => .inr h.1))
                        (Rw := fun a b => VH S.kinds Cd S.ctors C w a b ∧ (CT.plain = true ∨ DF CT w.lk a b))
                        ⟨⟨h1d, r12⟩, r1d.elim .inl fun h => .inr h.2⟩ ru' rr hzs
                      obtain ⟨rz, rz2⟩ := pwe_and_or_inv rz
                      have hm : mergeRes O P fuel (.SetV A' xs0') (.MapV A1' B1' xs' d1')
                          (.MapV kt' vt' ys' d2') = .Ok (.MapV kt' vt' zs' d2') := by
                        simp only [mergeRes, set_elems, hrest', hzs']
                      refine ⟨.map (fun a b hm => (vh_hasE rz a b hm).1)
                          (fun a b hm => (vh_hasE rz a b hm).2) h2d h2A h2B
                          (distinct_map_merge hO h2k h2n (has_set_inv hu0).1 hrest hzs),
                        .MapV kt' vt' zs' d2',
                        vk_map_iff.mpr ⟨⟨vh_ventries rz, r22⟩,
                          rz2.elim .inl fun h => r2d.elim .inl fun h' => .inr ⟨h, h'.2⟩⟩,
                        max (max Bf (max Ne1 (max Ne2 Ne3))) 2,
                        fun hu => by have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega,
                        fun f hf => ?_⟩
                      simp only [fevalA, feval_listA, e1 f (by omega), e2 f (by omega),
                        e3 f (by omega)]
                      exact hMerge.1 g kk hg w _ _ _ _ hkk hwk ⟨_, _, A', xs0, xs0', rfl, ru⟩
                        ⟨_, _, A1', B1', xs, xs', d1, d1', rfl, r11, r12⟩
                        ⟨_, _, kt', vt', ys, ys', d2, d2', rfl, r21, r22⟩ fuel hm f (by omega) _ _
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
  | @constMap _ d d' K V kk w g tps hg hK hV _ ihd =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihd := ihd.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA, feval_map_entriesA] at hv
    split at hv
    · next dv hd =>
      cases hv
      obtain ⟨hkd, dv', rd, Ne1, Ue1, e1⟩ := ihd Bf env env' hΓ hTy fuel hfn dv hd
      obtain ⟨A', B', hc⟩ := hMerge.2.1 g hg dv' tps (env_types env')
      refine ⟨.map (fun a b h => by simp at h) (fun a b h => by simp at h) hkd
          (storedOk_resolve hO hK) (storedOk_resolve hO hV) (by simpa [map_keys] using EK.distinct_nil kk),
        .MapV A' B' [] dv',
        vk_map_iff.mpr ⟨⟨trivial, lk_ve hkd rd⟩,
          (df_or_ek rd).elim .inl fun h => .inr ⟨trivial, h⟩⟩, max (max Bf Ne1) 2,
        fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      simp only [fevalA, feval_listA, e1 f (by omega)]
      exact hc f (by omega)
    · cases hv
    · cases hv
  | @finiteMapCons _ ps d x y m' x' y' K V kk w hok _ _ _ ihm ihx ihy =>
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
        have hm : fevalA A noGraph O Ps fuel env (.FiniteMap ps d K V) =
            .Ok (.MapV (O.resolve (env_types env) K) (O.resolve (env_types env) V) xs dv) := by
          simp only [fevalA, hxs, hd]
        obtain ⟨hkm, mv', rm, Ne1, Ue1, e1⟩ := ihm Bf env env' hΓ hTy fuel hfn _ hm
        obtain ⟨hkx, xv', rx, Ne2, Ue2, e2⟩ := ihx Bf env env' hΓ hTy fuel hfn xv hx
        obtain ⟨hky, yv', ry, Ne3, Ue3, e3⟩ := ihy Bf env env' hΓ hTy fuel hfn yv hy
        cases mv' <;> try (simp only [VK] at rm; done)
        next A' B' xs' d' =>
        obtain ⟨⟨rm1, rm2⟩, rmd⟩ := vk_map_iff.mp rm
        cases hkm with
        | map hmk hmw hmd hmA hmB hmn =>
        obtain ⟨ys', hys', hr⟩ := map_put_pw hO (hQ hok) (lk_vh hkx rx)
          (Rw := fun a b => VH S.kinds Cd S.ctors C w a b ∧ (CT.plain = true ∨ DF CT w.lk a b))
          ⟨lk_vh hky ry, df_or_ek ry⟩
          (pwe_and_or (pwe_vh (fun a b hm => ⟨hmk a b hm, hmw a b hm⟩) rm1)
            (rmd.elim .inl fun h => .inr h.1)) hput
        obtain ⟨hr, hr2⟩ := pwe_and_or_inv hr
        have hh := vh_hasE hr
        refine ⟨.map (fun a b h => (hh a b h).1) (fun a b h => (hh a b h).2) hmd hmA hmB
            (distinct_map_put hO hmk hmn hkx hput),
          .MapV A' B' ys' d', vk_map_iff.mpr ⟨⟨vh_ventries hr, rm2⟩,
            hr2.elim .inl fun h => rmd.elim .inl fun h' => .inr ⟨h, h'.2⟩⟩,
          max Bf (max Ne1 (max Ne2 Ne3)),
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
    exact ⟨.fp hb.2 FpCanon.canon_canonical, _, ⟨_, rfl, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | rmLit m =>
    refine ⟨?_, fun hp => by cases m <;> simp [Inox.FMono.propForm, rmExpr] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hm : v = .RoundingModeV m := by
      cases m <;> simp only [rmExpr, fevalA] at hv <;> cases hv <;> rfl
    subst hm
    exact ⟨.rm m, _, ⟨m, rfl, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [fevalA]⟩
  | @fpCmp _ c es ss g tps a a' b b' hg _ _ iha ihb =>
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
        obtain ⟨x, rfl, rfl⟩ := ra
        obtain ⟨y, rfl, rfl⟩ := rb
        obtain ⟨r, rfl⟩ := fpCmp_bool hv
        refine ⟨.bool r, _, .prim rfl, max Bf (max (max Ne1 Ne2) 2),
          fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, feval_listA, e1 f (by omega), e2 f (by omega)]
        rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @fpCls _ c es ss g tps a a' hg _ iha =>
    refine ⟨?_, fun hp => by cases c <;> simp [Inox.FMono.propForm, fpClassExpr] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [fevalA_cls] at hv
    split at hv
    · next va ha =>
      obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      obtain ⟨x, rfl, rfl⟩ := ra
      obtain ⟨r, rfl⟩ := fp_class_bool hv
      refine ⟨.bool r, _, .prim rfl, max Bf (max Ne1 2),
        fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      simp only [fevalA, feval_listA, e1 f (by omega)]
      rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
      exact hv
    · cases hv
    · cases hv
  | @fpUn _ u es ss g tps a a' hg hes _ iha =>
    refine ⟨?_, fun hp => by cases u <;> simp [Inox.FMono.propForm, FpU.expr] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨e0, s0, x, ha, rfl⟩ := fevalA_un_ok hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨x', hx', rfl⟩ := ra
    cases hx'
    have hr := fp_res hes (fpU_range (u := u) hes (fp_arg hes (fp_has hka)))
    refine ⟨.fp hr (fpU_canon hes), _, ⟨_, rfl, rfl⟩, max Bf (max Ne1 2),
      fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    exact fpBits_ok hes hr
  | @fpBin _ o es ss g tps a a' b b' hg hes _ _ iha ihb =>
    refine ⟨?_, fun hp => by cases o <;> simp [Inox.FMono.propForm, FpB.expr] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨va, vb, ha, hb, hv⟩ := fevalA_bin_ok hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hb
    obtain ⟨x, rfl, rfl⟩ := ra
    obtain ⟨y, rfl, rfl⟩ := rb
    obtain ⟨e0, s0, x0, y0, hx0, hy0, rfl⟩ := fp_binary_ok hv
    cases hx0
    cases hy0
    have hr := fp_res hes (FpRange.fp_op_range (op := o.op) (rm := .RNE) hes.1 hes.2
      (fp_arg hes (fp_has hka)) (fp_arg hes (fp_has hkb)))
    refine ⟨.fp hr (FpCanon.fp_op_canon hes.1 hes.2), _, ⟨_, rfl, rfl⟩, max Bf (max (max Ne1 Ne2) 2),
      fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e1 f (by omega), e2 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    exact fpBits_ok hes hr
  | @fpRUn _ u es ss g tps r r' a a' hg hes _ _ ihr iha =>
    refine ⟨?_, fun hp => by cases u <;> simp [Inox.FMono.propForm, FpRU.expr] at hp⟩
    replace ihr := ihr.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨m, e0, s0, x, hrm, ha, rfl⟩ := fevalA_run_ok hv
    obtain ⟨-, vr', rr, Ne0, Ue0, e0'⟩ := ihr Bf env env' hΓ hTy fuel hfn _ hrm
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨m', hm', rfl⟩ := rr
    cases hm'
    obtain ⟨x', hx', rfl⟩ := ra
    cases hx'
    have hr := fp_res hes (fpRU_range (u := u) (m := m) hes (fp_arg hes (fp_has hka)))
    refine ⟨.fp hr (fpRU_canon hes), _, ⟨_, rfl, rfl⟩, max Bf (max (max Ne0 Ne1) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode]
    exact fpBits_ok hes hr
  | @fpRBin _ o es ss g tps r r' a a' b b' hg hes _ _ _ ihr iha ihb =>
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
    obtain ⟨x, rfl, rfl⟩ := ra
    obtain ⟨y, rfl, rfl⟩ := rb
    obtain ⟨e0, s0, x0, y0, hx0, hy0, rfl⟩ := fp_binary_ok hv
    cases hx0
    cases hy0
    have hr := fp_res hes (FpRange.fp_op_range (op := o.op) (rm := m) hes.1 hes.2
      (fp_arg hes (fp_has hka)) (fp_arg hes (fp_has hkb)))
    refine ⟨.fp hr (FpCanon.fp_op_canon hes.1 hes.2), _, ⟨_, rfl, rfl⟩, max Bf (max (max Ne0 (max Ne1 Ne2)) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega), e2 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode]
    exact fpBits_ok hes hr
  | @fpFma _ es ss g tps r r' a a' b b' c c' hg hes _ _ _ _ ihr iha ihb ihc =>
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
    obtain ⟨x', hx', rfl⟩ := ra
    cases hx'
    obtain ⟨y', hy', rfl⟩ := rb
    cases hy'
    obtain ⟨z', hz', rfl⟩ := rc
    cases hz'
    have hr := fp_res hes (FpRange.fp_fma_range (rm := m) (x := x) (y := y) hes.1 hes.2
      (fp_arg hes (fp_has hkc)))
    refine ⟨.fp hr (FpCanon.fp_fma_canon hes.1 hes.2), _, ⟨_, rfl, rfl⟩, max Bf (max (max (max Ne0 Ne1) (max Ne2 Ne3)) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega,
      fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega), e2 f (by omega),
      e3 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode]
    exact fpBits_ok hes hr
  | @fpCast _ es ss e2 s2 g tps r r' a a' hg hes _ _ ihr iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihr := ihr.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨m, va, x, hrm, ha, hc, rfl⟩ := fevalA_cast_ok hv
    obtain ⟨-, vr', rr, Ne0, Ue0, e0'⟩ := ihr Bf env env' hΓ hTy fuel hfn _ hrm
    obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨m', hm', rfl⟩ := rr
    cases hm'
    obtain ⟨y, rfl, rfl⟩ := ra
    have hr := fp_res hes (FpRange.fp_cast_range hes.1 hes.2 (fun _ _ h => by cases h) hc)
    refine ⟨.fp hr (FpCanon.fp_cast_canon hes.1 hes.2 (fun _ _ h => by cases h) hc), _, ⟨_, rfl, rfl⟩, max Bf (max (max Ne0 Ne1) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode, fpCastBits, hc]
    exact fpBits_ok hes hr
  | @fpOfBv _ sg w es ss g tps r r' a a' hg hes _ _ ihr iha =>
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
    have hva : va' = .BVV sg w y := vr_prim ra rfl
    subst hva
    have hr := fp_res hes (FpRange.fp_cast_range hes.1 hes.2 (fun _ _ h => by cases h) hc)
    refine ⟨.fp hr (FpCanon.fp_cast_canon hes.1 hes.2 (fun _ _ h => by cases h) hc), _, ⟨_, rfl, rfl⟩, max Bf (max (max Ne0 Ne1) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode, fpCastBits, hc]
    exact fpBits_ok hes hr
  | @fpOfReal _ es ss g tps r r' a a' hg hes _ _ ihr iha =>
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
    have hva := vr_prim ra rfl
    subst hva
    have hr := fp_res hes (FpRange.fp_cast_range hes.1 hes.2
      (fun _ _ h => by cases h; omega) hc)
    refine ⟨.fp hr (FpCanon.fp_cast_canon hes.1 hes.2 (fun _ _ h => by cases h; omega) hc), _, ⟨_, rfl, rfl⟩, max Bf (max (max Ne0 Ne1) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode, fpCastBits, hc]
    exact fpBits_ok hes hr
  | @fpFromBits _ sg es ss g tps a a' hg hes _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨sg', x, ha, rfl⟩ := fevalA_fromBits_ok hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨y, hy, hb⟩ := bv_has hka
    cases hy
    have hva : va' = .BVV sg (es + ss) x := vr_prim ra rfl
    subst hva
    have hr := fp_res hes (FpRange.fp_canonical_range hes.1 hes.2 (fp_arg hes hb.2))
    refine ⟨.fp hr FpCanon.canon_canonical, _, ⟨_, rfl, rfl⟩, max Bf (max Ne1 2),
      fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    exact fpBits_ok hes hr
  | @fpToReal _ es ss g tps a a' hg _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨e0, s0, x, ha, hfx⟩ := fevalA_toReal_ok hv
    obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨x', hx', rfl⟩ := ra
    cases hx'
    have hp := fpToReal_prim hfx
    refine ⟨fpToReal_rat hfx, v, .prim hp, max Bf (max Ne1 2),
      fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    exact hfx
  | @fpToBvU _ w es ss g tps r r' a a' hg hes _ _ ihr iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihr := ihr.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨m, e0, s0, x, hrm, ha, rfl⟩ := fevalA_toBv_ok hv
    obtain ⟨-, vr', rr, Ne0, Ue0, e0'⟩ := ihr Bf env env' hΓ hTy fuel hfn _ hrm
    obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨m', hm', rfl⟩ := rr
    cases hm'
    obtain ⟨x', hx', rfl⟩ := ra
    cases hx'
    have hb := bv_mod_range (x := fpToInt m false w es ss x) hes.2.2
    rw [show bv false w (fp_to_int m es ss x (fpToBvLo false w) (fpToBvHi false w - 1)) =
      .BVV false w (fpToInt m false w es ss x % pow2 w) from rfl]
    refine ⟨.bv ⟨hes.2.2, hb⟩, _, .prim rfl, max Bf (max (max Ne0 Ne1) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode]
    rw [bvBits_ok hes.2.2 hb]
  | @fpToBvS _ w es ss g tps r r' a a' hg hes _ _ ihr iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihr := ihr.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨m, e0, s0, x, hrm, ha, rfl⟩ := fevalA_toBv_ok hv
    obtain ⟨-, vr', rr, Ne0, Ue0, e0'⟩ := ihr Bf env env' hΓ hTy fuel hfn _ hrm
    obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    obtain ⟨m', hm', rfl⟩ := rr
    cases hm'
    obtain ⟨x', hx', rfl⟩ := ra
    cases hx'
    have hb := bv_mod_range (x := fpToInt m true w es ss x) hes.2.2
    rw [show bv true w (fp_to_int m es ss x (fpToBvLo true w) (fpToBvHi true w - 1)) =
      .BVV true w (fpToInt m true w es ss x % pow2 w) from rfl]
    refine ⟨.bv ⟨hes.2.2, hb⟩, _, .prim rfl, max Bf (max (max Ne0 Ne1) 2),
      fun hu => by have := Ue0 hu; have := Ue1 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, e0' f (by omega), e1 f (by omega)]
    rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
    simp only [FpFn.graph, rmOfCode_rmCode]
    rw [bvBits_ok hes.2.2 hb]
  | @fpToBvEnc _ w es ss sg r a a' e' k hes _ _ iha ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hfmt : ∀ e1 s1 x, fevalA A noGraph O Ps fuel env a = .Ok (.FPV e1 s1 x) →
        e1 = es ∧ s1 = ss := by
      intro e1 s1 x hx
      have := (iha.1 Bf env env' hΓ hTy fuel hfn _ hx).1
      cases this; exact ⟨rfl, rfl⟩
    exact ih.1 Bf env env' hΓ hTy fuel hfn v (fevalA_toBvEnc hes hfmt hv)
  | @lam Γ ps b c h n caps tps hl hcap hfree hvar hfreeA =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    have hcaps : ∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w := by
      intro p hp
      obtain ⟨k, hk, hkk⟩ := hcap p hp
      obtain ⟨w, hw, hH, w', hr, he⟩ := hΓ _ _ _ hk
      have hw' : w' = w := by
        rcases hkk with rfl | rfl | rfl
        · cases hH; exact vr_prim hr rfl
        · cases hH with | prim hp => exact vr_prim hr hp
        · cases hH; exact vr_prim hr rfl
      subst hw'
      refine ⟨w', max Bf 1, ?_, hw⟩
      have := he (max Bf 1) (by omega)
      simp only [fevalA, feval_listA] at this
      rw [fcall_nil_tenv] at this
      exact this
    have hargs : ∀ l : List (Id × Id), (∀ p ∈ l, Γ p.1 = some (.Variable p.2, .int) ∧
        occurs_free p.1 (.Lambda ps b) = true) →
        ∃ vs, List.Forall₂ (fun p w => lookup_var (env_vars (capture env (.Lambda ps b))) p.1 =
          .Ok w ∧ ∃ i, w = .IntV i) l vs ∧ ∀ f : Int, feval_list G O P f env'
            (l.map fun p => .Variable p.2) = .Ok vs := by
      intro l hl
      induction l with
      | nil => exact ⟨[], .nil, fun f => by simp [feval_listA]⟩
      | cons p l ih =>
        obtain ⟨vs, h1, h2⟩ := ih fun q hq => hl q (.tail _ hq)
        obtain ⟨hk, hf⟩ := hl p (.head _)
        obtain ⟨w, hw, hH, w', hr, he⟩ := hΓ _ _ _ hk
        have hi : ∃ i, w = .IntV i := by cases hH; exact ⟨_, rfl⟩
        have hw' : w' = w := by cases hH; exact vr_prim hr rfl
        subst hw'
        have he' : lookup_var (env_vars env') p.2 = .Ok w' := by
          have := he (max Bf 1) (by omega)
          simpa [fevalA] using this
        refine ⟨w' :: vs, .cons ⟨?_, hi⟩ h1, fun f => ?_⟩
        · cases env
          simp only [capture, env_vars] at hw ⊢
          rw [Inox.Canon.lookup_sort_trim hf]; exact hw
        · simp only [List.map_cons, feval_listA, fevalA, he', h2]
    obtain ⟨vs, hvs, hvsE⟩ := hargs ((S.at Θ).lamArgs c) fun p hp => ⟨hvar p hp, hfreeA p hp⟩
    obtain ⟨hHas, j, B, ps', hC, hB, hnd, hlen, gc, hgc, hgcv⟩ :=
      hLam c ps b h n caps hl (capture env (.Lambda ps b))
        (by
          cases env
          simpa [capture, env_types] using
            (hTy.2.resolve_right fun hn => by simp [LSig.at, (hn c).1] at hl))
        (Inox.Local.capture_capture (fun _ h => h) env)
        (fun p hp => by
          obtain ⟨w, f, h1, h2⟩ := hcaps p hp
          refine ⟨w, f, h1, ?_⟩
          cases env
          simp only [capture, env_vars] at h2 ⊢
          rw [Inox.Canon.lookup_sort_trim (hfree p hp)]; exact h2)
        vs hvs
    refine ⟨hHas, mkClo h ps' j, ⟨j, ps', .code hC hB, rfl, hnd, hlen⟩, max Bf 1,
      fun _ => by omega, fun f' hf' => ?_⟩
    simp only [fevalA, hvsE]
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
    exact hgcv
  | @lamC Γ ps b c h hl hvar hfreeA =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    have hargs : ∀ l : List (Id × Id), (∀ p ∈ l, (S.lamFn c p.1 = none ∧
        Γ p.1 = some (.Variable p.2, .int) ∨
        ∃ g, S.lamFn c p.1 = some g ∧ Γ p.1 = some (.Variable p.2, .code g)) ∧
        occurs_free p.1 (.Lambda ps b) = true) →
        ∃ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars (capture env (.Lambda ps b))) p.1 =
          .Ok w ∧ LamArgV S C Cd c p.1 w v) l vs ∧ ∀ f : Int, feval_list G O P f env'
            (l.map fun p => .Variable p.2) = .Ok vs ∧
          List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars (capture env (.Lambda ps b))) p.1 =
            .Ok w → LamCT CT S c p.1 w v) l vs := by
      intro l hl
      induction l with
      | nil => exact ⟨[], .nil, fun f => ⟨by simp [feval_listA], .nil⟩⟩
      | cons p l ih =>
        obtain ⟨vs, h1, h2⟩ := ih fun q hq => hl q (.tail _ hq)
        have h3 := (h2 0).2
        replace h2 := fun f => (h2 f).1
        obtain ⟨hk, hf⟩ := hl p (.head _)
        have hlk : ∀ {k : LK}, Γ p.1 = some (.Variable p.2, k) → ∃ w, lookup_var (env_vars
            (capture env (.Lambda ps b))) p.1 = .Ok w ∧ Has S.kinds Cd k w ∧ ∃ w', VK S.ctors C k w w' CT ∧
            lookup_var (env_vars env') p.2 = .Ok w' := by
          intro k hk
          obtain ⟨w, hw, hH, w', hr, he⟩ := hΓ _ _ _ hk
          refine ⟨w, ?_, hH, w', hr, ?_⟩
          · cases env
            simp only [capture, env_vars] at hw ⊢
            rw [Inox.Canon.lookup_sort_trim hf]; exact hw
          · have := he (max Bf 1) (by omega)
            simpa [fevalA] using this
        rcases hk with ⟨hfn0, hk⟩ | ⟨g, hfn1, hk⟩
        · obtain ⟨w, hw, hH, w', hr, he'⟩ := hlk hk
          have hi : ∃ i, w = .IntV i := by cases hH; exact ⟨_, rfl⟩
          have hw' : w' = w := by cases hH; exact vr_prim hr rfl
          refine ⟨w' :: vs, .cons ⟨w, hw, .inl ⟨hfn0, hi, hw'⟩⟩ h1, fun f => ⟨?_,
            .cons (fun _ _ g hg => by rw [hfn0] at hg; cases hg) h3⟩⟩
          simp only [List.map_cons, feval_listA, fevalA, he', h2]
        · obtain ⟨w, hw, hH, w', hr, he'⟩ := hlk hk
          have hCd : Cd g w := by cases hH with | code h => exact h
          refine ⟨w' :: vs, .cons ⟨w, hw, .inr ⟨g, hfn1, hCd, (vk_code.mp hr).1⟩⟩ h1, fun f => ⟨?_,
            .cons (fun w0 hw0 g0 hg0 => by
              rw [hw] at hw0; cases hw0
              rw [hfn1] at hg0; cases hg0
              exact (vk_code.mp hr).2) h3⟩⟩
          simp only [List.map_cons, feval_listA, fevalA, he', h2]
    obtain ⟨vs, hvs, hvsE⟩ := hargs ((S.at Θ).lamArgs c) fun p hp => ⟨hvar p hp, hfreeA p hp⟩
    have hvsC := (hvsE 0).2
    replace hvsE := fun f => (hvsE f).1
    obtain ⟨hHas, j, B, hC, hB, gc, hgc, hgcv⟩ :=
      hLamC c ps b h hl (capture env (.Lambda ps b))
        (by
          cases env
          simpa [capture, env_types] using
            (hTy.2.resolve_right fun hn => by simp [LSig.at, (hn c).2] at hl))
        (Inox.Local.capture_capture (fun _ h => h) env)
        vs hvs hvsC
    refine ⟨hHas, .IntV j, vk_code_of hC hB, max Bf 1, fun _ => by omega, fun f' hf' => ?_⟩
    simp only [fevalA, hvsE]
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
    exact hgcv
  | not _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next b hb =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb)
      rw [vr_bool r1] at e1
      cases hv
      exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf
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
    rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
    refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
    rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
    refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
    rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
    refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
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
    rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
    refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [fevalA, e1 f (by omega), e2 f (by omega), le_lt hr]
  | notTrue _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (not_of hc)
    rw [vr_bool r1] at e1
    exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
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
      rw [vr_bool r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        split at hv
        · next d hd =>
          obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hd)
          rw [vr_bool r2] at e2
          cases hv
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA]
          rw [feval_orA, feval_orA, feval_orA]
          cases d <;> simp [feval_boolA, e1 f (by omega), e2 f (by omega)]
        · cases hv
        · cases hv
      | false =>
        simp at hv
        cases hv
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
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
      rw [vr_bool r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨d, rfl⟩ := boolHead_bool hh hv
        obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := iha Bf env env' hΓ hTy fuel hfn _ hv
        rw [vr_bool r2] at e2
        refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA]
        rw [feval_orA, feval_orA, feval_orA]
        cases d <;> simp [feval_boolA, e1 f (by omega), e2 f (by omega)]
      | false =>
        simp at hv
        cases hv
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA]
        rw [feval_orA]
        simp [feval_boolA, e1 f (by omega)]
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
      rw [vr_bool r1] at e1
      cases x with
      | true =>
        simp only [dite_true] at hc
        split at hc
        · next d hd =>
          obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _
            (not_of (eval_bool_ok hd))
          rw [vr_bool r2] at e2
          have hcd : d = c := by cases hc; rfl
          subst hcd
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA]
          rw [feval_andA, feval_andA, feval_andA]
          cases d <;> simp [feval_boolA, e1 f (by omega), e2 f (by omega)]
        · cases hc
        · cases hc
      | false =>
        simp at hc
        cases hc
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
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
    rw [vr_bool r1] at e1
    exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
        by simp [fevalA, feval_boolA, e1 f (by omega)]⟩
  | notAndNil =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    simp only [fevalA] at hc
    rw [feval_andA] at hc
    cases hc
    exact ⟨.prim rfl, _, .prim rfl, Bf, fun hu => by omega,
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
      rw [vr_bool r1] at e1
      cases b with
      | true =>
        simp only [dite_true] at hc
        obtain ⟨_, v', r2, Ne2, Ue2, e2⟩ := ihr Bf env env' hΓ hTy fuel hfn _
          (not_of (by simp only [fevalA]; exact hc))
        rw [vr_bool r2] at e2
        refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        have h2 := e2 f (by omega)
        simp only [fevalA] at h2 ⊢
        rw [feval_orA]
        simp [feval_boolA, e1 f (by omega), h2]
      | false =>
        simp at hc
        cases hc
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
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
      rw [vr_bool r1] at e1
      cases a with
      | true =>
        simp only [dite_true] at hv
        split at hv
        · next b hb =>
          obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb)
          rw [vr_bool r2] at e2
          cases hv
          exact ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
            simp [fevalA, feval_boolA, e1 f (by omega), e2 f (by omega)]⟩
        · cases hv
        · cases hv
      | false =>
        simp at hv
        cases hv
        exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf
            => by simp [fevalA, feval_boolA, e1 f (by omega)]⟩
    · cases hv
    · cases hv
  | andNil =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_andA] at hv
    cases hv
    exact ⟨.prim rfl, _, .prim rfl, Bf, fun hu => by omega,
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
      rw [vr_bool r1] at e1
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
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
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
      rw [vr_bool r1] at e1
      cases b0 with
      | true =>
        obtain ⟨_, _, rc, Nc, Uc, ec⟩ := ihc Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb0)
        rw [vr_bool rc] at ec
        simp only [dite_true] at hv
        rw [feval_andA] at hv
        split at hv
        · next b1 hb1 =>
          obtain ⟨_, _, r2, N2, U2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb1)
          rw [vr_bool r2] at e2
          have hv' : v = .BoolV b1 := by
            cases b1 <;> simp at hv <;> first | (rw [feval_andA] at hv; cases hv; rfl) | (cases hv; rfl)
          subst hv'
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 (max Nc N2))),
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
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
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
    exact ⟨.prim rfl, _, .prim rfl, Bf, fun hu => by omega,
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
      rw [vr_bool r1] at e1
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
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA]
        rw [feval_orA]
        simp [feval_boolA, e1 f (by omega)]
    · cases hv
    · cases hv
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
      rw [vr_bool r1] at e1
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
  | @iteVar Γ x _ _ _ _ _ _ _ _ _ ihc iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihc := ihc.1
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ihc Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hc)
      rw [vr_bool r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        have hx := eval_bool_ok hc
        simp only [fevalA] at hx
        have hΓ' : EnvOk G O P S.ctors C S.kinds Cd Bf (trueCtx Γ x) env env' CT := by
          intro z y k' hz
          unfold trueCtx at hz
          split at hz
          · next hzx =>
            subst hzx
            simp only [Option.some.injEq, Prod.mk.injEq] at hz
            obtain ⟨rfl, rfl⟩ := hz
            exact ⟨_, hx, .bool true, _, .prim rfl, fun f _ => by simp [fevalA]⟩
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
      rw [vr_bool r1] at e1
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
  | @forallQ Γ ps ps' ks b b' hT hnr hb ihb =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, .prop _ _ _ _, Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
    · intro Bf env env' hΓ hTy fuel hfn r hr
      rw [ftruthA] at hr
      cases hq : A env ps b with
      | none => rw [hq] at hr; cases hr
      | some c =>
        rw [hq] at hr
        cases hr
        have := hA hT hnr hb Bf env env' hΓ hTy r hq
        exact ⟨Bf, fun _ => by omega, fun f _ => by rw [ftruthA, this]⟩
  | @propNot Γ a a' _ iha =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, .prop _ _ _ _, Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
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
  | @propAssume Γ p p' a a' k hpL _ _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next hc =>
      obtain ⟨hk, v', r2, B2, bd2, e2⟩ := iha.1 Bf env env' hΓ hTy fuel hfn v hv
      have hc' := hAs hpL Bf env env' hΓ hTy true hc
      exact ⟨hk, v', r2, B2, bd2, fun f hf => by simp only [fevalA, hc', e2 f hf]⟩
    · cases hv
    · cases hv
  | @propImplies Γ a a' b b' _ _ iha ihb =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, .prop _ _ _ _, Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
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
  | @propEquals Γ a a' b b' _ _ iha ihb =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, .prop _ _ _ _, Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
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
  | @propIf Γ c c' a a' b b' _ _ _ ihc iha ihb =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, .prop _ _ _ _, Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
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
      exact ⟨.any _, _, .prop _ _ _ _, Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
    · intro Bf env env' hΓ hTy fuel hfn r hr
      rw [ftruthA, ftruth_allA] at hr
      cases hr
      exact ⟨Bf, fun _ => by omega, fun f _ => by rw [ftruthA, ftruth_allA]⟩
  | @propAndCons Γ a a' es es' _ _ iha ihr =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, .prop _ _ _ _, Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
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
      exact ⟨.any _, _, .prop _ _ _ _, Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
    · intro Bf env env' hΓ hTy fuel hfn r hr
      rw [ftruthA, ftruth_anyA] at hr
      cases hr
      exact ⟨Bf, fun _ => by omega, fun f _ => by rw [ftruthA, ftruth_anyA]⟩
  | @propOrCons Γ a a' es es' _ _ iha ihr =>
    refine ⟨?_, fun _ => ?_⟩
    · intro Bf env env' hΓ hTy fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨.any _, _, .prop _ _ _ _, Bf, fun _ => by omega, fun f _ => by rw [fevalA]⟩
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
  | @call _ f g ks k tps tps' es es' hf hi _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨tparams, params, params', body, body', hFS, hFP, hnd, hl1, hl2, hlow⟩ :=
      hF f g ks k hf
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS hv
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs
      cases n with
      | zero => omega
      | succ m =>
      have hTyf : TyOk O (match S.finst f with
          | some θ => tparams.zip θ
          | none => []) (Env.Env (bind_types tparams tps (env_types env)) bs) := by
        rcases hfi : S.finst f with _ | θ
        · exact tyOk_nil _ _
        · exact tyOk_bind hO (tysAt_resolve hO hTy.1 (hi θ hfi))
      obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := (ihn m (Nat.lt_succ_self m) hlow).1 0
        (Env.Env (bind_types tparams tps (env_types env)) bs)
        (Env.Env (bind_types [] tps' (env_types env')) bs') (envOk_params hl 0)
        ⟨hTyf, lamTy_bind hNT hFS _ _ _⟩ (fuel - 1)
        (by omega) v hbody
      refine ⟨hk, v', rv, (max Bf (max Ne1 (Ne2 + 1))),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f' hf' => ?_⟩
      simp only [fevalA, eval_tuple_inv (e1 f' (by omega))]
      rw [fcall_fun (hG f g ks k hf) hFP (by omega) _ _ hbs']
      exact e2 (f' - 1) (by omega)
    · cases hv
    · cases hv
  | @callG _ f g ks k tps tps' es es' hf hk hks _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hcall : fcall noGraph O Ps fuel f tps (env_types env) vs = .Ok v := by
        simp only [fevalA, hvsC] at hvC; exact hvC
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      have hvs' : vs' = vs := vks_primLike_eq hks hHas hvrs
      subst hvs'
      obtain ⟨hkr, gg, hgg, hggv⟩ := hGF f g ks k hf fuel tps (env_types env) vs' v hHas hcall
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; rw [fcallA, dite_eq_left h0] at hcall; cases hcall
      have hpv := has_primLike hk hkr
      have rv : VK S.ctors C k v v CT :=
        vk_of_vr_nc (by cases k <;> simp_all [LK.primLike, LK.plain])
          (fun h e => by subst e; simp [LK.primLike] at hk)
          (fun s e => by subst e; simp [LK.primLike] at hk) (.prim hpv)
      refine ⟨hkr, v, rv, max fuel (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      simp only [fevalA, es]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      exact hggv
    · cases hv
    · cases hv
  | @app _ f f2 g ks k tps' es es' _ hg _ ihf iha =>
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
        obtain ⟨hpos, ps, b, e0, rfl⟩ := fapply_closure hv
        obtain ⟨j, _, rfl, hc, hb⟩ := vk_code_clo hr
        obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
          iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
          hApp g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel v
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
  | @appFn _ f f2 h m ks k es es' _ hg hm _ ihf iha =>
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
        obtain ⟨hpos, ps, b, e0, rfl⟩ := fapply_closure hv
        obtain ⟨j, qs, hr, rfl, hnd, hlen⟩ := hr
        cases hr with
        | @code _ _ _ _ _ hc hb =>
        obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
          iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
          hApp h ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel v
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
  | @unint _ f c g ks k tps' tpc es es' hu hg _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEval O Ps fuel f vs = .Ok v := by
        rw [← feval_unint hO hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEval, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, -⟩ := hUn f c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hApp g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel v hfa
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
  | @unintT _ f c g ks k tps θ tps' tpc es es' hu ht hg _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt O Ps fuel f θ vs = .Ok v := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy.1 ht, tysAt_erase ht]) hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEvalAt, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv⟩ := hUnT f θ c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hApp g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel v hfa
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
  | @unintRef _ f c g r xs ks k tps' tpc es es' pred p' m hu hg hr _ hp iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEval O Ps fuel f vs = .Ok v := by
        rw [← feval_unint hO hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEval, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, -⟩ := hUn f c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hApp g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel v hfa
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
        intro h; simp [LSig.at, h] at hr
      obtain ⟨fuel0, bs, hbs, hpred, -⟩ := hRef f xs r pred hr c g ks k hu hg fuel vs v hHas hu'
      have hE := envOk_ref (B := max fuel (max Bf Ne1)) (r := r) (tys := []) hHas hvrs
        (fun f' hf' => eval_tuple_inv (e1 f' (by omega))) hbs hkr rr ecall
      obtain ⟨_, pv, rp, Bp, hp'⟩ := hBase hne m _ _ _ _ hp _ _ _ hE (.inl rfl) fuel0 _ hpred
      rw [vr_bool rp] at hp'
      refine ⟨hkr, r', rr, max (max Bf Ne1) Bp, fun hu => absurd hu hne, fun f' hf' => ?_⟩
      simp [fevalA, feval_boolA, hp' f' (by omega), ecall f' (by omega)]
    · cases hv
    · cases hv
  | @unintRefTyp _ f c g r t xs ks k tps' tpc tps2 tpc2 tpt es es' es2 ps' pred m hu hg hkp hr ht
      _ _ hp iha iha2 =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace iha2 := iha2.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEval O Ps fuel f vs = .Ok v := by
        rw [← feval_unint hO hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEval, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv, -⟩ := hUn f c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hApp g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel v hfa
      obtain ⟨-, t2, rt2, Ne2, Ue2, e2⟩ :=
        iha2 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs2, rfl, hvrs2⟩ := vk_tuple_inv rt2
      obtain ⟨-, r2, rr2, gg2, hgg2, hggv2⟩ :=
        hApp g ks k hg _ hcd j _ hc hb vs vs2 hHas hvrs2 fuel v hfa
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
        intro h; simp [LSig.at, h] at hr
      obtain ⟨fuel0, bs, hbs, hpred, hty⟩ := hRef f xs r pred hr c g ks k hu hg fuel vs v hHas hu'
      obtain ⟨hprim, gt, hgt, hgtv⟩ := hty t ht
      have hr2 : r2 = v := vk_primLike_eq hkp hprim rr2
      subst hr2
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
      have hand : ∃ Bp, ∀ f', Bp ≤ f' →
          feval_and G O P f' env' ps' = .Ok (.BoolV true) := by
        rcases hp with hp | ⟨q', rfl, hp⟩
        · obtain ⟨_, pv, rp, Bp, hp'⟩ := hBase hne m _ _ _ _ hp _ _ _ hE (.inl rfl) fuel0 _ hpred
          rw [vr_bool rp] at hp'
          exact ⟨Bp, fun f' hf' => by have := hp' f' hf'; simpa only [fevalA] using this⟩
        · obtain ⟨_, pv, rp, Bp, hp'⟩ := hBase hne m _ _ _ _ hp _ _ _ hE (.inl rfl) fuel0 _ hpred
          rw [vr_bool rp] at hp'
          refine ⟨Bp, fun f' hf' => ?_⟩
          rw [feval_andA]
          simp only [feval_boolA, hp' f' hf', dite_true]
          simp [feval_andA]
      obtain ⟨Bp, hand⟩ := hand
      refine ⟨hkr, r', rr, max (max (max Bf Ne1) Ne2) Bp, fun hu => absurd hu hne, fun f' hf' => ?_⟩
      have hcond : feval G O P f' env' (.And (.FunctionInvocation t tpt
          [.FunctionInvocation g tps2 (.FunctionInvocation c tpc2 [] :: es2)] :: ps')) =
          .Ok (.BoolV true) := by
        simp only [fevalA]
        rw [feval_andA]
        simp only [feval_boolA, etyp f' (by omega), dite_true]
        exact hand f' (by omega)
      simp [fevalA, feval_boolA, hcond, ecall f' (by omega)]
    · cases hv
    · cases hv
  | @unintTyp _ f c g t k tpt tpc es e' hu ht _ ih =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ih := ih.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', rv, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    have hvC := Inox.FMono.fevalA_le hO hAle hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEval O Ps fuel f vs = .Ok v := by
        rw [← feval_unint hO hvsC]; exact hvC
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEval, h0] at hu'
      obtain ⟨-, j, -, -, -, -, -, gc, hgc, hgcv, hty⟩ := hUn f c g hu fuel vs v hu'
      obtain ⟨gt, hgt, hgtv⟩ := hty t ht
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
  | @inline Γ f tps es e' k ps body hf h0 hl _ ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨tparams, hFS, -⟩ := hInl f ps body hf
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS hv
      have hE : EnvOk G O P S.ctors C S.kinds Cd Bf (inlineCtx Γ ps es)
          (Env.Env (bind_types tparams tps (env_types env)) bs) env' CT := envOk_inline hΓ hvs hbs
      have hTy0 : TyOk O Θ (Env.Env (bind_types tparams tps (env_types env)) bs) := by
        have h0' : Θ = [] := h0
        subst h0'; exact tyOk_nil _ _
      obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb Bf _ env' hE ⟨hTy0, lamTy_bind hNT hFS _ _ _⟩ (fuel - 1) (by omega) v hbody
      exact ⟨hk, v', rv, (max Bf Ne2), fun hu => by have := Ue2 hu; omega, fun f' hf' => e2 f'
          (by omega)⟩
    · cases hv
    · cases hv
  | @inlineAt Γ f tps θ es e' k ps tparams body m hf ht hθ hl hb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨tparams', hFS, htp⟩ := hInl f ps body hf
    have htp' : tparams = tparams' := htp tparams ht
    subst htp'
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS hv
      have hE : EnvOk G O P S.ctors C S.kinds Cd Bf (inlineCtx Γ ps es)
          (Env.Env (bind_types tparams tps (env_types env)) bs) env' CT := envOk_inline hΓ hvs hbs
      have hTy0 : TyOk O (tparams.zip θ) (Env.Env (bind_types tparams tps (env_types env)) bs) :=
        tyOk_bind hO (tysAt_resolve hO hTy.1 hθ)
      have hlow : Lowers (S.at (tparams.zip θ)) (inlineCtx Γ ps es) body e' k :=
        (lowers_sound _ m).1 _ _ _ _ hb
      cases n with
      | zero => omega
      | succ n0 =>
      obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := (ihn n0 (Nat.lt_succ_self n0) hlow).1 Bf _ env' hE
        ⟨hTy0, lamTy_bind hNT hFS _ _ _⟩ (fuel - 1) (by omega) v hbody
      exact ⟨hk, v', rv, (max Bf Ne2), fun hu => by have := Ue2 hu; omega, fun f' hf' => e2 f'
          (by omega)⟩
    · cases hv
    · cases hv
  | @beta Γ ps b es e' k _ ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    cases env with
    | Env tys vars =>
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      simp only [capture, fapplyA] at hv
      split at hv
      · cases hv
      · next hpos =>
        split at hv
        · next bs hbs =>
          have hE : EnvOk G O P S.ctors C S.kinds Cd Bf (betaCtx Γ (param_ids ps) es (.Lambda ps b))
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
                  .prim rfl, fun _ _ => by simp only [fevalA]⟩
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
  | @betaInl Γ f tps ps b es e' k hf h0 _ ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨tparams, hFS, -⟩ := hInl f [] (.Lambda ps b) hf
    simp only [fevalA] at hv
    split at hv
    · next cl hcl =>
      split at hv
      · next vs hvs =>
        split at hcl
        · next ws hws =>
          obtain ⟨_, bs0, hbs0, hbody⟩ := fcall_inv rfl hFS hcl
          simp only [bind_all] at hbs0
          cases ws with
          | cons _ _ => simp at hbs0
          | nil =>
          simp only [Result.Ok.injEq] at hbs0
          subst hbs0
          simp only [fevalA, Result.Ok.injEq] at hbody
          subst hbody
          simp only [capture, fapplyA] at hv
          split at hv
          · cases hv
          · next hpos =>
            split at hv
            · next bs hbs =>
              have hE : EnvOk G O P S.ctors C S.kinds Cd Bf (inlineCtx Γ (param_ids ps) es)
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
                    .prim rfl, fun _ _ => by simp only [fevalA]⟩
                · cases hp
              have hTy0 : TyOk O Θ (Env.Env (bind_types tparams tps (env_types env))
                  (append_env bs [])) := by
                have h0' : Θ = [] := h0
                subst h0'; exact tyOk_nil _ _
              obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb Bf _ env' hE ⟨hTy0, lamTy_bind hNT hFS _ _ _⟩ (fuel - 1) (by omega) v hv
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
  | @tupleSel Γ es i e e' k hi _ ih =>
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
  | @tupSel Γ e e' i _ ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next t ht =>
      split at hv
      · obtain ⟨_, t', rt, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn _ ht
        obtain ⟨vs', rfl, hvrs⟩ := vr_tuple_inv rt
        obtain ⟨v', hv', rv⟩ := nth_vrs hvrs hv
        refine ⟨.any _, v', rv, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf' => ?_⟩
        simp only [fevalA, e1 f (by omega), hv']
      · cases hv
    · cases hv
    · cases hv
  | @tupSelK Γ e e' i ks k _ hk ihe =>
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
  | @tupAny Γ ks es es' _ hp iha =>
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
      exact ⟨.any _, .TupleV vs', .tuple (vks_vrs hp hvks), Ne1, Ue1, e1⟩
    all_goals cases hv
  | @adt _ c c' ks tps tps' es es' hc _ hp iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨fs, fs', hS, hP, _⟩ := hC.ctor c c' hc
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      cases fconstruct_ok hv
      obtain ⟨_, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hvrs := vks_vrs hp hvks
      refine ⟨.any _, .ADTV c' (erase_all (O.resolve_all (env_types env') tps')) vs', .adt hc hvrs,
        (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      simp only [fevalA, eval_tuple_inv (e1 f (by omega))]
      rw [construct_of hP]
    · cases hv
    · cases hv
  | @adtInv _ c c' p fields B I J n0 ks k0 tps tps' es es' hc hv0 hI _ _ hk0 hp ihi iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihi := ihi.1
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨fs, fs', _, hP, _⟩ := hC.ctor c c' hc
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
        · obtain ⟨_, bs, hbs, hB⟩ := fcall_inv rfl hfun hcall
          simp only [bind_all, Result.Ok.injEq] at hbs
          subst hbs
          have hI' :
              fevalA A noGraph O (.Program fns cs ss is eqm ft) fuel env I = .Ok (.BoolV true) := by
            replace hB := (Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).ok hB
            rw [← instInv_eval (f1 := fuel) (tps := erase_all (O.resolve_all (env_types env)
                tps))
              (env1 := Env.Env (bind_types tparams tps (env_types env))
                [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
              (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ hvs rfl n0 B I hI]
            exact hB
          obtain ⟨_, w', r1, Ne1, Ue1, e1⟩ := ihi Bf env env' hΓ hTy fuel hfn _ hI'
          rw [vr_bool r1] at e1
          obtain ⟨hks, t', rt, Ne2, Ue2, e2⟩ :=
            iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
          obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
          have hvrs := vks_vrs hp hvks
          have hk : Has S.kinds Cd k0 (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)
              := by
            rcases hk0 with rfl | ⟨s1, tps0, rfl, hs1, hcl, rfl⟩
            · exact .any _
            · rw [resolve_all_closed hO _ hcl]; exact .data hs1 hks
          refine ⟨hk, .ADTV c' (erase_all (O.resolve_all (env_types env') tps')) vs',
            (by
              rcases hk0 with rfl | ⟨s1, tps0, rfl, hs1, -, -⟩
              · exact .adt hc hvrs
              · exact vk_adt_df hc hp (fun hpl => by rw [hDk hpl]; change Option.map _ ((S.at Θ).kinds c) = _; rw [hs1]; rfl) hvks), (max Bf
                (max Ne1 Ne2)), fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, feval_boolA, e1 f (by omega), dite_true,
            eval_tuple_inv (e2 f (by omega))]
          rw [construct_of hP]
        · -- an invariant that is a proposition has no lowering
          obtain ⟨_, bs, hbs, hB⟩ := fcall_inv rfl hfun hcall
          simp only [bind_all, Result.Ok.injEq] at hbs
          subst hbs
          replace hB := (Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).ok hB
          rw [instInv_eval (f1 := fuel) (tps := erase_all (O.resolve_all (env_types env)
                tps))
              (env1 := Env.Env (bind_types tparams tps (env_types env))
                [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
              (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ hvs rfl n0 B I hI]
            at hB
          obtain ⟨hkI, -⟩ := ihi Bf env env' hΓ hTy fuel hfn _ hB
          cases hkI with
          | prim h => simp [IsPrim] at h
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @isCtor _ e e' c c' hc _ ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn va ha
      cases ra with
      | prim hp => cases va <;> simp [IsPrim] at hp <;> simp at hv
      | tuple _ => simp at hv
      | code _ _ => simp at hv
      | prop _ _ _ _ => simp at hv
      | set _ _ => simp at hv
      | map _ _ _ _ => simp at hv
      | @adt d d' tps tps' ws ws' hd _ =>
        simp only at hv
        cases hv
        have hiff : (c = d) ↔ (c' = d') := by
          constructor
          · intro h; subst h; rw [show S.ctors _ = _ from hc] at hd; cases hd; rfl
          · intro h; subst h; exact hC.ctorInj _ _ _ hc hd
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [fevalA, e1 f (by omega)]
        simp [hiff]
    · cases hv
    · cases hv
  | @sel _ e e' f0 f0' hf _ ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn va ha
      cases ra with
      | prim hp => cases va <;> simp [IsPrim] at hp <;> simp at hv
      | tuple _ => simp at hv
      | code _ _ => simp at hv
      | prop _ _ _ _ => simp at hv
      | set _ _ => simp at hv
      | map _ _ _ _ => simp at hv
      | @adt c c' tps tps' ws ws' hc hws =>
        obtain ⟨fs, fs', hS, hP, hfs⟩ := hC.ctor c c' hc
        cases Ps with
        | Program fns cs ss is eqs _ =>
        cases P with
        | Program fns' cs' ss' is' eqs' _ =>
        obtain ⟨s, hcs⟩ := hS
        obtain ⟨s', tp0', eq0', hcs', _⟩ := hP
        simp only [hcs] at hv
        obtain ⟨v', hv', rv⟩ := select_lowered hC.fieldInj hfs hws hf hv
        refine ⟨.any _, v', rv, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf' => ?_⟩
        simp only [fevalA, e1 f (by omega), hcs', hv']
    · cases hv
    · cases hv
  | @adtData _ c c' s ks tps tps' es es' tps0 hc hk htp _ hp iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨fs, fs', hS, hP, _⟩ := hC.ctor c c' hc
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      cases fconstruct_ok hv
      obtain ⟨hks, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hvrs := vks_vrs hp hvks
      obtain ⟨hcl, rfl⟩ := htp
      refine ⟨by rw [resolve_all_closed hO _ hcl]; exact .data hk hks,
        .ADTV c' (erase_all (O.resolve_all (env_types env') tps')) vs',
        vk_adt_df hc hp (fun hpl => by rw [hDk hpl]; change Option.map _ ((S.at Θ).kinds c) = _; rw [hk]; rfl) hvks, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      simp only [fevalA, eval_tuple_inv (e1 f (by omega))]
      rw [construct_of hP]
    · cases hv
    · cases hv
  | @selData _ e e' f0 f0' s0 k0 hf hk hpk _ ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn va ha
      obtain ⟨ra, rad⟩ := vk_data.mp ra
      cases ra with
      | prim hp => cases va <;> simp [IsPrim] at hp <;> simp at hv
      | tuple _ => simp at hv
      | code _ _ => simp at hv
      | prop _ _ _ _ => simp at hv
      | set _ _ => simp at hv
      | map _ _ _ _ => simp at hv
      | @adt c c' tps tps' ws ws' hc hws =>
        cases hka with
        | @data _ _ _ ks _ hck hks =>
        obtain ⟨fs, fs', hS, hP, hfs⟩ := hC.ctor c c' hc
        obtain ⟨fs0, hS0, hfk⟩ := hC.kinds c s0 _ ks hck
        cases Ps with
        | Program fns cs ss is eqs _ =>
        cases P with
        | Program fns' cs' ss' is' eqs' _ =>
        obtain ⟨s, hcs⟩ := hS
        obtain ⟨s1, hcs0⟩ := hS0
        obtain ⟨s', tp0', eq0', hcs', _⟩ := hP
        rw [hcs] at hcs0
        cases hcs0
        simp only [hcs] at hv
        obtain ⟨v', hv', rv⟩ := select_lowered hC.fieldInj hfs hws hf hv
        have hdf : CT.plain = true ∨ DF CT k0 v v' := by
          cases hpl : CT.plain
          · right
            rcases rad with h | rad
            · simp [hpl] at h
            cases rad with
            | data hfc hds =>
              simp only [hDk hpl c, hck, Option.map_some, Option.some.injEq] at hfc
              subst hfc
              exact select_df hC.fieldInj hfs hfk hds hf hk hv hv'
            | dataNo hno => exact (hno _ _ _ _ _ _ rfl rfl).elim
            | noClo hn =>
              simp only [has_closure] at hn
              exact .noClo (select_no_closure hn hv)
            | other _ _ hd => exact absurd rfl (hd _)
          · exact .inl rfl
        refine ⟨select_has hfk hks hk hv, v', vk_of_vr_df hpk rv hdf, (max Bf Ne1),
            fun hu => by have := Ue1 hu; omega, fun f hf' => ?_⟩
        simp only [fevalA, e1 f (by omega), hcs', hv']
    · cases hv
    · cases hv
  | @eqWrap _ a a' b b' c _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨_, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨i, tpa, rfl, rfl⟩ := ra
        obtain ⟨j, tpb, rfl, rfl⟩ := rb
        split at hv
        · next r hr =>
          cases hv
          have h1 : O.value_eq Ps fuel (.IntV i) (.IntV j) = .Ok (decide (i = j)) := by
            rw [hO.value_eq]; simp
          have hr' : O.value_eq P fuel (.ADTV c tpa [.IntV i]) (.ADTV c tpb [.IntV j]) = .Ok r := by
            rw [h1] at hr
            cases hr
            rw [hO.value_eq]
            simp only [hC.noEq c, dite_true]
            rw [hO.values_eq]
            simp only []
            rw [hO.value_eq]
            by_cases hij : i = j
            · subst hij
              simp [hO.values_eq]
            · simp [hij]
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hr', Inox.Bridge.value_eq_fuel hO hC.noEq f fuel]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @eqData _ a a' b b' s hs _ _ iha ihb =>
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
        obtain ⟨q, q1, q2⟩ := vr_eq hO hC.ctorInj hC.eqKinds (hC.eqSrc s hs) hC.noEq
          (sizeOf va + 1) (Nat.lt_succ_self _) (k := .data s) hs hka hkb (vk_data.mp ra).1 (vk_data.mp rb).1
        rw [q1] at hv
        cases hv
        refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [fevalA, e1 f (by omega), e2 f (by omega), q2, Inox.Bridge.value_eq_fuel hO hC.noEq f fuel]
      · cases hv
      · cases hv
    · cases hv
    · cases hv

/-- The truth of the quantifiers of the input at a depth is that of the lowered ones: the
hypothesis of `lowers_both`, by induction on the depth, with `lowers_both` for the instances,
which are read at the depths below. -/
theorem lowers_asm (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2)) :
    ∀ (d : Depth), (∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {ps ps' : List Param}
      {ks : List LK} {b b' : Expr}, PrimPs Θ ps ps' ks →
      S.urefs = [] → Lowers (S.at Θ) (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b'
        (propK b) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env ∧ LamTy S env → ∀ r, asmD noGraph O Ps d env ps b = some r →
          asmC G O P env' ps' b' = some r) ∧
    (∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' : Expr},
      Lowers (S.at Θ) Γ p p' (propK p) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env ∧ LamTy S env → ∀ r, (asmD noGraph O Ps d).as env p = some r →
          (asmC G O P).as env' p' = some r) := by
  intro d
  induction d with
  | zero =>
    exact ⟨fun _ _ _ _ _ _ _ _ r hr => by simp [asmD] at hr,
      fun _ _ _ _ _ _ r hr => by simp [asmD] at hr⟩
  | node g ih =>
    refine ⟨?fa, ?as⟩
    case as =>
      intro Θ Γ p p' hp B env env' hΓ hTy r hr
      obtain ⟨m, hm⟩ := Inox.FMono.asmD_node_as_inv hr
      rw [Inox.FLocal.ftruth_capture (Inox.FLocal.asmD_local _)] at hm
      have both := lowers_both (A := asmD noGraph O Ps (g (capture env p) [] p []))
        hO hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk (Inox.FMono.asmD_le_asmC hO _)
        (ih _ _ _ []).1 (ih _ _ _ []).2 m.toNat hp
      obtain ⟨B', _, em⟩ := operand_truth (both.1 B _ _ hΓ hTy)
        (fun hp => both.2 hp B _ _ hΓ hTy) m (Int.self_le_toNat m) r hm
      exact (Inox.FMono.asmC_as_iff hO).2 ⟨_, em _ (Int.le_refl _)⟩
    intro Θ Γ ps ps' ks b b' hT hnr hb B env env' hΓ hTy r hr
    have hc := Inox.FMono.asmD_node_inv hr
    cases env with
    | Env tys vars =>
    cases env' with
    | Env tys' vars' =>
    have inst : ∀ vs, PrimVs ps' vs → ∀ (c : Bool) (m : Int),
        ftinstanceA (asmD noGraph O Ps (g (capture (.Env tys vars) (.Forall ps b)) ps b vs)) noGraph O Ps m
          (.Env tys vars) ps vs b = .Ok c →
        ∃ m', ftinstance G O P m' (.Env tys' vars') ps' vs b' = .Ok c := by
      intro vs hv c m hm
      obtain ⟨bs, hbs⟩ := bind_all_prims hT hv
      obtain ⟨bs', hbs'⟩ := bind_all_prims (hT.right (Θ' := [])) hv
      simp only [ftinstanceA, hbs] at hm
      have both := lowers_both (A := asmD noGraph O Ps (g (capture (.Env tys vars) (.Forall ps b)) ps b vs))
        hO hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk (Inox.FMono.asmD_le_asmC hO _)
        (fun hT' hnr' hb' B' e1 e2 hΓ' hTy' r' hr' => (ih _ _ _ vs).1 hT' hnr' hb' B' e1 e2 hΓ' hTy' r' hr')
        (ih _ _ _ vs).2
        m.toNat hb
      have hΓ' := envOk_foralls hΓ hT hv hbs hbs'
      obtain ⟨B', _, em⟩ := operand_truth (both.1 B _ _ hΓ' hTy)
        (fun hp => both.2 hp B _ _ hΓ' hTy) m (Int.self_le_toNat m) c hm
      exact ⟨max m B', by simp only [ftinstanceA, hbs']; exact em _ (Int.le_refl _)⟩
    have hcT : TyOk O Θ (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) := by
      simpa [capture, TyOk, env_types] using hTy.1
    have hq := pht_prims (Q := P) hO (hT.right (Θ' := []))
      (capture (.Env tys' vars') (.Forall ps' (.BooleanLiteral true))) (tyOk_nil _ _)
    have hi := pht_prims (Q := Ps) hO hT _ hcT
    rcases hc with ⟨rfl, vs, -, hvs, m, hm⟩ | ⟨rfl, hall⟩
    · have hv := ((hi vs).2).mp hvs
      rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
      obtain ⟨m', hm'⟩ := inst vs hv _ _ hm
      exact (Inox.FLocal.asmC_false_iff hO).2
        ⟨vs, hTW.wfc (hq vs).1, ((hq vs).2).mpr hv, m', hm'⟩
    · refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs => ?_
      have hv := ((hq vs).2).mp (hvs (hTW.wfc (hq vs).1))
      obtain ⟨m, hm⟩ := hall vs fun _ => ((hi vs).2).mpr hv
      rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
      exact inst vs hv _ _ hm

/-- Where an expression of the input evaluates to a value with some fuel, the expression that it
is lowered to evaluates to a value that relates to it with that fuel or more, when the variables
have their values with the fuel `B` or more, and the value is of the kind of the relation. The
fuel that the lowered expression needs does not depend on the values of the variables. -/
theorem lowers_eval (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2)) :
    ∀ (n : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env ∧ LamTy S env → ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value), feval noGraph O Ps fuel env e =
            .Ok v →
          Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.ctors C k v v' CT ∧
            ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
              ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v' :=
  fun n _ _ _ _ _ h => (lowers_both hO hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk (Asm.Le.refl _)
    (lowers_asm hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk (dstar noGraph O Ps)).1
    (lowers_asm hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk (dstar noGraph O Ps)).2 n h).1

/-- A lowered proposition, or expression of a primitive value, holds where the one of the input
does, and fails where it does. -/
theorem lowers_truth (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr}
    (h : Lowers (S.at Θ) Γ e e' (propK e)) {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env ∧ LamTy S env)
    {fuel : Int} {r : Bool} (hr : ftruth noGraph O Ps fuel env e = .Ok r) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' e' = .Ok r := by
  have both := lowers_both hO hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk (Asm.Le.refl _)
    (lowers_asm hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk (dstar noGraph O Ps)).1
    (lowers_asm hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk (dstar noGraph O Ps)).2 fuel.toNat h
  obtain ⟨B', _, em⟩ := operand_truth (both.1 B env env' hΓ hTy)
    (fun hp => both.2 hp B env env' hΓ hTy) fuel (Int.self_le_toNat fuel) r hr
  exact ⟨max fuel B', em⟩


/-- A call of a function of the input whose body is a proposition holds where its body, lowered
in the environment of its arguments, holds in the query: the call evaluates to the body as a
proposition, whose truth is that of the body in the environment of the call. -/
theorem inline_truth (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
{Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {f : Id} {tps θ : List Ty} {es : List Expr}
    {ps tparams : List Id} {body p' : Expr} (hf : S.inl f = some (ps, body))
    (ht : S.inlT f = some tparams) (hθ : TysAt Θ tps θ) (hp : Inox.FMono.propForm body = true)
    (h : Lowers (S.at (tparams.zip θ)) (inlineCtx Γ ps es) body p' .any)
    {B : Int} {env env' : Env} (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hTy : TyOk O Θ env ∧ LamTy S env) {fuel : Int} {r : Bool}
    (hr : ftruth noGraph O Ps fuel env (.FunctionInvocation f tps es) = .Ok r) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' p' = .Ok r := by
  obtain ⟨tparams', hFS, htp⟩ := hInl f ps body hf
  have htp' : tparams = tparams' := htp tparams ht
  subst htp'
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at hr
  simp only [fevalA] at hr
  split at hr
  · next vs hvs =>
    cases hc : fcallA (asmC noGraph O Ps) noGraph O Ps fuel f tps (env_types env) vs with
    | Ok v =>
      rw [hc] at hr
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS hc
      rw [Inox.FMono.feval_propForm hp] at hbody
      cases hbody
      simp only [Inox.FMono.leafT, show ¬ fuel ≤ 0 by omega, ite_false, hp, ite_true] at hr
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hr
      have hE := envOk_inline (tys := bind_types tparams tps (env_types env)) hΓ hvs hbs
      exact lowers_truth hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk
        (Θ := tparams.zip θ) (by simpa [propK, hp] using h) hE
        ⟨tyOk_bind hO (tysAt_resolve hO hTy.1 hθ), lamTy_bind hNT hFS _ _ _⟩ hr
    | Stuck => rw [hc] at hr; simp [Inox.FMono.leafT] at hr
    | OutOfFuel => rw [hc] at hr; simp [Inox.FMono.leafT] at hr
  · simp [Inox.FMono.leafT] at hr
  · simp [Inox.FMono.leafT] at hr

/-- A call of a function of the input whose body is a proposition that implies the proposition
`body'` (in any environment) holds where `body'`, lowered in the environment of its arguments,
holds in the query: the call evaluates to the body as a proposition, whose truth is that of the
body in the environment of the call, where `body'` then holds. -/
theorem inline_truth_imp (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
{Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {f : Id} {tps θ : List Ty} {es : List Expr}
    {ps tparams : List Id} {body body' p' : Expr} (hf : S.inl f = some (ps, body))
    (ht : S.inlT f = some tparams) (hθ : TysAt Θ tps θ) (hp : Inox.FMono.propForm body = true)
    (hp' : Inox.FMono.propForm body' = true)
    (himp : ∀ fuel E, ftruth noGraph O Ps fuel E body = .Ok true →
      ∃ m, ftruth noGraph O Ps m E body' = .Ok true)
    (h : Lowers (S.at (tparams.zip θ)) (inlineCtx Γ ps es) body' p' .any)
    {B : Int} {env env' : Env} (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hTy : TyOk O Θ env ∧ LamTy S env) {fuel : Int}
    (hr : ftruth noGraph O Ps fuel env (.FunctionInvocation f tps es) = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' p' = .Ok true := by
  obtain ⟨tparams', hFS, htp⟩ := hInl f ps body hf
  have htp' : tparams = tparams' := htp tparams ht
  subst htp'
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at hr
  simp only [fevalA] at hr
  split at hr
  · next vs hvs =>
    cases hc : fcallA (asmC noGraph O Ps) noGraph O Ps fuel f tps (env_types env) vs with
    | Ok v =>
      rw [hc] at hr
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS hc
      rw [Inox.FMono.feval_propForm hp] at hbody
      cases hbody
      simp only [Inox.FMono.leafT, show ¬ fuel ≤ 0 by omega, ite_false, hp, ite_true] at hr
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hr
      obtain ⟨m', hr⟩ := himp _ _ hr
      have hE := envOk_inline (tys := bind_types tparams tps (env_types env)) hΓ hvs hbs
      exact lowers_truth hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk
        (Θ := tparams.zip θ) (by simpa [propK, hp'] using h) hE
        ⟨tyOk_bind hO (tysAt_resolve hO hTy.1 hθ), lamTy_bind hNT hFS _ _ _⟩ hr
    | Stuck => rw [hc] at hr; simp [Inox.FMono.leafT] at hr
    | OutOfFuel => rw [hc] at hr; simp [Inox.FMono.leafT] at hr
  · simp [Inox.FMono.leafT] at hr
  · simp [Inox.FMono.leafT] at hr

/-- Where a call of a function of the input whose body is a proposition holds, the body holds in
the environment of the call, which binds its parameters to the values of the arguments and its
type parameters to the type arguments, and where the lowering of the arguments are those of the
parameters (`inlineCtx`). -/
theorem inline_env
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hO : O.Sound) (hNT : NoTP S Ps) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {f : Id} {tps θ : List Ty} {es : List Expr}
    {ps tparams : List Id} {body : Expr} (hf : S.inl f = some (ps, body))
    (ht : S.inlT f = some tparams) (hθ : TysAt Θ tps θ) (hp : Inox.FMono.propForm body = true)
    {B : Int} {env env' : Env} (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hTy : TyOk O Θ env)
    {fuel : Int} (hr : ftruth noGraph O Ps fuel env (.FunctionInvocation f tps es) = .Ok true) :
    ∃ bs m, EnvOk G O P S.ctors C S.kinds Cd B (inlineCtx Γ ps es)
        (.Env (bind_types tparams tps (env_types env)) bs) env' CT ∧
      (TyOk O (tparams.zip θ) (.Env (bind_types tparams tps (env_types env)) bs) ∧
        LamTy S (.Env (bind_types tparams tps (env_types env)) bs)) ∧
      ftruth noGraph O Ps m (.Env (bind_types tparams tps (env_types env)) bs) body = .Ok true := by
  obtain ⟨tparams', hFS, htp⟩ := hInl f ps body hf
  have htp' : tparams = tparams' := htp tparams ht
  subst htp'
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at hr
  simp only [fevalA] at hr
  split at hr
  · next vs hvs =>
    cases hc : fcallA (asmC noGraph O Ps) noGraph O Ps fuel f tps (env_types env) vs with
    | Ok v =>
      rw [hc] at hr
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS hc
      rw [Inox.FMono.feval_propForm hp] at hbody
      cases hbody
      simp only [Inox.FMono.leafT, show ¬ fuel ≤ 0 by omega, ite_false, hp, ite_true] at hr
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hr
      exact ⟨bs, _, envOk_inline hΓ hvs hbs,
        ⟨tyOk_bind hO (tysAt_resolve hO hTy hθ), lamTy_bind hNT hFS _ _ _⟩, hr⟩
    | Stuck => rw [hc] at hr; simp [Inox.FMono.leafT] at hr
    | OutOfFuel => rw [hc] at hr; simp [Inox.FMono.leafT] at hr
  · simp [Inox.FMono.leafT] at hr
  · simp [Inox.FMono.leafT] at hr

end Evaluation

end Inox.Lowered
