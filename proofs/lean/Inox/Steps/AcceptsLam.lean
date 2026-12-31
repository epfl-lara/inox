/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.LamBodies
public import Inox.Steps.Accepts
import all Inox.Semantics

@[expose] public section

/-!
# Converse acceptance theorems for lambda-body, `OpLams`, and `Exact` simplification steps

Converse acceptance theorems showing that the checks in `Inox.LamBodies`, `Inox.Steps.OpLams`,
and `Inox.Steps.Exact` accept the intended simplification steps:

- `LamBodies`: `ffragF` membership helpers (`Lambda`, `FunctionInvocation` in `ffragFns`, `Let`,
  `IfExpr`, `Assume`, arithmetic, all floating-point, bag, and map ops), `bodyStep` / `bodyRw` /
  `bodyRwF` acceptance (via both `Exact.exactCheck` and `ruleCheck`/`stepCheck` + `revCheck`),
  `stepL` / `stepLF` acceptance for `lamEq` / `lamEqP` / `lamEqD` and propositional traversal
  (`PropNot`, `PropAnd`, `PropOr`, `PropImplies`, `PropEquals`, `PropIf`, left/right `ExtEquals`
  lambda bodies), `lamEq` / `lamEqP` / `lamEqD` / `ibResD` / `primResD` / `dataResD` helpers, and
  `stepXL` dispatch.
- `OpLams`: `inOrder` constructors, `opStep_of_refines`, `opCheck_accepts`, and
  `stepO_accepts_root`.
- `Exact`: `exactCheck` acceptance for `letInline`, `tester`, `trueAssume`, `litIte`, `assumeAnd`,
  and `boolEquiv`, plus end-to-end `bodyRw` / `bodyRwF` theorems combining them inside lambda
  bodies.
-/

namespace Inox.Steps.AcceptsLam

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Closures
open Inox.LamBodies Inox.Steps.OpLams Inox.Steps.Exact Inox.Steps.Accepts
open Inox.Joined (capsOf refinedBy opsIn betaB)

/-! ## `ffragF` helpers -/

theorem ffragF_mono {cs : List Constructor} {ss : List ADTSort} {B B' : List Id}
    (hsub : ∀ f ∈ B, f ∈ B') :
    ∀ (n : Nat) (e : Expr), ffragF cs ss B n e = true → ffragF cs ss B' n e = true
  | 0, _, h => by simp [ffragF] at h
  | n + 1, e, h => by
    simp only [ffragF] at h ⊢
    split at h
    all_goals first
      | exact h
      | exact ffragF_mono hsub n _ h
      | (simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
         first
         | exact ⟨ffragF_mono hsub n _ h.1, ffragF_mono hsub n _ h.2⟩
         | exact ⟨⟨ffragF_mono hsub n _ h.1.1, ffragF_mono hsub n _ h.1.2⟩,
             ffragF_mono hsub n _ h.2⟩
         | exact ⟨⟨⟨ffragF_mono hsub n _ h.1.1.1, ffragF_mono hsub n _ h.1.1.2⟩,
             ffragF_mono hsub n _ h.1.2⟩, ffragF_mono hsub n _ h.2⟩
         | exact fun a ha => ffragF_mono hsub n a (h a ha)
         | exact fun p hp => by
             cases p with
             | ExprPair a b =>
               have hp' := (Bool.and_eq_true _ _).mp (h _ hp)
               exact (Bool.and_eq_true _ _).mpr
                 ⟨ffragF_mono hsub n a hp'.1, ffragF_mono hsub n b hp'.2⟩
         | exact ⟨fun p hp => by
             cases p with
             | ExprPair a b =>
               have hp' := (Bool.and_eq_true _ _).mp (h.1 _ hp)
               exact (Bool.and_eq_true _ _).mpr
                 ⟨ffragF_mono hsub n a hp'.1, ffragF_mono hsub n b hp'.2⟩,
             ffragF_mono hsub n _ h.2⟩
         | exact ⟨h.1, fun a ha => ffragF_mono hsub n a (h.2 a ha)⟩
         | exact ⟨List.contains_iff_mem.mpr (hsub _ (List.contains_iff_mem.mp h.1)),
             fun a ha => ffragF_mono hsub n a (h.2 a ha)⟩)

theorem ffragF_of_ffrag {cs : List Constructor} {ss : List ADTSort} {B : List Id}
    {n : Nat} {e : Expr} (h : ffrag cs ss n e = true) : ffragF cs ss B n e = true :=
  ffragF_mono (fun _ hm => False.elim (List.not_mem_nil hm)) n e h

theorem ffragF_depth_mono {cs : List Constructor} {ss : List ADTSort} {B : List Id} :
    ∀ {n m : Nat} {e : Expr}, n ≤ m → ffragF cs ss B n e = true → ffragF cs ss B m e = true
  | 0, _, _, _, h => by simp [ffragF] at h
  | _ + 1, 0, _, hle, _ => by omega
  | n + 1, m + 1, e, hle, h => by
    have ih : ∀ a, ffragF cs ss B n a = true → ffragF cs ss B m a = true :=
      fun a ha => ffragF_depth_mono (Nat.le_of_succ_le_succ hle) ha
    simp only [ffragF] at h ⊢
    split at h
    all_goals first
      | exact h
      | exact ih _ h
      | (simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
         first
         | exact ⟨ih _ h.1, ih _ h.2⟩
         | exact ⟨⟨ih _ h.1.1, ih _ h.1.2⟩, ih _ h.2⟩
         | exact ⟨⟨⟨ih _ h.1.1.1, ih _ h.1.1.2⟩, ih _ h.1.2⟩, ih _ h.2⟩
         | exact fun a ha => ih a (h a ha)
         | exact fun p hp => by
             cases p with
             | ExprPair a b =>
               have hp' := (Bool.and_eq_true _ _).mp (h _ hp)
               exact (Bool.and_eq_true _ _).mpr ⟨ih a hp'.1, ih b hp'.2⟩
         | exact ⟨fun p hp => by
             cases p with
             | ExprPair a b =>
               have hp' := (Bool.and_eq_true _ _).mp (h.1 _ hp)
               exact (Bool.and_eq_true _ _).mpr ⟨ih a hp'.1, ih b hp'.2⟩,
             ih _ h.2⟩
         | exact ⟨h.1, fun a ha => ih a (h.2 a ha)⟩)

theorem ffragF_lambda (cs : List Constructor) (ss : List ADTSort) (B : List Id) (n : Nat)
    (ps : List Param) (b : Expr) : ffragF cs ss B (n + 1) (.Lambda ps b) = true := rfl

theorem ffragF_call {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {f : Id} {tps : List Ty} {es : List Expr} (hf : f ∈ B)
    (hes : ∀ e ∈ es, ffragF cs ss B n e = true) :
    ffragF cs ss B (n + 1) (.FunctionInvocation f tps es) = true := by
  simpa [ffragF, hf] using hes

theorem ffragF_let {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {x : Id} {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.Let x a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_if {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {c a b : Expr} (hc : ffragF cs ss B n c = true) (ha : ffragF cs ss B n a = true)
    (hb : ffragF cs ss B n b = true) : ffragF cs ss B (n + 1) (.IfExpr c a b) = true := by
  simp [ffragF, hc, ha, hb]

theorem ffragF_assume {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {p a : Expr} (hp : ffragF cs ss B n p = true) (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.Assume p a) = true := by
  simp [ffragF, hp, ha]

theorem ffragF_div {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.Division a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_rem {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.Remainder a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_mod {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.Modulo a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_fp_add {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {rm a b : Expr} (hr : ffragF cs ss B n rm = true) (ha : ffragF cs ss B n a = true)
    (hb : ffragF cs ss B n b = true) : ffragF cs ss B (n + 1) (.FPAdd rm a b) = true := by
  simp [ffragF, hr, ha, hb]

theorem ffragF_fp_sub {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {rm a b : Expr} (hr : ffragF cs ss B n rm = true) (ha : ffragF cs ss B n a = true)
    (hb : ffragF cs ss B n b = true) : ffragF cs ss B (n + 1) (.FPSub rm a b) = true := by
  simp [ffragF, hr, ha, hb]

theorem ffragF_fp_mul {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {rm a b : Expr} (hr : ffragF cs ss B n rm = true) (ha : ffragF cs ss B n a = true)
    (hb : ffragF cs ss B n b = true) : ffragF cs ss B (n + 1) (.FPMul rm a b) = true := by
  simp [ffragF, hr, ha, hb]

theorem ffragF_fp_div {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {rm a b : Expr} (hr : ffragF cs ss B n rm = true) (ha : ffragF cs ss B n a = true)
    (hb : ffragF cs ss B n b = true) : ffragF cs ss B (n + 1) (.FPDiv rm a b) = true := by
  simp [ffragF, hr, ha, hb]

theorem ffragF_fp_fma {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {rm e1 e2 e3 : Expr} (hr : ffragF cs ss B n rm = true) (h1 : ffragF cs ss B n e1 = true)
    (h2 : ffragF cs ss B n e2 = true) (h3 : ffragF cs ss B n e3 = true) :
    ffragF cs ss B (n + 1) (.FPFMA rm e1 e2 e3) = true := by
  simp [ffragF, hr, h1, h2, h3]

theorem ffragF_finite_bag {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {ps : List ExprPair} {base : Ty}
    (hps : ∀ p ∈ ps, match p with
      | .ExprPair a b => ffragF cs ss B n a = true ∧ ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.FiniteBag ps base) = true := by
  simp only [ffragF, List.all_eq_true]
  intro p hp; cases p; exact (Bool.and_eq_true _ _).mpr (hps _ hp)

theorem ffragF_bag_add {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.BagAdd a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_multiplicity_in_bag {cs : List Constructor} {ss : List ADTSort} {B : List Id}
    {n : Nat} {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.MultiplicityInBag a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_bag_union {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.BagUnion a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_bag_intersection {cs : List Constructor} {ss : List ADTSort} {B : List Id}
    {n : Nat} {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.BagIntersection a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_bag_difference {cs : List Constructor} {ss : List ADTSort} {B : List Id}
    {n : Nat} {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.BagDifference a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_finite_map {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {ps : List ExprPair} {d : Expr} {kt vt : Ty}
    (hps : ∀ p ∈ ps, match p with
      | .ExprPair a b => ffragF cs ss B n a = true ∧ ffragF cs ss B n b = true)
    (hd : ffragF cs ss B n d = true) :
    ffragF cs ss B (n + 1) (.FiniteMap ps d kt vt) = true := by
  simp only [ffragF, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun p hp => by cases p; exact (Bool.and_eq_true _ _).mpr (hps _ hp), hd⟩

theorem ffragF_map_apply {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.MapApply a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_map_updated {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {m k v : Expr} (hm : ffragF cs ss B n m = true) (hk : ffragF cs ss B n k = true)
    (hv : ffragF cs ss B n v = true) : ffragF cs ss B (n + 1) (.MapUpdated m k v) = true := by
  simp [ffragF, hm, hk, hv]

theorem ffragF_map_merge {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {mask m1 m2 : Expr} (hmask : ffragF cs ss B n mask = true)
    (h1 : ffragF cs ss B n m1 = true) (h2 : ffragF cs ss B n m2 = true) :
    ffragF cs ss B (n + 1) (.MapMerge mask m1 m2) = true := by
  simp [ffragF, hmask, h1, h2]

theorem ffragF_fp_equals {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.FPEquals a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_fp_uminus {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a : Expr} (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPUMinus a) = true := by
  simp [ffragF, ha]

theorem ffragF_fp_abs {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a : Expr} (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPAbs a) = true := by
  simp [ffragF, ha]

theorem ffragF_fp_max {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.FPMax a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_fp_min {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.FPMin a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_fp_round {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {rm a : Expr} (hr : ffragF cs ss B n rm = true) (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPRound rm a) = true := by
  simp [ffragF, hr, ha]

theorem ffragF_sqrt {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {rm a : Expr} (hr : ffragF cs ss B n rm = true) (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.Sqrt rm a) = true := by
  simp [ffragF, hr, ha]

theorem ffragF_fp_cast {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {e s : Int} {rm a : Expr} (hr : ffragF cs ss B n rm = true)
    (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPCast e s rm a) = true := by
  simp [ffragF, hr, ha]

theorem ffragF_fp_to_bv {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {w : Int} {sg : Bool} {rm a : Expr} (hr : ffragF cs ss B n rm = true)
    (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPToBV w sg rm a) = true := by
  simp [ffragF, hr, ha]

theorem ffragF_fp_from_binary {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {e s : Int} {a : Expr} (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPFromBinary e s a) = true := by
  simp [ffragF, ha]

theorem ffragF_fp_to_real {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a : Expr} (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPToReal a) = true := by
  simp [ffragF, ha]

theorem ffragF_fp_lt {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.FPLessThan a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_fp_gt {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.FPGreaterThan a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_fp_le {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.FPLessEquals a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_fp_ge {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.FPGreaterEquals a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_fp_is_zero {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a : Expr} (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPIsZero a) = true := by
  simp [ffragF, ha]

theorem ffragF_fp_is_infinite {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a : Expr} (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPIsInfinite a) = true := by
  simp [ffragF, ha]

theorem ffragF_fp_is_nan {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a : Expr} (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPIsNaN a) = true := by
  simp [ffragF, ha]

theorem ffragF_fp_is_negative {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a : Expr} (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPIsNegative a) = true := by
  simp [ffragF, ha]

theorem ffragF_fp_is_positive {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a : Expr} (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPIsPositive a) = true := by
  simp [ffragF, ha]

theorem ffragF_fp_is_normal {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a : Expr} (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPIsNormal a) = true := by
  simp [ffragF, ha]

theorem ffragF_fp_is_subnormal {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a : Expr} (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.FPIsSubnormal a) = true := by
  simp [ffragF, ha]

/-! ## `ibResD` and `lamEq` acceptance -/

theorem ibResD_var {n : Nat} {xs : List Id} {x : Id} (hx : x ∈ xs) :
    ibResD (n + 1) xs (.Variable x) = true := by
  simp [ibResD, hx]

theorem ibResD_if {n : Nat} {xs : List Id} {c a b : Expr}
    (ha : ibResD n xs a = true) (hb : ibResD n xs b = true) :
    ibResD (n + 1) xs (.IfExpr c a b) = true := by
  simp [ibResD, ha, hb]

theorem ibResD_assume {n : Nat} {xs : List Id} {p a : Expr} (ha : ibResD n xs a = true) :
    ibResD (n + 1) xs (.Assume p a) = true := by
  simp [ibResD, ha]

theorem ibResD_let {n : Nat} {xs : List Id} {x : Id} {v b : Expr}
    (hv : ibResD n xs v = true) (hb : ibResD n (x :: xs) b = true) :
    ibResD (n + 1) xs (.Let x v b) = true := by
  simp [ibResD, hv, hb]

theorem ibResD_plus {n : Nat} {xs : List Id} {a b : Expr}
    (ha : ibResD n xs a = true) (hb : ibResD n xs b = true) :
    ibResD (n + 1) xs (.Plus a b) = true := by
  simp [ibResD, ha, hb]

theorem ibResD_minus {n : Nat} {xs : List Id} {a b : Expr}
    (ha : ibResD n xs a = true) (hb : ibResD n xs b = true) :
    ibResD (n + 1) xs (.Minus a b) = true := by
  simp [ibResD, ha, hb]

theorem ibResD_times {n : Nat} {xs : List Id} {a b : Expr}
    (ha : ibResD n xs a = true) (hb : ibResD n xs b = true) :
    ibResD (n + 1) xs (.Times a b) = true := by
  simp [ibResD, ha, hb]

theorem ibResD_div {n : Nat} {xs : List Id} {a b : Expr}
    (ha : ibResD n xs a = true) (hb : ibResD n xs b = true) :
    ibResD (n + 1) xs (.Division a b) = true := by
  simp [ibResD, ha, hb]

theorem lamEq_of {ps ps' : List Param} {b b' : Expr}
    (hR : Inox.Steps.RenameLam.lamRenS [] ps b ps' b' = true)
    (hT : ∀ T ∈ param_types ps, ibT T = true)
    (hb : ibResD 100 (param_ids ps) b = true) :
    lamEq ps b ps' b' = true := by
  simp [lamEq, hR, List.all_eq_true.mpr hT, ibRes, hb]

/-! ## `primResD`, `lamEqP`, `dataResD`, and `lamEqD` acceptance -/

theorem primResD_var {n : Nat} {xs : List Id} {x : Id} (hx : x ∈ xs) :
    primResD (n + 1) xs (.Variable x) = true := by
  simp [primResD, hx]

theorem primResD_if {n : Nat} {xs : List Id} {c a b : Expr}
    (ha : primResD n xs a = true) (hb : primResD n xs b = true) :
    primResD (n + 1) xs (.IfExpr c a b) = true := by
  simp [primResD, ha, hb]

theorem primResD_assume {n : Nat} {xs : List Id} {p a : Expr} (ha : primResD n xs a = true) :
    primResD (n + 1) xs (.Assume p a) = true := by
  simp [primResD, ha]

theorem primResD_let {n : Nat} {xs : List Id} {x : Id} {v b : Expr}
    (hv : primResD n xs v = true) (hb : primResD n (x :: xs) b = true) :
    primResD (n + 1) xs (.Let x v b) = true := by
  simp [primResD, hv, hb]

theorem lamEqP_of {ps ps' : List Param} {b b' : Expr}
    (hR : Inox.Steps.RenameLam.lamRenS [] ps b ps' b' = true)
    (hT : ∀ T ∈ param_types ps, primT T = true)
    (hb : primResD 100 (param_ids ps) b = true) :
    lamEqP ps b ps' b' = true := by
  simp [lamEqP, hR, List.all_eq_true.mpr hT, hb]

theorem dataResD_var {cs : List Constructor} {ss : List ADTSort} {n : Nat} {pvs dvs : List Id}
    {x : Id} (hx : x ∈ dvs) : dataResD cs ss (n + 1) pvs dvs (.Variable x) = true := by
  simp [dataResD, hx]

theorem dataResD_tuple {cs : List Constructor} {ss : List ADTSort} {n : Nat} {pvs dvs : List Id}
    {es : List Expr} (h : ∀ e ∈ es, dataResD cs ss n pvs dvs e = true) :
    dataResD cs ss (n + 1) pvs dvs (.Tuple es) = true := by
  simp [dataResD, List.all_eq_true.mpr h]

theorem dataResD_finite_set {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {pvs dvs : List Id} {es : List Expr} {base : Ty}
    (h : ∀ e ∈ es, dataResD cs ss n pvs dvs e = true) :
    dataResD cs ss (n + 1) pvs dvs (.FiniteSet es base) = true := by
  simp [dataResD, List.all_eq_true.mpr h]

theorem dataResD_tuple_select {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {pvs dvs : List Id} {t : Expr} {i : Int} (ht : dataResD cs ss n pvs dvs t = true) :
    dataResD cs ss (n + 1) pvs dvs (.TupleSelect t i) = true := by
  simp [dataResD, ht]

theorem dataResD_adt_selector {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {pvs dvs : List Id} {t : Expr} {sel : Id} (ht : dataResD cs ss n pvs dvs t = true) :
    dataResD cs ss (n + 1) pvs dvs (.ADTSelector t sel) = true := by
  simp [dataResD, ht]

theorem dataResD_map_apply {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {pvs dvs : List Id} {t k : Expr} (ht : dataResD cs ss n pvs dvs t = true) :
    dataResD cs ss (n + 1) pvs dvs (.MapApply t k) = true := by
  simp [dataResD, ht]

theorem dataResD_adt {cs : List Constructor} {ss : List ADTSort} {n : Nat} {pvs dvs : List Id}
    {c : Id} {tps : List Ty} {es : List Expr} (hc : noEqCtor cs ss c = true)
    (hes : ∀ e ∈ es, dataResD cs ss n pvs dvs e = true) :
    dataResD cs ss (n + 1) pvs dvs (.ADT c tps es) = true := by
  simp [dataResD, hc, List.all_eq_true.mpr hes]

theorem dataResD_finite_bag {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {pvs dvs : List Id} {ps : List ExprPair} {base : Ty}
    (hps : ∀ p ∈ ps, match p with | .ExprPair k _ => primResD n pvs k = true) :
    dataResD cs ss (n + 1) pvs dvs (.FiniteBag ps base) = true := by
  simp only [dataResD, List.all_eq_true]
  intro p hp; cases p; exact hps _ hp

theorem dataResD_bag_add {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {pvs dvs : List Id} {b e : Expr} (hb : primBagD n pvs b = true)
    (he : primResD n pvs e = true) :
    dataResD cs ss (n + 1) pvs dvs (.BagAdd b e) = true := by
  simp [dataResD, hb, he]

theorem dataResD_finite_map {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {pvs dvs : List Id} {ps : List ExprPair} {d : Expr} {kt vt : Ty}
    (hd : primResD n pvs d = true)
    (hps : ∀ p ∈ ps, match p with
      | .ExprPair k v => primResD n pvs k = true ∧ primResD n pvs v = true) :
    dataResD cs ss (n + 1) pvs dvs (.FiniteMap ps d kt vt) = true := by
  simp only [dataResD, Bool.and_eq_true, List.all_eq_true]
  exact ⟨hd, fun p hp => by cases p; exact (Bool.and_eq_true _ _).mpr (hps _ hp)⟩

theorem dataResD_map_updated {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {pvs dvs : List Id} {m k v : Expr} (hm : primMapD n pvs m = true)
    (hk : primResD n pvs k = true) (hv : primResD n pvs v = true) :
    dataResD cs ss (n + 1) pvs dvs (.MapUpdated m k v) = true := by
  simp [dataResD, hm, hk, hv]

theorem dataResD_map_merge {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {pvs dvs : List Id} {mask m1 m2 : Expr} (hmask : primSetD n pvs mask = true)
    (h1 : primMapD n pvs m1 = true) (h2 : primMapD n pvs m2 = true) :
    dataResD cs ss (n + 1) pvs dvs (.MapMerge mask m1 m2) = true := by
  simp [dataResD, hmask, h1, h2]

theorem dataResD_if {cs : List Constructor} {ss : List ADTSort} {n : Nat} {pvs dvs : List Id}
    {c a b : Expr} (ha : dataResD cs ss n pvs dvs a = true)
    (hb : dataResD cs ss n pvs dvs b = true) :
    dataResD cs ss (n + 1) pvs dvs (.IfExpr c a b) = true := by
  simp [dataResD, ha, hb]

theorem dataResD_assume {cs : List Constructor} {ss : List ADTSort} {n : Nat} {pvs dvs : List Id}
    {p a : Expr} (ha : dataResD cs ss n pvs dvs a = true) :
    dataResD cs ss (n + 1) pvs dvs (.Assume p a) = true := by
  simp [dataResD, ha]

theorem dataResD_let {cs : List Constructor} {ss : List ADTSort} {n : Nat} {pvs dvs : List Id}
    {x : Id} {v b : Expr} (hpv : primResD n pvs v = true) (hdv : dataResD cs ss n pvs dvs v = true)
    (hb : dataResD cs ss n (x :: pvs) (x :: dvs) b = true) :
    dataResD cs ss (n + 1) pvs dvs (.Let x v b) = true := by
  simp [dataResD, hpv, hdv, hb]

theorem lamEqD_of {cs : List Constructor} {ss : List ADTSort} {ps ps' : List Param} {b b' : Expr}
    (hR : Inox.Steps.RenameLam.lamRenS [] ps b ps' b' = true)
    (hnd : nodupIds (param_ids ps) = true)
    (hT : ∀ T ∈ param_types ps, dataParamT cs ss T = true)
    (hb : dataResD cs ss 100
      ((ps.filter fun | .Param _ T => primT T).map fun | .Param x _ => x)
      ((ps.filter fun | .Param _ T => plainDataT cs ss T).map fun | .Param x _ => x) b = true) :
    lamEqD cs ss ps b ps' b' = true := by
  have heq : ∀ (f g : Param → Bool) (m₁ m₂ : Param → Id),
      (∀ p, f p = g p) → (∀ p, m₁ p = m₂ p) →
      (ps.filter f).map m₁ = (ps.filter g).map m₂ := fun _ _ _ _ hf hm => by
    rw [funext hf, funext hm]
  have hdata : ∀ (f g : Param → Bool) (m₁ m₂ : Param → Id)
      (f' g' : Param → Bool) (m₁' m₂' : Param → Id),
      (∀ p, f p = g p) → (∀ p, m₁ p = m₂ p) →
      (∀ p, f' p = g' p) → (∀ p, m₁' p = m₂' p) →
      dataResD cs ss 100 ((ps.filter f).map m₁) ((ps.filter f').map m₁') b =
      dataResD cs ss 100 ((ps.filter g).map m₂) ((ps.filter g').map m₂') b :=
    fun _ _ _ _ _ _ _ _ hf hm hf' hm' => by
      rw [heq _ _ _ _ hf hm, heq _ _ _ _ hf' hm']
  simp only [lamEqD, hR, hnd, List.all_eq_true.mpr hT, Bool.true_and]
  exact (hdata _ _ _ _ _ _ _ _
    (fun p => by cases p; rfl) (fun p => by cases p; rfl)
    (fun p => by cases p; rfl) (fun p => by cases p; rfl)).trans hb

/-! ## `bodyStep`, `bodyRw`, `bodyRwF`, `stepL`, `stepLF`, and `stepXL` acceptance -/

theorem bodyStep_of_exact {cs : List Constructor} {ss : List ADTSort} {s : Step}
    {Fs : List Fact} {t : Expr} (h : exactCheck cs Fs t s.result = true) :
    bodyStep cs ss s Fs t = some s.result := by
  simp [bodyStep, h]

theorem bodyStep_of_rev {cs : List Constructor} {ss : List ADTSort} {s : Step}
    {Fs : List Fact} {t : Expr}
    (h : ruleCheck cs ss s.rule Fs t s.result = true ∨
      Inox.Steps.stepCheck s.rule Fs t s.result = true)
    (hrev : revCheck cs ss s.rule Fs t s.result = true) :
    bodyStep cs ss s Fs t = some s.result := by
  unfold bodyStep
  split
  · rfl
  · rcases h with h | h <;> simp [h, hrev]

/-- Conditions ensuring `b` and `b'` are well-scoped and closed over their captured variables. -/
def BodyScoped (ps : List Param) (b b' : Expr) : Prop :=
  Inox.Scoped.inScope (param_ids ps ++ capsOf ps b) b = true ∧
  Inox.Scoped.inScope (param_ids ps ++ capsOf ps b') b' = true ∧
  (∀ x ∈ capsOf ps b, occurs_free x (.Lambda ps b) = true) ∧
  (∀ x ∈ capsOf ps b', occurs_free x (.Lambda ps b') = true)

theorem bodyRw_root {cs : List Constructor} {ss : List ADTSort} {s : Step}
    {ps : List Param} {Fs : List Fact} {b : Expr}
    (hs : bodyStep cs ss s (lamFacts cs ss ps b Fs) b = some s.result)
    (hf : ffrag cs ss 1000 b = true) (hf' : ffrag cs ss 1000 s.result = true)
    (hS : BodyScoped ps b s.result) :
    bodyRw cs ss s ps Fs [] b = some s.result := by
  obtain ⟨hsc, hsc', ho, ho'⟩ := hS
  simp [bodyRw, rewriteAt, hs, hf, hf', hsc, hsc', List.all_eq_true.mpr ho,
    List.all_eq_true.mpr ho']

theorem bodyRwF_root {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef} {s : Step}
    {ps : List Param} {Fs : List Fact} {b : Expr}
    (hs : bodyStep cs ss s (lamFacts cs ss ps b Fs) b = some s.result)
    (hf : ffragF cs ss (ffragFns fns cs ss) 1000 b = true)
    (hf' : ffragF cs ss (ffragFns fns cs ss) 1000 s.result = true)
    (hS : BodyScoped ps b s.result) :
    bodyRwF cs ss fns s ps Fs [] b = some s.result := by
  obtain ⟨hsc, hsc', ho, ho'⟩ := hS
  simp [bodyRwF, rewriteAt, hs, hf, hf', hsc, hsc', List.all_eq_true.mpr ho,
    List.all_eq_true.mpr ho']

theorem bodyRw_exact {cs : List Constructor} {ss : List ADTSort} {s : Step}
    {ps : List Param} {Fs : List Fact} {b : Expr}
    (he : exactCheck cs (lamFacts cs ss ps b Fs) b s.result = true)
    (hf : ffrag cs ss 1000 b = true) (hf' : ffrag cs ss 1000 s.result = true)
    (hS : BodyScoped ps b s.result) :
    bodyRw cs ss s ps Fs [] b = some s.result :=
  bodyRw_root (bodyStep_of_exact he) hf hf' hS

theorem bodyRwF_exact {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef} {s : Step}
    {ps : List Param} {Fs : List Fact} {b : Expr}
    (he : exactCheck cs (lamFacts cs ss ps b Fs) b s.result = true)
    (hf : ffragF cs ss (ffragFns fns cs ss) 1000 b = true)
    (hf' : ffragF cs ss (ffragFns fns cs ss) 1000 s.result = true)
    (hS : BodyScoped ps b s.result) :
    bodyRwF cs ss fns s ps Fs [] b = some s.result :=
  bodyRwF_root (bodyStep_of_exact he) hf hf' hS

theorem bodyRw_rev {cs : List Constructor} {ss : List ADTSort} {s : Step}
    {ps : List Param} {Fs : List Fact} {b : Expr}
    (hr : ruleCheck cs ss s.rule (lamFacts cs ss ps b Fs) b s.result = true ∨
      Inox.Steps.stepCheck s.rule (lamFacts cs ss ps b Fs) b s.result = true)
    (hrev : revCheck cs ss s.rule (lamFacts cs ss ps b Fs) b s.result = true)
    (hf : ffrag cs ss 1000 b = true) (hf' : ffrag cs ss 1000 s.result = true)
    (hS : BodyScoped ps b s.result) :
    bodyRw cs ss s ps Fs [] b = some s.result :=
  bodyRw_root (bodyStep_of_rev hr hrev) hf hf' hS

theorem bodyRwF_rev {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef} {s : Step}
    {ps : List Param} {Fs : List Fact} {b : Expr}
    (hr : ruleCheck cs ss s.rule (lamFacts cs ss ps b Fs) b s.result = true ∨
      Inox.Steps.stepCheck s.rule (lamFacts cs ss ps b Fs) b s.result = true)
    (hrev : revCheck cs ss s.rule (lamFacts cs ss ps b Fs) b s.result = true)
    (hf : ffragF cs ss (ffragFns fns cs ss) 1000 b = true)
    (hf' : ffragF cs ss (ffragFns fns cs ss) 1000 s.result = true)
    (hS : BodyScoped ps b s.result) :
    bodyRwF cs ss fns s ps Fs [] b = some s.result :=
  bodyRwF_root (bodyStep_of_rev hr hrev) hf hf' hS

theorem stepL_lamEq (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {ps ps' : List Param} {b b' : Expr} (h : lamEq ps b ps' b' = true) :
    stepL cs ss true ⟨"evaluate", [], .BooleanLiteral true⟩ Fs []
      (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) = some (.BooleanLiteral true) := by
  simp [stepL, LamBodies.isTrue, h]

theorem stepLF_lamEq (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef)
    (Fs : List Fact) {ps ps' : List Param} {b b' : Expr} (h : lamEq ps b ps' b' = true) :
    stepLF cs ss fns true ⟨"evaluate", [], .BooleanLiteral true⟩ Fs []
      (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) = some (.BooleanLiteral true) := by
  simp [stepLF, LamBodies.isTrue, h]

theorem stepL_lamEqP (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {ps ps' : List Param} {b b' : Expr} (h : lamEqP ps b ps' b' = true) :
    stepL cs ss true ⟨"evaluate", [], .BooleanLiteral true⟩ Fs []
      (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) = some (.BooleanLiteral true) := by
  simp [stepL, LamBodies.isTrue, h]

theorem stepLF_lamEqP (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef)
    (Fs : List Fact) {ps ps' : List Param} {b b' : Expr} (h : lamEqP ps b ps' b' = true) :
    stepLF cs ss fns true ⟨"evaluate", [], .BooleanLiteral true⟩ Fs []
      (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) = some (.BooleanLiteral true) := by
  simp [stepLF, LamBodies.isTrue, h]

theorem stepL_lamEqD (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {ps ps' : List Param} {b b' : Expr} (h : lamEqD cs ss ps b ps' b' = true) :
    stepL cs ss true ⟨"evaluate", [], .BooleanLiteral true⟩ Fs []
      (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) = some (.BooleanLiteral true) := by
  simp [stepL, LamBodies.isTrue, h]

theorem stepLF_lamEqD (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef)
    (Fs : List Fact) {ps ps' : List Param} {b b' : Expr} (h : lamEqD cs ss ps b ps' b' = true) :
    stepLF cs ss fns true ⟨"evaluate", [], .BooleanLiteral true⟩ Fs []
      (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) = some (.BooleanLiteral true) := by
  simp [stepLF, LamBodies.isTrue, h]

theorem stepL_body_left {cs : List Constructor} {ss : List ADTSort} {fe : Bool} {s : Step}
    {Fs : List Fact} {p : List Nat} {ps : List Param} {b b' c : Expr}
    (h : bodyRw cs ss s ps Fs p b = some b') :
    stepL cs ss fe s Fs (1 :: 2 :: p) (.ExtEquals (.Lambda ps b) c) =
      some (.ExtEquals (.Lambda ps b') c) := by
  simp [stepL, h]

theorem stepL_body_right {cs : List Constructor} {ss : List ADTSort} {fe : Bool} {s : Step}
    {Fs : List Fact} {p : List Nat} {ps : List Param} {b b' c : Expr}
    (h : bodyRw cs ss s ps Fs p b = some b') :
    stepL cs ss fe s Fs (2 :: 2 :: p) (.ExtEquals c (.Lambda ps b)) =
      some (.ExtEquals c (.Lambda ps b')) := by
  simp [stepL, h]

theorem stepLF_body_left {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {ps : List Param} {b b' c : Expr}
    (h : bodyRwF cs ss fns s ps Fs p b = some b') :
    stepLF cs ss fns fe s Fs (1 :: 2 :: p) (.ExtEquals (.Lambda ps b) c) =
      some (.ExtEquals (.Lambda ps b') c) := by
  simp [stepLF, h]

theorem stepLF_body_right {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {ps : List Param} {b b' c : Expr}
    (h : bodyRwF cs ss fns s ps Fs p b = some b') :
    stepLF cs ss fns fe s Fs (2 :: 2 :: p) (.ExtEquals c (.Lambda ps b)) =
      some (.ExtEquals c (.Lambda ps b')) := by
  simp [stepLF, h]

theorem stepLF_prop_not {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {a a' : Expr}
    (h : stepLF cs ss fns fe s Fs p a = some a') :
    stepLF cs ss fns fe s Fs (1 :: p) (.PropNot a) = some (.PropNot a') := by
  simp [stepLF, h]

theorem stepLF_prop_implies_left {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {a a' b : Expr}
    (h : stepLF cs ss fns fe s Fs p a = some a') :
    stepLF cs ss fns fe s Fs (1 :: p) (.PropImplies a b) = some (.PropImplies a' b) := by
  simp [stepLF, h]

theorem stepLF_prop_implies_right {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {a b b' : Expr}
    (h : stepLF cs ss fns fe s Fs p b = some b') :
    stepLF cs ss fns fe s Fs (2 :: p) (.PropImplies a b) = some (.PropImplies a b') := by
  simp [stepLF, h]

theorem stepLF_prop_equals_left {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {a a' b : Expr}
    (h : stepLF cs ss fns fe s Fs p a = some a') :
    stepLF cs ss fns fe s Fs (1 :: p) (.PropEquals a b) = some (.PropEquals a' b) := by
  simp [stepLF, h]

theorem stepLF_prop_equals_right {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {a b b' : Expr}
    (h : stepLF cs ss fns fe s Fs p b = some b') :
    stepLF cs ss fns fe s Fs (2 :: p) (.PropEquals a b) = some (.PropEquals a b') := by
  simp [stepLF, h]

theorem stepLF_prop_if_cond {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {c c' a b : Expr}
    (h : stepLF cs ss fns fe s Fs p c = some c') :
    stepLF cs ss fns fe s Fs (1 :: p) (.PropIf c a b) = some (.PropIf c' a b) := by
  simp [stepLF, h]

theorem stepLF_prop_if_then {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {c a a' b : Expr}
    (h : stepLF cs ss fns fe s Fs p a = some a') :
    stepLF cs ss fns fe s Fs (2 :: p) (.PropIf c a b) = some (.PropIf c a' b) := by
  simp [stepLF, h]

theorem stepLF_prop_if_else {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {c a b b' : Expr}
    (h : stepLF cs ss fns fe s Fs p b = some b') :
    stepLF cs ss fns fe s Fs (3 :: p) (.PropIf c a b) = some (.PropIf c a b') := by
  simp [stepLF, h]

theorem stepXL_of_stepLF {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {Fs : List Fact} {e e' : Expr} {s0 : Step}
    (hX : stepX cs ss fns fe Fs e s0 = none)
    (hL : stepLF cs ss fns fe s0 Fs s0.pos e = some e') :
    stepXL cs ss fns fe Fs e s0 = some e' := by
  simp [stepXL, hX, hL]

theorem stepXL_of_stepO {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {Fs : List Fact} {e e' : Expr} {s0 : Step}
    (hX : stepX cs ss fns fe Fs e s0 = none)
    (hL : stepLF cs ss fns fe s0 Fs s0.pos e = none)
    (hC : Inox.PropContext.stepC cs ss fns fe Fs e s0 = none)
    (hO : stepO cs ss fe s0 s0.pos e = some e') :
    stepXL cs ss fns fe Fs e s0 = some e' := by
  simp [stepXL, hX, hL, hC, hO]

/-! ## `OpLams` converse acceptance -/

theorem inOrder_nil (cs : List Constructor) (nc : Id → Bool) (B ids : List Id) :
    inOrder cs nc B ids [] = true := rfl

theorem inOrder_cons_param {cs : List Constructor} {nc : Id → Bool} {B ids : List Id}
    {z : Expr × Expr} {zs : List (Expr × Expr)}
    (hp : isParam ids z.2 = true) (hzs : inOrder cs nc B ids zs = true) :
    inOrder cs nc B ids (z :: zs) = true := by
  simp [inOrder, hp, hzs]

theorem inOrder_cons_noStuck {cs : List Constructor} {nc : Id → Bool} {B ids : List Id}
    {z : Expr × Expr} {zs : List (Expr × Expr)}
    (hns : noStuck [] cs nc B 100 z.1 = true) (hzs : inOrder cs nc B ids zs = true) :
    inOrder cs nc B ids (z :: zs) = true := by
  simp [inOrder, hns, hzs]

theorem inOrder_cons_tail {cs : List Constructor} {nc : Id → Bool} {B ids : List Id}
    {z : Expr × Expr} {zs : List (Expr × Expr)}
    (ht : ∀ w ∈ zs, isParam ids w.2 = false) (hzs : inOrder cs nc B ids zs = true) :
    inOrder cs nc B ids (z :: zs) = true := by
  have hall : zs.all (fun w => !isParam ids w.2) = true :=
    List.all_eq_true.mpr fun w hw => by rw [ht w hw]; rfl
  simp [inOrder, hall, hzs]

theorem opStep_of_refines {cs : List Constructor} {nc : Id → Bool} {B : List Id} {u u' : Expr}
    (hb : betaB u u' = true) (hs : stuckB cs nc B u u' = true) :
    opStep cs nc [.refines u u'] B u = some u' := by
  simp [opStep, refinedBy, exprEq_self, hb, hs]

theorem opCheck_accepts {cs : List Constructor} {ss : List ADTSort} {fe : Bool}
    {ps : List Param} {b b' u u' : Expr} {p : List Nat}
    (hne : noEq ss = true) (hmem : (p, u') ∈ opsIn 1000 b')
    (hlk : (opsIn 1000 b).lookup p = some u) (hb : betaB u u' = true)
    (hat : opAt cs (noInvCtor cs ss) fe u u' (param_ids ps) p b = some b') :
    opCheck cs ss fe (.Forall ps b) (.Forall ps b') = true := by
  simp only [opCheck, hne, Bool.true_and, List.any_eq_true]
  exact ⟨(p, u'), hmem, by simp [hlk, hb, hat, exprEq_self]⟩

theorem stepO_accepts_root {cs : List Constructor} {ss : List ADTSort} {fe : Bool} {t t' : Expr}
    (h : opCheck cs ss fe t t' = true) :
    stepO cs ss fe ⟨"operation", [], t'⟩ [] t = some t' := by
  simp [stepO, rewriteT, rewriteH, h]

/-! ## `Exact` converse acceptance -/

theorem exactCheck_letInline {cs : List Constructor} {Fs : List Fact} {x : Id} {v b b' : Expr}
    (hk : (kindOf cs Fs 1000 v).isSome = true) (hs : subst x v 1000 b = some b') :
    exactCheck cs Fs (.Let x v b) b' = true := by
  simp [exactCheck, letInline, hk, hs, exprEq_self]

theorem exactCheck_tester {cs : List Constructor} {Fs : List Fact} {a : Expr} {c : Id} {b : Bool}
    (h : tester cs Fs (.IsConstructor a c) (.BooleanLiteral b) = true) :
    exactCheck cs Fs (.IsConstructor a c) (.BooleanLiteral b) = true := by
  simp [exactCheck, h]

theorem exactCheck_trueAssume (cs : List Constructor) (Fs : List Fact) (b : Expr) :
    exactCheck cs Fs (.Assume (.BooleanLiteral true) b) b = true := by
  simp [exactCheck, Inox.Steps.Logic.trueAssume, exprEq_self]

theorem exactCheck_litIte_true (cs : List Constructor) (Fs : List Fact) (a b : Expr) :
    exactCheck cs Fs (.IfExpr (.BooleanLiteral true) a b) a = true := by
  simp [exactCheck, Inox.Steps.Logic.litIte, exprEq_self]

theorem exactCheck_litIte_false (cs : List Constructor) (Fs : List Fact) (a b : Expr) :
    exactCheck cs Fs (.IfExpr (.BooleanLiteral false) a b) b = true := by
  simp [exactCheck, Inox.Steps.Logic.litIte, exprEq_self]

theorem conjuncts_not_and {n : Nat} {e : Expr} (h : ∀ es, e ≠ .And es) :
    conjuncts n e = [e] := by
  cases n with
  | zero => rfl
  | succ n => cases e <;> first | rfl | exact absurd rfl (h _)

theorem exactCheck_assumeAnd (cs : List Constructor) (Fs : List Fact) {p q : Expr} (b : Expr)
    (hp : ∀ es, p ≠ .And es) (hq : ∀ es, q ≠ .And es) :
    exactCheck cs Fs (.Assume p (.Assume q b)) (.Assume (.And [p, q]) b) = true := by
  have haz : ∀ es : List Expr, (es.zip es).all (fun (x, y) => exprEq 1000 x y) = true := by
    intro es
    induction es with
    | nil => rfl
    | cons x xs ih => simp [exprEq_self, ih]
  have h1 : assumed (.Assume p (.Assume q b)) = (p :: q :: (assumed b).1, (assumed b).2) := by
    simp [assumed, conjuncts_not_and hp, conjuncts_not_and hq]
  have h2 : assumed (.Assume (.And [p, q]) b) = (p :: q :: (assumed b).1, (assumed b).2) := by
    simp [assumed, conjuncts, conjuncts_not_and hp, conjuncts_not_and hq]
  simp only [exactCheck, assumeAnd, h1, h2, exprEq_self, beq_self_eq_true, haz, Bool.and_self,
    Bool.true_or, Bool.or_true]

theorem exactCheck_boolEquiv {cs : List Constructor} {Fs : List Fact} {t t' : Expr}
    (ht : boolVal cs Fs 1000 t = true) (ht' : boolVal cs Fs 1000 t' = true)
    (he : equivCheck (Fs.filterMap Fact.expr?) (.Not (.Not t)) (.Not (.Not t')) = true) :
    exactCheck cs Fs t t' = true := by
  simp [exactCheck, boolEquiv, ht, ht', he]

/-! ## Combining `Exact` inside lambda bodies -/

theorem bodyRw_letInline {cs : List Constructor} {ss : List ADTSort} {pos : List Nat}
    {ps : List Param} {Fs : List Fact} {x : Id} {v b b' : Expr}
    (hk : (kindOf cs (lamFacts cs ss ps (.Let x v b) Fs) 1000 v).isSome = true)
    (hs : subst x v 1000 b = some b')
    (hf : ffrag cs ss 1000 (.Let x v b) = true) (hf' : ffrag cs ss 1000 b' = true)
    (hS : BodyScoped ps (.Let x v b) b') :
    bodyRw cs ss ⟨"logic", pos, b'⟩ ps Fs [] (.Let x v b) = some b' :=
  bodyRw_exact (exactCheck_letInline hk hs) hf hf' hS

theorem bodyRwF_letInline {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {pos : List Nat} {ps : List Param} {Fs : List Fact} {x : Id} {v b b' : Expr}
    (hk : (kindOf cs (lamFacts cs ss ps (.Let x v b) Fs) 1000 v).isSome = true)
    (hs : subst x v 1000 b = some b')
    (hf : ffragF cs ss (ffragFns fns cs ss) 1000 (.Let x v b) = true)
    (hf' : ffragF cs ss (ffragFns fns cs ss) 1000 b' = true)
    (hS : BodyScoped ps (.Let x v b) b') :
    bodyRwF cs ss fns ⟨"logic", pos, b'⟩ ps Fs [] (.Let x v b) = some b' :=
  bodyRwF_exact (exactCheck_letInline hk hs) hf hf' hS

theorem bodyRwF_tester {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {pos : List Nat} {ps : List Param} {Fs : List Fact} {a : Expr} {c : Id} {b : Bool}
    (ht : tester cs (lamFacts cs ss ps (.IsConstructor a c) Fs) (.IsConstructor a c)
      (.BooleanLiteral b) = true)
    (hf : ffragF cs ss (ffragFns fns cs ss) 1000 (.IsConstructor a c) = true)
    (hS : BodyScoped ps (.IsConstructor a c) (.BooleanLiteral b)) :
    bodyRwF cs ss fns ⟨"logic", pos, .BooleanLiteral b⟩ ps Fs [] (.IsConstructor a c) =
      some (.BooleanLiteral b) :=
  bodyRwF_exact (exactCheck_tester ht) hf rfl hS

theorem bodyRwF_trueAssume {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {pos : List Nat} {ps : List Param} {Fs : List Fact} {b : Expr}
    (hf : ffragF cs ss (ffragFns fns cs ss) 999 b = true)
    (hS : BodyScoped ps (.Assume (.BooleanLiteral true) b) b) :
    bodyRwF cs ss fns ⟨"logic", pos, b⟩ ps Fs [] (.Assume (.BooleanLiteral true) b) = some b :=
  bodyRwF_exact (exactCheck_trueAssume cs _ b) (ffragF_assume rfl hf)
    (ffragF_depth_mono (by omega) hf) hS

end Inox.Steps.AcceptsLam
