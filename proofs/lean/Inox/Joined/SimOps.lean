/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SimEval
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
# Operations of one, two or three values before and after a step
-/

namespace Inox.Joined.Follow

open Inox.Semantics Inox.Bridge
open Inox.Simplified (Fact)

section
variable {O : Oracle} {P : Program} {S : Prop}

section
variable (hO : EvalOk O P) {n : Int}
include hO

/-! ## Operations of values without parts -/

omit hO in
theorem vr_or_flat {v w : Value} (h : VR O P S v w) : w = v ∨ flat v = false ∧ flat w = false := by
  cases hf : flat v
  · exact .inr ⟨rfl, h.of_flat.2 hf⟩
  · exact .inl (h.of_flat.1 hf)

omit hO in
theorem sim_flat2 {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) (F : Value → Value → Result α)
    (hF : ∀ v w, flat v = false → F v w = .Stuck)
    (hF' : ∀ v w, flat w = false → F v w = .Stuck) {v w a b : Value} (h : VR O P S v w)
    (h' : VR O P S a b) : Sim S R (F v a) (fun _ => F w b) := by
  rcases (vr_or_flat h) with rfl | ⟨h1, h2⟩
  · rcases (vr_or_flat h') with rfl | ⟨h1, h2⟩
    · exact .const hR _
    · rw [hF' _ _ h1, hF' _ _ h2]; exact .stuck
  · rw [hF _ _ h1, hF _ _ h2]; exact .stuck

/-- What a form that gets stuck at values with parts gives for the related values `x` and `y`. -/
macro "flat1 " h:term ", " x:ident y:ident : tactic => `(tactic| (
  rcases vr_or_flat $h with h | ⟨h1, h2⟩
  · rw [h]; exact .const (by first | exact VR.refl | exact fun _ => rfl) _
  · cases $x:ident <;> first
      | (cases h1; done)
      | (cases $y:ident <;> first | (cases h2; done) | exact .stuck)))

/-- A form of two values that gets stuck where one has parts. -/
macro "flat_stuck2" : tactic => `(tactic| (
  intro v w hv
  cases v <;> first | rfl | (cases hv; done) | (cases w <;> first | rfl | (cases hv; done))))

variable {tys : List TypeBinding} {vs vs' : List Binding}

omit hO in
theorem sim_int {a a' : Expr} (h : Run O P S n tys vs vs' a a') :
    Sim S Eq (eval_int O P true n (.Env tys vs) a) (fun m => eval_int O P true m (.Env tys vs') a') := by
  rw [eval_int]
  refine Sim.late 0 (fun m _ => by rw [eval_int]) ?_
  follow h with x y N hxy hr hg
  flat1 hxy, x y

omit hO in
theorem sim_bool {a a' : Expr} (h : Run O P S n tys vs vs' a a') :
    Sim S Eq (eval_bool O P true n (.Env tys vs) a) (fun m => eval_bool O P true m (.Env tys vs') a') := by
  rw [eval_bool]
  refine Sim.late 0 (fun m _ => by rw [eval_bool]) ?_
  follow h with x y N hxy hr hg
  flat1 hxy, x y

omit hO in
theorem sim_string {a a' : Expr} (h : Run O P S n tys vs vs' a a') :
    Sim S Eq (eval_string O P true n (.Env tys vs) a)
      (fun m => eval_string O P true m (.Env tys vs') a') := by
  rw [eval_string]
  refine Sim.late 0 (fun m _ => by rw [eval_string]) ?_
  follow h with x y N hxy hr hg
  flat1 hxy, x y

omit hO in
theorem sim_rm {a a' : Expr} (h : Run O P S n tys vs vs' a a') :
    Sim S Eq (eval_rm O P true n (.Env tys vs) a) (fun m => eval_rm O P true m (.Env tys vs') a') := by
  rw [eval_rm]
  refine Sim.late 0 (fun m _ => by rw [eval_rm]) ?_
  follow h with x y N hxy hr hg
  flat1 hxy, x y

omit hO in
theorem sim_field {fs : List Param} {sel : Id} : ∀ {xs ys : List Value}, RL (VR O P S) xs ys →
    Sim S (VR O P S) (select_field fs xs sel) (fun _ => select_field fs ys sel) := by
  induction fs with
  | nil => intro xs ys _; simp only [select_field]; exact .stuck
  | cons p fs ih =>
    obtain ⟨f, T⟩ := p
    intro xs ys h
    cases h with
    | nil => simp only [select_field]; exact .stuck
    | cons h t =>
      simp only [select_field]
      split
      · exact .ok h
      · exact ih t

omit hO in
theorem sim_nth : ∀ {xs ys : List Value} {i : Int}, RL (VR O P S) xs ys →
    Sim S (VR O P S) (nth xs i) (fun _ => nth ys i)
  | _, _, _, .nil => by simp only [nth]; exact .stuck
  | _, _, _, .cons h t => by
    simp only [nth]
    split
    · exact .ok h
    · exact sim_nth t

omit hO in
theorem sim_op1 {c : Expr → Expr} (hc : Op1 c) {a a' : Expr} (h : Run O P S n tys vs vs' a a') :
    Run O P S n tys vs vs' (c a) (c a') := by
  unfold Run
  cases hc
  case Not =>
    rw [eval]
    refine Sim.late 0 (fun m _ => by rw [eval]) ?_
    follow sim_bool h with x y N hxy hr hg
    subst hxy; exact .const .refl _
  case StringLength =>
    rw [eval]
    refine Sim.late 0 (fun m _ => by rw [eval]) ?_
    follow sim_string h with x y N hxy hr hg
    subst hxy; exact .const .refl _
  case IntToBV =>
    rw [eval]
    refine Sim.late 0 (fun m _ => by rw [eval]) ?_
    follow sim_int h with x y N hxy hr hg
    subst hxy; exact .const .refl _
  case IsConstructor =>
    rw [eval]
    refine Sim.late 0 (fun m _ => by rw [eval]) ?_
    follow h with x y N hxy hr hg
    have h1 := hxy.inv
    have hf := hxy.form
    cases x <;> simp only at h1
    case ADTV => obtain ⟨zs', rfl, _⟩ := h1; exact .const .refl _
    all_goals cases y <;> first | (cases hf; done) | exact .stuck
  case ADTSelector sel =>
    rw [eval]
    refine Sim.late 0 (fun m _ => by rw [eval]) ?_
    follow h with x y N hxy hr hg
    have h1 := hxy.inv
    have hf := hxy.form
    cases x <;> simp only at h1
    case ADTV c t zs =>
      obtain ⟨zs', rfl, hz, _⟩ := h1
      cases P
      dsimp only
      cases lookup_ctor _ c with
      | Ok k => cases k; exact sim_field hz
      | Stuck => exact .stuck
      | OutOfFuel => exact .oof
    all_goals cases y <;> first | (cases hf; done) | exact .stuck
  case TupleSelect i =>
    rw [eval]
    refine Sim.late 0 (fun m _ => by rw [eval]) ?_
    follow h with x y N hxy hr hg
    have h1 := hxy.inv
    have hf := hxy.form
    cases x <;> simp only at h1
    case TupleV zs => obtain ⟨zs', rfl, hz⟩ := h1; exact sim_nth hz
    all_goals cases y <;> first | (cases hf; done) | exact .stuck
  all_goals
    rw [eval]
    refine Sim.late 0 (fun m _ => by rw [eval]) ?_
    follow h with x y N hxy hr hg
    flat1 hxy, x y

/-! ## Operations of two and three values -/

/-- The value of a type-checked term is one of its type. -/
theorem run_vt {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    (W : Two O P S GT σ Γ tys vs vs') {a a' : Expr} (hB : CtxBound Γ vs' a') {T : Ty}
    (ht : tcE (pCs P) (pSs P) GT σ Γ a' = some T) (h : Run O P S n tys vs vs' a a') :
    Sim S (VT O P S (erase T)) (eval O P true n (.Env tys vs) a)
      (fun m => eval O P true m (.Env tys vs') a') := by
  refine ⟨fun x e => ?_, h.2⟩
  obtain ⟨N, y, hy, hN⟩ := h.1 x e
  exact ⟨N, y, ⟨hy, tcv_eval hO.rest hO.call N GT W.gt σ Γ a' T tys vs' ht W.val hB W.tys y
    (hN N (Int.le_refl _))⟩, hN⟩

/-- Related sets of elements of the type `T`. -/
def SetR (O : Oracle) (P : Program) (S : Prop) (T : Ty) (v w : Value) : Prop :=
  ∃ t xs ys, v = .SetV t xs ∧ w = .SetV t ys ∧ RL (VT O P S T) xs ys

/-- Related bags of elements of the type `T`. -/
def BagR (O : Oracle) (P : Program) (S : Prop) (T : Ty) (v w : Value) : Prop :=
  ∃ t xs ys, v = .BagV t xs ∧ w = .BagV t ys ∧ RB (VT O P S T) xs ys

omit hO in
theorem vt_set {T : Ty} {v w : Value} (h : VT O P S (.SetType T) v w) : SetR O P S T v w := by
  obtain ⟨t, ys, rfl, hy, _⟩ := tcv_set h.2
  have hf := h.1.form
  cases v <;> first
    | (cases hf; done)
    | (obtain ⟨ys', e, hx⟩ := h.1.inv
       cases e; exact ⟨_, _, _, rfl, rfl, rl_vt hx (tcve_iff.2 hy)⟩)

omit hO in
theorem vt_bag {T : Ty} {v w : Value} (h : VT O P S (.BagType T) v w) : BagR O P S T v w := by
  obtain ⟨t, ys, rfl, hy, _⟩ := tcv_bag h.2
  have hf := h.1.form
  cases v <;> first
    | (cases hf; done)
    | (obtain ⟨ys', e, hx⟩ := h.1.inv
       cases e; exact ⟨_, _, _, rfl, rfl, rb_vt hx (tcvb_iff.2 hy)⟩)

omit hO in
theorem vt_map {K T : Ty} {v w : Value} (h : VT O P S (.MapType K T) v w) :
    ∃ k t xs ys d d', v = .MapV k t xs d ∧ w = .MapV k t ys d' ∧ RM (VT O P S K) (VT O P S T) xs ys ∧
      VT O P S T d d' := by
  obtain ⟨k, t, ys, d', rfl, hy, hd, _⟩ := tcv_map h.2
  have hf := h.1.form
  cases v <;> first
    | (cases hf; done)
    | (obtain ⟨ys', d1, e, hx, hd1⟩ := h.1.inv
       cases e; exact ⟨_, _, _, _, _, _, rfl, rfl, rm_vt hx (tcvm_iff.2 hy), hd1, hd⟩)

omit hO in
theorem sim_set {T : Ty} {a a' : Expr}
    (h : Sim S (VT O P S (.SetType T)) (eval O P true n (.Env tys vs) a)
      (fun m => eval O P true m (.Env tys vs') a')) :
    Sim S (SetR O P S T) (eval_set O P true n (.Env tys vs) a)
      (fun m => eval_set O P true m (.Env tys vs') a') := by
  rw [eval_set]
  refine Sim.late 0 (fun m _ => by rw [eval_set]) ?_
  follow h with x y N hxy hr hg
  have hs := vt_set hxy
  obtain ⟨t, xs, ys, rfl, rfl, _⟩ := id hs
  exact .ok hs

omit hO in
theorem sim_bag {T : Ty} {a a' : Expr}
    (h : Sim S (VT O P S (.BagType T)) (eval O P true n (.Env tys vs) a)
      (fun m => eval O P true m (.Env tys vs') a')) :
    Sim S (BagR O P S T) (eval_bag O P true n (.Env tys vs) a)
      (fun m => eval_bag O P true m (.Env tys vs') a') := by
  rw [eval_bag]
  refine Sim.late 0 (fun m _ => by rw [eval_bag]) ?_
  follow h with x y N hxy hr hg
  have hs := vt_bag hxy
  obtain ⟨t, xs, ys, rfl, rfl, _⟩ := id hs
  exact .ok hs

omit hO in
theorem VT.function {T : Ty} {v w : Value} (h : VT O P S T v w) :
    contains_function w = contains_function v := h.1.function

omit hO in
theorem rl_vr {T : Ty} {xs ys : List Value} (h : RL (VT O P S T) xs ys) : RL (VR O P S) xs ys :=
  rl_mono (fun _ _ h => h.1) h

omit hO in
theorem rb_vr {T : Ty} {xs ys : List BagEntry} (h : RB (VT O P S T) xs ys) : RB (VR O P S) xs ys :=
  rb_mono (fun _ _ h => h.1) h

omit hO in
theorem rm_vr {K T : Ty} {xs ys : List MapEntry} (h : RM (VT O P S K) (VT O P S T) xs ys) :
    RM (VR O P S) (VR O P S) xs ys := rm_mono (fun _ _ h => h.1) (fun _ _ h => h.1) h

/-- Opens both evaluations of an operation. -/
macro "open_eval" : tactic => `(tactic| (rw [eval]; refine Sim.late 0 (fun m _ => by rw [eval]) ?_))

/-- An operation that gives what `F` does for the values of its two operands. -/
macro "arith2 " h:term ", " h':term ", " F:term : tactic => `(tactic| (
  open_eval
  follow $h with x y N hxy hr hg
  follow $h' with z w N' hzw hr' hg'
  exact sim_flat2 .refl $F (by flat_stuck2) (by flat_stuck2) hxy hzw))

/-- An operation that gives the Boolean that `F` does for the values of its two operands. -/
macro "compare2 " h:term ", " h':term ", " F:term : tactic => `(tactic| (
  open_eval
  follow $h with x y N hxy hr hg
  follow $h' with z w N' hzw hr' hg'
  follow sim_flat2 (S := S) (R := Eq) (fun _ => rfl) $F (by flat_stuck2) (by flat_stuck2) hxy hzw
    with b b' N3 hb hr3 hg3
  exact .ok (hb ▸ .refl _)))

set_option maxHeartbeats 1000000 in
theorem sim_op2 {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    (W : Two O P S GT σ Γ tys vs vs') {c : Expr → Expr → Expr} (hc : Op2 c) {a a' b b' : Expr}
    (hBa : CtxBound Γ vs' a') (hBb : CtxBound Γ vs' b') {T : Ty}
    (ht : tcE (pCs P) (pSs P) GT σ Γ (c a' b') = some T)
    (h : Run O P S n tys vs vs' a a') (h' : Run O P S n tys vs vs' b b') :
    Run O P S n tys vs vs' (c a b) (c a' b') := by
  have HV := fun T s => sim_value_eq (S := S) hO n s T
  have va := fun {T} (h1 : tcE (pCs P) (pSs P) GT σ Γ a' = some T) => run_vt hO W hBa h1 h
  have vb := fun {T} (h1 : tcE (pCs P) (pSs P) GT σ Γ b' = some T) => run_vt hO W hBb h1 h'
  unfold Run
  cases hc
  case Plus => arith2 h, h', arith_plus
  case Minus => arith2 h, h', arith_minus
  case Times => arith2 h, h', arith_times
  case Division => arith2 h, h', arith_div
  case Remainder => arith2 h, h', arith_rem
  case Modulo => arith2 h, h', arith_mod
  case BVAnd => arith2 h, h', bv_binary .AndOp
  case BVOr => arith2 h, h', bv_binary .OrOp
  case BVXor => arith2 h, h', bv_binary .XorOp
  case BVShiftLeft => arith2 h, h', bv_binary .ShiftLeftOp
  case BVAShiftRight => arith2 h, h', bv_binary .AShiftRightOp
  case BVLShiftRight => arith2 h, h', bv_binary .LShiftRightOp
  case FPEquals => arith2 h, h', fp_rel .FPEqRel
  case FPMax => arith2 h, h', fp_binary .FPMaxOp .RNE
  case FPMin => arith2 h, h', fp_binary .FPMinOp .RNE
  case FPLessThan => arith2 h, h', fp_rel .FPLtRel
  case FPLessEquals => arith2 h, h', fp_rel .FPLeRel
  case FPGreaterThan => arith2 h, h', fun a b => fp_rel .FPLtRel b a
  case FPGreaterEquals => arith2 h, h', fun a b => fp_rel .FPLeRel b a
  case LessThan => compare2 h, h', arith_lt
  case LessEquals => compare2 h, h', arith_le
  case GreaterThan => compare2 h, h', fun a b => arith_lt b a
  case GreaterEquals => compare2 h, h', fun a b => arith_le b a
  case StringConcat =>
    open_eval
    follow sim_string h with x y N hxy hr hg
    follow sim_string h' with z w N' hzw hr' hg'
    subst hxy hzw; exact .const .refl _
  case FPRound | Sqrt | FPToBV =>
    open_eval
    follow sim_rm h with x y N hxy hr hg
    follow h' with z w N' hzw hr' hg'
    subst hxy; flat1 hzw, z w
  case FPCast =>
    open_eval
    follow sim_rm h with x y N hxy hr hg
    follow h' with z w N' hzw hr' hg'
    subst hxy; flat1 hzw, z w
  case Equals =>
    simp only [tcE] at ht
    split at ht
    · next T1 T2 h1 h2 =>
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
      have hU := ebeq_sound ht.1.1
      open_eval
      follow va h1 with x y N hxy hr hg
      follow vb h2 with z w N' hzw hr' hg'
      rw [hU] at hzw
      follow HV _ _ x z y w (Nat.lt_succ_of_le (Nat.le_add_right _ _))
        (Nat.lt_succ_of_le (Nat.le_add_left _ _)) hxy hzw with u u' N3 hu hr3 hg3
      subst hu; exact .ok (.refl _)
    · cases ht
  case SetAdd =>
    simp only [tcE] at ht
    split at ht
    · next T1 T2 h1 h2 =>
      simp only [Option.ite_none_right_eq_some] at ht
      have hU := ebeq_sound ht.1
      open_eval
      follow sim_set (va h1) with x y N hxy hr hg
      follow vb h2 with z w N' hzw hr' hg'
      rw [hU] at hzw
      obtain ⟨t, xs, ys, rfl, rfl, hx⟩ := hxy
      simp only [set_elems, set_with]
      follow sim_set_insert hO.rest (HV _) VT.function hzw hx with u u' N3 hu hr3 hg3
      exact .ok (.set (rl_vr hu))
    · cases ht
  case ElementOfSet =>
    simp only [tcE] at ht
    split at ht
    · next T1 T2 h1 h2 =>
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
      have hU := ebeq_sound ht.1.1
      open_eval
      follow va h1 with x y N hxy hr hg
      follow sim_set (vb h2) with z w N' hzw hr' hg'
      rw [hU] at hxy
      obtain ⟨t, xs, ys, rfl, rfl, hx⟩ := hzw
      simp only [set_elems]
      follow sim_contains hO.rest (HV _) hx hxy with u u' N3 hu hr3 hg3
      subst hu; exact .ok (.refl _)
    · cases ht
  case SubsetOf | SetIntersection | SetDifference =>
    simp only [tcE] at ht
    split at ht
    · next T1 T2 h1 h2 =>
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
      have hU := ebeq_sound ht.1.1
      open_eval
      follow sim_set (va h1) with x y N hxy hr hg
      follow sim_set (vb h2) with z w N' hzw hr' hg'
      rw [hU] at hzw
      obtain ⟨t, xs, ys, rfl, rfl, hx⟩ := hxy
      obtain ⟨t', xs', ys', rfl, rfl, hx'⟩ := hzw
      simp only [set_elems, set_with]
      first
      | (follow sim_subset' hO.rest (HV _) hx hx' with u u' N3 hu hr3 hg3
         subst hu; exact .ok (.refl _))
      | (follow sim_set_filter hO.rest (HV _) hx' hx with u u' N3 hu hr3 hg3
         exact .ok (.set (rl_vr hu)))
    · cases ht
  case SetUnion =>
    simp only [tcE] at ht
    split at ht
    · next T1 T2 h1 h2 =>
      simp only [Option.ite_none_right_eq_some] at ht
      have hU := ebeq_sound ht.1
      open_eval
      follow sim_set (va h1) with x y N hxy hr hg
      follow sim_set (vb h2) with z w N' hzw hr' hg'
      rw [hU] at hzw
      obtain ⟨t, xs, ys, rfl, rfl, hx⟩ := hxy
      obtain ⟨t', xs', ys', rfl, rfl, hx'⟩ := hzw
      simp only [set_elems, set_with]
      follow sim_set_insert_all hO.rest (HV _) VT.function hx' hx with u u' N3 hu hr3 hg3
      exact .ok (.set (rl_vr hu))
    · cases ht
  case BagAdd =>
    simp only [tcE] at ht
    split at ht
    · next T1 T2 h1 h2 =>
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
      have hU := ebeq_sound ht.1.1
      open_eval
      follow sim_bag (va h1) with x y N hxy hr hg
      follow vb h2 with z w N' hzw hr' hg'
      rw [hU] at hzw
      obtain ⟨t, xs, ys, rfl, rfl, hx⟩ := hxy
      simp only [bag_entries, bag_with]
      follow sim_get hO.rest (HV _) hx hzw with u u' N3 hu hr3 hg3
      subst hu
      follow sim_bag_set (HV _) hzw hx with q q' N4 hq hr4 hg4
      exact .ok (.bag (rb_vr hq))
    · cases ht
  case MultiplicityInBag =>
    simp only [tcE] at ht
    split at ht
    · next T1 T2 h1 h2 =>
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
      have hU := ebeq_sound ht.1.1
      open_eval
      follow va h1 with x y N hxy hr hg
      follow sim_bag (vb h2) with z w N' hzw hr' hg'
      rw [hU] at hxy
      obtain ⟨t, xs, ys, rfl, rfl, hx⟩ := hzw
      simp only [bag_entries]
      follow sim_get hO.rest (HV _) hx hxy with u u' N3 hu hr3 hg3
      subst hu; exact .ok (.refl _)
    · cases ht
  case BagIntersection | BagUnion | BagDifference =>
    simp only [tcE] at ht
    split at ht
    · next T1 T2 h1 h2 =>
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
      have hU := ebeq_sound ht.1.1
      open_eval
      follow sim_bag (va h1) with x y N hxy hr hg
      follow sim_bag (vb h2) with z w N' hzw hr' hg'
      rw [hU] at hzw
      obtain ⟨t, xs, ys, rfl, rfl, hx⟩ := hxy
      obtain ⟨t', xs', ys', rfl, rfl, hx'⟩ := hzw
      simp only [bag_entries, bag_with]
      first
      | (follow sim_bag_merge hO.rest (HV _) hx' hx .nil with u u' N3 hu hr3 hg3
         exact .ok (.bag (rb_vr hu)))
      | (follow sim_bag_add_all hO.rest (HV _) hx' hx with u u' N3 hu hr3 hg3
         exact .ok (.bag (rb_vr hu)))
    · cases ht
  case MapApply =>
    simp only [tcE] at ht
    split at ht
    · next K1 T1 T2 h1 h2 =>
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
      have hU := ebeq_sound ht.1.1
      open_eval
      follow va h1 with x y N hxy hr hg
      follow vb h2 with z w N' hzw hr' hg'
      rw [hU] at hzw
      obtain ⟨k, t, xs, ys, d, d', rfl, rfl, hx, hd⟩ := vt_map hxy
      exact (sim_map_get' hO.rest (HV _) hx hzw hd).imp fun _ _ _ h => h.1
    · cases ht

theorem sim_op3 {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    (W : Two O P S GT σ Γ tys vs vs') {c : Expr → Expr → Expr → Expr} (hc : Op3 c)
    {a a' b b' d d' : Expr} (hBa : CtxBound Γ vs' a') (hBb : CtxBound Γ vs' b')
    (hBd : CtxBound Γ vs' d') {T : Ty} (ht : tcE (pCs P) (pSs P) GT σ Γ (c a' b' d') = some T)
    (h : Run O P S n tys vs vs' a a') (h' : Run O P S n tys vs vs' b b')
    (h'' : Run O P S n tys vs vs' d d') : Run O P S n tys vs vs' (c a b d) (c a' b' d') := by
  have HV := fun T s => sim_value_eq (S := S) hO n s T
  have va := fun {T} (h1 : tcE (pCs P) (pSs P) GT σ Γ a' = some T) => run_vt hO W hBa h1 h
  have vb := fun {T} (h1 : tcE (pCs P) (pSs P) GT σ Γ b' = some T) => run_vt hO W hBb h1 h'
  have vd := fun {T} (h1 : tcE (pCs P) (pSs P) GT σ Γ d' = some T) => run_vt hO W hBd h1 h''
  unfold Run
  cases hc
  case SubString =>
    open_eval
    follow sim_string h with x y N hxy hr hg
    follow sim_int h' with z w N' hzw hr' hg'
    follow sim_int h'' with u v N3 huv hr3 hg3
    subst hxy hzw huv; exact .const .refl _
  case MapUpdated =>
    simp only [tcE] at ht
    split at ht
    · next K1 T1 T2 T3 h1 h2 h3 =>
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
      have hU := ebeq_sound ht.1.1.1
      have hU' := ebeq_sound ht.1.1.2
      open_eval
      follow va h1 with x y N hxy hr hg
      follow vb h2 with z w N' hzw hr' hg'
      follow vd h3 with u v N3 huv hr3 hg3
      rw [hU] at hzw
      rw [hU'] at huv
      obtain ⟨k, t, xs, ys, d, d', rfl, rfl, hx, hd⟩ := vt_map hxy
      dsimp only
      follow sim_map_put (HV _) hzw huv hx with q q' N4 hq hr4 hg4
      exact .ok (.map (rm_vr hq) hd.1)
    · cases ht
  case MapMerge =>
    simp only [tcE] at ht
    split at ht
    · next K0 K1 T1 K2 T2 h1 h2 h3 =>
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
      have hU := ebeq_sound ht.1.1.1.1
      have hU' := ebeq_sound ht.1.1.1.2
      have hU2 := ebeq_sound ht.1.1.2
      open_eval
      follow sim_set (va h1) with x y N hxy hr hg
      follow vb h2 with z w N' hzw hr' hg'
      follow vd h3 with u v N3 huv hr3 hg3
      obtain ⟨t0, ks, ks', rfl, rfl, hk⟩ := hxy
      obtain ⟨k, t, xs, ys, d, d', rfl, rfl, hx, hd⟩ := vt_map hzw
      obtain ⟨k2, t2, xs2, ys2, d2, d2', rfl, rfl, hx2, hd2⟩ := vt_map huv
      rw [hU'] at hx2
      rw [hU2] at hx2 hd2
      rw [hU] at hk
      simp only [set_elems]
      follow sim_map_without hO.rest (HV _) hk hx2 with q q' N4 hq hr4 hg4
      follow sim_map_take hO.rest (HV _) hx hd hk hq with q2 q2' N5 hq2 hr5 hg5
      exact .ok (.map (rm_vr hq2) hd2.1)
    · cases ht
  all_goals
    open_eval
    follow sim_rm h with x y N hxy hr hg
    follow h' with z w N' hzw hr' hg'
    follow h'' with u v N3 huv hr3 hg3
    subst hxy
    exact sim_flat2 .refl (fp_binary _ x) (by flat_stuck2) (by flat_stuck2) hzw huv

end

end

end Inox.Joined.Follow
