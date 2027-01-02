/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTREval
public import Inox.Joined.TypeOfBridge
import all Inox.Semantics

@[expose] public section


/-!
# Operations on the values of subexpressions

The evaluation of most forms evaluates their subexpressions (`kidsE`) in order, and then operates on the values
(`opE`). So the form with other subexpressions of the same values has the same result (`eval_reKid`), it has a
value only if each subexpression does (`kids_of_ok`), and it ends only if each subexpression has a value, or one
is stuck (`kids_of_ends`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The forms that evaluate their subexpressions and operate on the values, other than the literals of bags and
maps, which compare keys in between. -/
def opE : Expr → Bool
  | .IntegerLiteral .. | .BooleanLiteral .. | .CharLiteral .. | .StringLiteral .. | .FractionLiteral ..
  | .BVLiteral .. | .FPLiteral .. | .UnitLiteral .. | .RoundNearestTiesToEven ..
  | .RoundNearestTiesToAway .. | .RoundTowardPositive .. | .RoundTowardNegative .. | .RoundTowardZero ..
  | .UMinus .. | .BVNot .. | .FPUMinus .. | .FPAbs .. | .FPIsZero .. | .FPIsInfinite .. | .FPIsNaN ..
  | .FPIsNegative .. | .FPIsPositive .. | .FPIsNormal .. | .FPIsSubnormal .. | .BVUnsignedToSigned ..
  | .BVSignedToUnsigned .. | .BVToInt .. | .FPToReal .. | .StringLength .. | .Not .. | .BVNarrowingCast ..
  | .BVWideningCast .. | .ADTSelector .. | .TupleSelect .. | .IsConstructor .. | .IntToBV ..
  | .FPFromBinary .. | .Plus .. | .Minus .. | .Times .. | .Division .. | .Remainder .. | .Modulo ..
  | .BVAnd .. | .BVOr .. | .BVXor .. | .BVShiftLeft .. | .BVAShiftRight .. | .BVLShiftRight .. | .FPMax ..
  | .FPMin .. | .LessThan .. | .LessEquals .. | .GreaterThan .. | .GreaterEquals .. | .FPEquals ..
  | .FPLessThan .. | .FPGreaterThan .. | .FPLessEquals .. | .FPGreaterEquals .. | .Equals ..
  | .ElementOfSet .. | .MultiplicityInBag .. | .MapApply .. | .SetAdd .. | .SubsetOf ..
  | .SetIntersection .. | .SetDifference .. | .SetUnion .. | .BagAdd .. | .BagIntersection ..
  | .BagUnion .. | .BagDifference .. | .FPRound .. | .Sqrt .. | .FPCast .. | .FPToBV .. | .StringConcat ..
  | .FPAdd .. | .FPSub .. | .FPMul .. | .FPDiv .. | .MapUpdated .. | .MapMerge .. | .SubString ..
  | .FPFMA .. | .Tuple .. | .FiniteSet .. => true
  | _ => false

/-- The form `e` with the subexpressions `ks`. -/
def reKid (e : Expr) (ks : List Expr) : Expr :=
  match e, ks with
  | .UMinus _, [a] => .UMinus a
  | .BVNot _, [a] => .BVNot a
  | .FPUMinus _, [a] => .FPUMinus a
  | .FPAbs _, [a] => .FPAbs a
  | .FPIsZero _, [a] => .FPIsZero a
  | .FPIsInfinite _, [a] => .FPIsInfinite a
  | .FPIsNaN _, [a] => .FPIsNaN a
  | .FPIsNegative _, [a] => .FPIsNegative a
  | .FPIsPositive _, [a] => .FPIsPositive a
  | .FPIsNormal _, [a] => .FPIsNormal a
  | .FPIsSubnormal _, [a] => .FPIsSubnormal a
  | .BVUnsignedToSigned _, [a] => .BVUnsignedToSigned a
  | .BVSignedToUnsigned _, [a] => .BVSignedToUnsigned a
  | .BVToInt _, [a] => .BVToInt a
  | .FPToReal _, [a] => .FPToReal a
  | .StringLength _, [a] => .StringLength a
  | .Not _, [a] => .Not a
  | .BVNarrowingCast _ w, [a] => .BVNarrowingCast a w
  | .BVWideningCast _ w, [a] => .BVWideningCast a w
  | .ADTSelector _ w, [a] => .ADTSelector a w
  | .TupleSelect _ w, [a] => .TupleSelect a w
  | .IsConstructor _ w, [a] => .IsConstructor a w
  | .IntToBV w s _, [a] => .IntToBV w s a
  | .FPFromBinary w s _, [a] => .FPFromBinary w s a
  | .Plus _ _, [a, b] => .Plus a b
  | .Minus _ _, [a, b] => .Minus a b
  | .Times _ _, [a, b] => .Times a b
  | .Division _ _, [a, b] => .Division a b
  | .Remainder _ _, [a, b] => .Remainder a b
  | .Modulo _ _, [a, b] => .Modulo a b
  | .BVAnd _ _, [a, b] => .BVAnd a b
  | .BVOr _ _, [a, b] => .BVOr a b
  | .BVXor _ _, [a, b] => .BVXor a b
  | .BVShiftLeft _ _, [a, b] => .BVShiftLeft a b
  | .BVAShiftRight _ _, [a, b] => .BVAShiftRight a b
  | .BVLShiftRight _ _, [a, b] => .BVLShiftRight a b
  | .FPMax _ _, [a, b] => .FPMax a b
  | .FPMin _ _, [a, b] => .FPMin a b
  | .LessThan _ _, [a, b] => .LessThan a b
  | .LessEquals _ _, [a, b] => .LessEquals a b
  | .GreaterThan _ _, [a, b] => .GreaterThan a b
  | .GreaterEquals _ _, [a, b] => .GreaterEquals a b
  | .FPEquals _ _, [a, b] => .FPEquals a b
  | .FPLessThan _ _, [a, b] => .FPLessThan a b
  | .FPGreaterThan _ _, [a, b] => .FPGreaterThan a b
  | .FPLessEquals _ _, [a, b] => .FPLessEquals a b
  | .FPGreaterEquals _ _, [a, b] => .FPGreaterEquals a b
  | .Equals _ _, [a, b] => .Equals a b
  | .ElementOfSet _ _, [a, b] => .ElementOfSet a b
  | .MultiplicityInBag _ _, [a, b] => .MultiplicityInBag a b
  | .MapApply _ _, [a, b] => .MapApply a b
  | .SetAdd _ _, [a, b] => .SetAdd a b
  | .SubsetOf _ _, [a, b] => .SubsetOf a b
  | .SetIntersection _ _, [a, b] => .SetIntersection a b
  | .SetDifference _ _, [a, b] => .SetDifference a b
  | .SetUnion _ _, [a, b] => .SetUnion a b
  | .BagAdd _ _, [a, b] => .BagAdd a b
  | .BagIntersection _ _, [a, b] => .BagIntersection a b
  | .BagUnion _ _, [a, b] => .BagUnion a b
  | .BagDifference _ _, [a, b] => .BagDifference a b
  | .FPRound _ _, [a, b] => .FPRound a b
  | .Sqrt _ _, [a, b] => .Sqrt a b
  | .FPCast w s _ _, [a, b] => .FPCast w s a b
  | .FPToBV w s _ _, [a, b] => .FPToBV w s a b
  | .StringConcat _ _, [a, b] => .StringConcat a b
  | .FPAdd _ _ _, [a, b, c] => .FPAdd a b c
  | .FPSub _ _ _, [a, b, c] => .FPSub a b c
  | .FPMul _ _ _, [a, b, c] => .FPMul a b c
  | .FPDiv _ _ _, [a, b, c] => .FPDiv a b c
  | .MapUpdated _ _ _, [a, b, c] => .MapUpdated a b c
  | .MapMerge _ _ _, [a, b, c] => .MapMerge a b c
  | .SubString _ _ _, [a, b, c] => .SubString a b c
  | .FPFMA _ _ _ _, [a, b, c, d] => .FPFMA a b c d
  | .Tuple _, ks => .Tuple ks
  | .FiniteSet _ t, ks => .FiniteSet ks t
  | e, _ => e

theorem opE_hard {e : Expr} (h : opE e = true) : hardE e = false := by cases e <;> first | rfl | cases h

section
variable {O : Oracle} {P : Program} {g : Bool} {n : Int} {env : Env}

theorem el_cons {a : Expr} {es : List Expr} {vs : List Value} (h : eval_list O P g n env (a :: es) = .Ok vs) :
    ∃ v ws, vs = v :: ws ∧ eval O P g n env a = .Ok v ∧ eval_list O P g n env es = .Ok ws := by
  rw [eval_list] at h
  split at h
  · rename_i v hv
    split at h
    · rename_i ws hws; cases h; exact ⟨v, ws, rfl, hv, hws⟩
    all_goals cases h
  all_goals cases h

theorem el_nil {vs : List Value} (h : eval_list O P g n env [] = .Ok vs) : vs = [] := by
  rw [eval_list] at h; cases h; rfl

theorem el_cons_r {es : List Expr} {v : Value} {ws : List Value} (h : eval_list O P g n env es = .Ok (v :: ws)) :
    ∃ a es', es = a :: es' ∧ eval O P g n env a = .Ok v ∧ eval_list O P g n env es' = .Ok ws := by
  cases es with
  | nil => rw [eval_list] at h; cases h
  | cons a es => obtain ⟨_, _, e, h1, h2⟩ := el_cons h; cases e; exact ⟨a, es, rfl, h1, h2⟩

theorem el_nil_r {es : List Expr} (h : eval_list O P g n env es = .Ok []) : es = [] := by
  cases es with
  | nil => rfl
  | cons a es => obtain ⟨_, _, e, -⟩ := el_cons h; cases e

theorem kid_ok {a : Expr} (hs : eval O P g n env a ≠ .Stuck) (h : eval O P g n env a ≠ .OutOfFuel) :
    ∃ v, eval O P g n env a = .Ok v := by
  cases e : eval O P g n env a with
  | Ok v => exact ⟨v, rfl⟩
  | Stuck => exact absurd e hs
  | OutOfFuel => exact absurd e h

theorem list_ok : ∀ {es : List Expr}, (∀ a ∈ es, eval O P g n env a ≠ .Stuck) →
    eval_list O P g n env es ≠ .OutOfFuel → ∃ vs, eval_list O P g n env es = .Ok vs
  | [], _, _ => ⟨[], by rw [eval_list]⟩
  | a :: es, hs, h => by
    obtain ⟨v, hv⟩ := kid_ok (hs a (.head _)) fun e => h (by rw [eval_list, e])
    obtain ⟨vs, hvs⟩ := list_ok (fun b hb => hs b (.tail _ hb)) fun e => h (by rw [eval_list, hv, e])
    exact ⟨v :: vs, by rw [eval_list, hv, hvs]⟩
end

/-- **An operation reads only the values of the subexpressions**, and the types of the environment. -/
theorem eval_reKid {O : Oracle} {P : Program} {g : Bool} {n : Int} {tys : List TypeBinding}
    {vs1 vs2 : List Binding} {e : Expr} (ho : opE e = true) {ks : List Expr} {vs : List Value}
    (h : eval_list O P g n (.Env tys vs1) (kidsE e) = .Ok vs) (h' : eval_list O P g n (.Env tys vs2) ks = .Ok vs) :
    eval O P g n (.Env tys vs1) e = eval O P g n (.Env tys vs2) (reKid e ks) := by
  cases e <;> (first | (cases ho; done) | skip) <;> simp only [kidsE] at h
  case UMinus a
    | BVNot a
    | FPUMinus a
    | FPAbs a
    | FPIsZero a
    | FPIsInfinite a
    | FPIsNaN a
    | FPIsNegative a
    | FPIsPositive a
    | FPIsNormal a
    | FPIsSubnormal a
    | BVUnsignedToSigned a
    | BVSignedToUnsigned a
    | BVToInt a
    | FPToReal a
    | StringLength a
    | Not a
    | BVNarrowingCast a w
    | BVWideningCast a w
    | ADTSelector a w
    | TupleSelect a w
    | IsConstructor a w
    | IntToBV w s a
    | FPFromBinary w s a =>
    obtain ⟨v0, _, rfl, e0, h⟩ := el_cons h
    cases el_nil h
    obtain ⟨k0, _, rfl, f0, h'⟩ := el_cons_r h'
    cases el_nil_r h'
    rw [reKid, eval, eval]
    simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, f0]
  case Plus a b
    | Minus a b
    | Times a b
    | Division a b
    | Remainder a b
    | Modulo a b
    | BVAnd a b
    | BVOr a b
    | BVXor a b
    | BVShiftLeft a b
    | BVAShiftRight a b
    | BVLShiftRight a b
    | FPMax a b
    | FPMin a b
    | LessThan a b
    | LessEquals a b
    | GreaterThan a b
    | GreaterEquals a b
    | FPEquals a b
    | FPLessThan a b
    | FPGreaterThan a b
    | FPLessEquals a b
    | FPGreaterEquals a b
    | Equals a b
    | ElementOfSet a b
    | MultiplicityInBag a b
    | MapApply a b
    | SetAdd a b
    | SubsetOf a b
    | SetIntersection a b
    | SetDifference a b
    | SetUnion a b
    | BagAdd a b
    | BagIntersection a b
    | BagUnion a b
    | BagDifference a b
    | FPRound a b
    | Sqrt a b
    | FPCast w s a b
    | FPToBV w s a b
    | StringConcat a b =>
    obtain ⟨v0, _, rfl, e0, h⟩ := el_cons h
    obtain ⟨v1, _, rfl, e1, h⟩ := el_cons h
    cases el_nil h
    obtain ⟨k0, _, rfl, f0, h'⟩ := el_cons_r h'
    obtain ⟨k1, _, rfl, f1, h'⟩ := el_cons_r h'
    cases el_nil_r h'
    rw [reKid, eval, eval]
    simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, f0, e1, f1]
  case FPAdd a b c
    | FPSub a b c
    | FPMul a b c
    | FPDiv a b c
    | MapUpdated a b c
    | MapMerge a b c
    | SubString a b c =>
    obtain ⟨v0, _, rfl, e0, h⟩ := el_cons h
    obtain ⟨v1, _, rfl, e1, h⟩ := el_cons h
    obtain ⟨v2, _, rfl, e2, h⟩ := el_cons h
    cases el_nil h
    obtain ⟨k0, _, rfl, f0, h'⟩ := el_cons_r h'
    obtain ⟨k1, _, rfl, f1, h'⟩ := el_cons_r h'
    obtain ⟨k2, _, rfl, f2, h'⟩ := el_cons_r h'
    cases el_nil_r h'
    rw [reKid, eval, eval]
    simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, f0, e1, f1, e2, f2]
  case FPFMA a b c d =>
    obtain ⟨v0, _, rfl, e0, h⟩ := el_cons h
    obtain ⟨v1, _, rfl, e1, h⟩ := el_cons h
    obtain ⟨v2, _, rfl, e2, h⟩ := el_cons h
    obtain ⟨v3, _, rfl, e3, h⟩ := el_cons h
    cases el_nil h
    obtain ⟨k0, _, rfl, f0, h'⟩ := el_cons_r h'
    obtain ⟨k1, _, rfl, f1, h'⟩ := el_cons_r h'
    obtain ⟨k2, _, rfl, f2, h'⟩ := el_cons_r h'
    obtain ⟨k3, _, rfl, f3, h'⟩ := el_cons_r h'
    cases el_nil_r h'
    rw [reKid, eval, eval]
    simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, f0, e1, f1, e2, f2, e3, f3]
  case Tuple es =>
    rw [reKid, eval, eval, h, h']
  case FiniteSet es t =>
    rw [reKid, eval, eval, h, h']
    rfl
  all_goals (rw [reKid, eval, eval] <;> (intros; simp_all))

/-- An operation has a value only if its subexpressions do. -/
theorem kids_of_ok {O : Oracle} {P : Program} {g : Bool} {n : Int} {env : Env} {e : Expr} (ho : opE e = true)
    {v : Value} (h : eval O P g n env e = .Ok v) : ∃ vs, eval_list O P g n env (kidsE e) = .Ok vs := by
  cases e <;> (first | (cases ho; done) | skip) <;> rw [eval] at h <;> simp only [kidsE]
  case UMinus a
    | BVNot a
    | FPUMinus a
    | FPAbs a
    | FPIsZero a
    | FPIsInfinite a
    | FPIsNaN a
    | FPIsNegative a
    | FPIsPositive a
    | FPIsNormal a
    | FPIsSubnormal a
    | BVUnsignedToSigned a
    | BVSignedToUnsigned a
    | BVToInt a
    | FPToReal a
    | StringLength a
    | Not a
    | BVNarrowingCast a w
    | BVWideningCast a w
    | ADTSelector a w
    | TupleSelect a w
    | IsConstructor a w
    | IntToBV w s a
    | FPFromBinary w s a =>
    try simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag] at h
    cases e0 : eval O P g n env a <;> simp only [e0] at h <;>
      first | ((repeat' split at h) <;> cases h; done) | skip
    exact ⟨_, by simp only [eval_list, e0]; rfl⟩
  case Plus a b
    | Minus a b
    | Times a b
    | Division a b
    | Remainder a b
    | Modulo a b
    | BVAnd a b
    | BVOr a b
    | BVXor a b
    | BVShiftLeft a b
    | BVAShiftRight a b
    | BVLShiftRight a b
    | FPMax a b
    | FPMin a b
    | LessThan a b
    | LessEquals a b
    | GreaterThan a b
    | GreaterEquals a b
    | FPEquals a b
    | FPLessThan a b
    | FPGreaterThan a b
    | FPLessEquals a b
    | FPGreaterEquals a b
    | Equals a b
    | ElementOfSet a b
    | MultiplicityInBag a b
    | MapApply a b
    | SetAdd a b
    | SubsetOf a b
    | SetIntersection a b
    | SetDifference a b
    | SetUnion a b
    | BagAdd a b
    | BagIntersection a b
    | BagUnion a b
    | BagDifference a b
    | FPRound a b
    | Sqrt a b
    | FPCast w s a b
    | FPToBV w s a b
    | StringConcat a b =>
    try simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag] at h
    cases e0 : eval O P g n env a <;> simp only [e0] at h <;>
      first | ((repeat' split at h) <;> cases h; done) | skip
    cases e1 : eval O P g n env b <;> simp only [e1] at h <;>
      first | ((repeat' split at h) <;> cases h; done) | skip
    exact ⟨_, by simp only [eval_list, e0, e1]; rfl⟩
  case FPAdd a b c
    | FPSub a b c
    | FPMul a b c
    | FPDiv a b c
    | MapUpdated a b c
    | MapMerge a b c
    | SubString a b c =>
    try simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag] at h
    cases e0 : eval O P g n env a <;> simp only [e0] at h <;>
      first | ((repeat' split at h) <;> cases h; done) | skip
    cases e1 : eval O P g n env b <;> simp only [e1] at h <;>
      first | ((repeat' split at h) <;> cases h; done) | skip
    cases e2 : eval O P g n env c <;> simp only [e2] at h <;>
      first | ((repeat' split at h) <;> cases h; done) | skip
    exact ⟨_, by simp only [eval_list, e0, e1, e2]; rfl⟩
  case FPFMA a b c d =>
    try simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag] at h
    cases e0 : eval O P g n env a <;> simp only [e0] at h <;>
      first | ((repeat' split at h) <;> cases h; done) | skip
    cases e1 : eval O P g n env b <;> simp only [e1] at h <;>
      first | ((repeat' split at h) <;> cases h; done) | skip
    cases e2 : eval O P g n env c <;> simp only [e2] at h <;>
      first | ((repeat' split at h) <;> cases h; done) | skip
    cases e3 : eval O P g n env d <;> simp only [e3] at h <;>
      first | ((repeat' split at h) <;> cases h; done) | skip
    exact ⟨_, by simp only [eval_list, e0, e1, e2, e3]; rfl⟩
  case Tuple es
    | FiniteSet es t =>
    cases e : eval_list O P g n env es <;> simp only [e] at h
    · exact ⟨_, rfl⟩
    all_goals cases h
  all_goals exact ⟨[], by rw [eval_list]⟩

section
variable {cs : List Constructor} {ss : List ADTSort}
theorem vt_rm {v : Value} (h : valTy cs ss .RoundingModeType v = true) : ∃ m, v = .RoundingModeV m := by
  cases v <;> simp [valTy, baseV] at h; exact ⟨_, rfl⟩
theorem vt_str {v : Value} (h : valTy cs ss .StringType v = true) : ∃ m, v = .StringV m := by
  cases v <;> simp [valTy, baseV] at h; exact ⟨_, rfl⟩
theorem vt_int {v : Value} (h : valTy cs ss .IntegerType v = true) : ∃ m, v = .IntV m := by
  cases v <;> simp [valTy, baseV] at h; exact ⟨_, rfl⟩
theorem vt_set {v : Value} {T : Ty} (h : valTy cs ss (.SetType T) v = true) : ∃ t xs, v = .SetV t xs := by
  cases v <;> simp [valTy, baseV] at h; exact ⟨_, _, rfl⟩
theorem vt_bag {v : Value} {T : Ty} (h : valTy cs ss (.BagType T) v = true) : ∃ t xs, v = .BagV t xs := by
  cases v <;> simp [valTy, baseV] at h; exact ⟨_, _, rfl⟩
end

/-- An operation ends only if its subexpressions have values, or one is stuck. -/
theorem kids_of_ends {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} {O : Oracle} {P : Program} {g : Bool} {n : Int} {env : Env} {e : Expr} (ho : opE e = true)
    {T : Ty} (hok : tcE cs ss GT σ Γ e = some T)
    (ht : ∀ a ∈ kidsE e, ∀ U v, tcE cs ss GT σ Γ a = some U → eval O P g n env a = .Ok v → valTy cs ss U v = true)
    (hs : ∀ a ∈ kidsE e, eval O P g n env a ≠ .Stuck) (h : eval O P g n env e ≠ .OutOfFuel) :
    ∃ vs, eval_list O P g n env (kidsE e) = .Ok vs := by
  cases e <;> (first | (cases ho; done) | skip) <;> simp only [tcE] at hok <;> simp only [kidsE] at ht hs ⊢
  case UMinus a
    | BVNot a
    | FPUMinus a
    | FPAbs a
    | FPIsZero a
    | FPIsInfinite a
    | FPIsNaN a
    | FPIsNegative a
    | FPIsPositive a
    | FPIsNormal a
    | FPIsSubnormal a
    | BVUnsignedToSigned a
    | BVSignedToUnsigned a
    | BVToInt a
    | FPToReal a
    | StringLength a
    | Not a
    | BVNarrowingCast a w
    | BVWideningCast a w
    | ADTSelector a w
    | TupleSelect a w
    | IsConstructor a w
    | IntToBV w s a
    | FPFromBinary w s a =>
    obtain ⟨v0, e0⟩ := kid_ok (hs a (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])
    exact ⟨_, by simp only [eval_list, e0]; rfl⟩
  case Plus a b
    | Minus a b
    | Times a b
    | Division a b
    | Remainder a b
    | Modulo a b
    | BVAnd a b
    | BVOr a b
    | BVXor a b
    | BVShiftLeft a b
    | BVAShiftRight a b
    | BVLShiftRight a b
    | FPMax a b
    | FPMin a b
    | LessThan a b
    | LessEquals a b
    | GreaterThan a b
    | GreaterEquals a b
    | FPEquals a b
    | FPLessThan a b
    | FPGreaterThan a b
    | FPLessEquals a b
    | FPGreaterEquals a b
    | Equals a b
    | ElementOfSet a b
    | MultiplicityInBag a b
    | MapApply a b =>
    obtain ⟨v0, e0⟩ := kid_ok (hs a (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])
    obtain ⟨v1, e1⟩ := kid_ok (hs b (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])
    exact ⟨_, by simp only [eval_list, e0, e1]; rfl⟩
  case SetAdd a b
    | SubsetOf a b
    | SetIntersection a b
    | SetDifference a b
    | SetUnion a b =>
    split at hok <;> try (cases hok; done)
    rename_i hr _
    obtain ⟨v0, e0⟩ := kid_ok (hs a (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])
    obtain ⟨t, xs, rfl⟩ := vt_set (ht a (by simp) _ _ hr e0)
    obtain ⟨v1, e1⟩ := kid_ok (hs b (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])
    exact ⟨_, by simp only [eval_list, e0, e1]; rfl⟩
  case BagAdd a b
    | BagIntersection a b
    | BagUnion a b
    | BagDifference a b =>
    split at hok <;> try (cases hok; done)
    rename_i hr _
    obtain ⟨v0, e0⟩ := kid_ok (hs a (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])
    obtain ⟨t, xs, rfl⟩ := vt_bag (ht a (by simp) _ _ hr e0)
    obtain ⟨v1, e1⟩ := kid_ok (hs b (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])
    exact ⟨_, by simp only [eval_list, e0, e1]; rfl⟩
  case FPRound a b
    | Sqrt a b =>
    split at hok <;> try (cases hok; done)
    rename_i hr
    replace hr := isTy_inv hr
    obtain ⟨v0, e0⟩ := kid_ok (hs a (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])
    obtain ⟨m, rfl⟩ := vt_rm (ht a (by simp) _ _ hr e0)
    obtain ⟨v1, e1⟩ := kid_ok (hs b (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])
    exact ⟨_, by simp only [eval_list, e0, e1]; rfl⟩
  case FPCast w s a b
    | FPToBV w s a b =>
    split at hok <;> try (cases hok; done)
    rename_i hr
    simp only [Bool.and_eq_true] at hr
    replace hr := isTy_inv hr.2.1
    obtain ⟨v0, e0⟩ := kid_ok (hs a (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])
    obtain ⟨m, rfl⟩ := vt_rm (ht a (by simp) _ _ hr e0)
    obtain ⟨v1, e1⟩ := kid_ok (hs b (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])
    exact ⟨_, by simp only [eval_list, e0, e1]; rfl⟩
  case StringConcat a b =>
    split at hok <;> try (cases hok; done)
    rename_i hr
    simp only [Bool.and_eq_true] at hr
    replace hr := isTy_inv hr.1
    obtain ⟨v0, e0⟩ := kid_ok (hs a (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])
    obtain ⟨m, rfl⟩ := vt_str (ht a (by simp) _ _ hr e0)
    obtain ⟨v1, e1⟩ := kid_ok (hs b (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])
    exact ⟨_, by simp only [eval_list, e0, e1]; rfl⟩
  case FPAdd a b c
    | FPSub a b c
    | FPMul a b c
    | FPDiv a b c =>
    split at hok <;> try (cases hok; done)
    rename_i hr
    replace hr := isTy_inv hr
    obtain ⟨v0, e0⟩ := kid_ok (hs a (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])
    obtain ⟨m, rfl⟩ := vt_rm (ht a (by simp) _ _ hr e0)
    obtain ⟨v1, e1⟩ := kid_ok (hs b (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])
    obtain ⟨v2, e2⟩ := kid_ok (hs c (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e])
    exact ⟨_, by simp only [eval_list, e0, e1, e2]; rfl⟩
  case MapUpdated a b c =>
    obtain ⟨v0, e0⟩ := kid_ok (hs a (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])
    obtain ⟨v1, e1⟩ := kid_ok (hs b (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])
    obtain ⟨v2, e2⟩ := kid_ok (hs c (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e])
    exact ⟨_, by simp only [eval_list, e0, e1, e2]; rfl⟩
  case MapMerge a b c =>
    split at hok <;> try (cases hok; done)
    rename_i hr _ _
    obtain ⟨v0, e0⟩ := kid_ok (hs a (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])
    obtain ⟨t, xs, rfl⟩ := vt_set (ht a (by simp) _ _ hr e0)
    obtain ⟨v1, e1⟩ := kid_ok (hs b (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])
    obtain ⟨v2, e2⟩ := kid_ok (hs c (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e])
    exact ⟨_, by simp only [eval_list, e0, e1, e2]; rfl⟩
  case SubString a b c =>
    split at hok <;> try (cases hok; done)
    rename_i hr
    simp only [Bool.and_eq_true] at hr
    have hi := isTy_inv hr.1.2
    replace hr := isTy_inv hr.1.1
    obtain ⟨v0, e0⟩ := kid_ok (hs a (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])
    obtain ⟨m, rfl⟩ := vt_str (ht a (by simp) _ _ hr e0)
    obtain ⟨v1, e1⟩ := kid_ok (hs b (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])
    obtain ⟨i, rfl⟩ := vt_int (ht b (by simp) _ _ hi e1)
    obtain ⟨v2, e2⟩ := kid_ok (hs c (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e])
    exact ⟨_, by simp only [eval_list, e0, e1, e2]; rfl⟩
  case FPFMA a b c d =>
    split at hok <;> try (cases hok; done)
    rename_i hr
    simp only [Bool.and_eq_true] at hr
    replace hr := isTy_inv hr.1
    obtain ⟨v0, e0⟩ := kid_ok (hs a (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])
    obtain ⟨m, rfl⟩ := vt_rm (ht a (by simp) _ _ hr e0)
    obtain ⟨v1, e1⟩ := kid_ok (hs b (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])
    obtain ⟨v2, e2⟩ := kid_ok (hs c (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e])
    obtain ⟨v3, e3⟩ := kid_ok (hs d (by simp)) fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e2, e])
    exact ⟨_, by simp only [eval_list, e0, e1, e2, e3]; rfl⟩
  case Tuple es
    | FiniteSet es t =>
    exact list_ok hs fun e => h (by rw [eval, e])
  all_goals exact ⟨[], by rw [eval_list]⟩

section
variable {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
  {σ Γ Γ' : List (Id × Ty)}

theorem tcL_cons {a : Expr} {es : List Expr} {Ts : List Ty} (h : tcL cs ss GT σ Γ (a :: es) = some Ts) :
    ∃ A As, Ts = A :: As ∧ tcE cs ss GT σ Γ a = some A ∧ tcL cs ss GT σ Γ es = some As := by
  rw [tcL] at h
  split at h
  · rename_i T Us h1 h2; cases h; exact ⟨T, Us, rfl, h1, h2⟩
  · cases h

theorem tcL_nil {Ts : List Ty} (h : tcL cs ss GT σ Γ [] = some Ts) : Ts = [] := by
  rw [tcL] at h; cases h; rfl

theorem tcL_cons_r {es : List Expr} {A : Ty} {As : List Ty} (h : tcL cs ss GT σ Γ es = some (A :: As)) :
    ∃ a es', es = a :: es' ∧ tcE cs ss GT σ Γ a = some A ∧ tcL cs ss GT σ Γ es' = some As := by
  cases es with
  | nil => rw [tcL] at h; cases h
  | cons a es => obtain ⟨_, _, e, h1, h2⟩ := tcL_cons h; cases e; exact ⟨a, es, rfl, h1, h2⟩

theorem tcL_nil_r {es : List Expr} (h : tcL cs ss GT σ Γ es = some []) : es = [] := by
  cases es with
  | nil => rfl
  | cons a es => obtain ⟨_, _, e, -⟩ := tcL_cons h; cases e

/-- The type check of an operation reads only the types of its subexpressions. -/
theorem tcE_reKid {e : Expr} (ho : opE e = true) {ks : List Expr} {Ts : List Ty}
    (h : tcL cs ss GT σ Γ (kidsE e) = some Ts) (h' : tcL cs ss GT σ Γ' ks = some Ts) :
    tcE cs ss GT σ Γ e = tcE cs ss GT σ Γ' (reKid e ks) := by
  cases e <;> (first | (cases ho; done) | skip) <;> simp only [kidsE] at h
  case UMinus a
    | BVNot a
    | FPUMinus a
    | FPAbs a
    | FPIsZero a
    | FPIsInfinite a
    | FPIsNaN a
    | FPIsNegative a
    | FPIsPositive a
    | FPIsNormal a
    | FPIsSubnormal a
    | BVUnsignedToSigned a
    | BVSignedToUnsigned a
    | BVToInt a
    | FPToReal a
    | StringLength a
    | Not a
    | BVNarrowingCast a w
    | BVWideningCast a w
    | ADTSelector a w
    | TupleSelect a w
    | IsConstructor a w
    | IntToBV w s a
    | FPFromBinary w s a =>
    obtain ⟨v0, _, rfl, e0, h⟩ := tcL_cons h
    cases tcL_nil h
    obtain ⟨k0, _, rfl, f0, h'⟩ := tcL_cons_r h'
    cases tcL_nil_r h'
    simp only [reKid, tcE, e0, f0]
  case Plus a b
    | Minus a b
    | Times a b
    | Division a b
    | Remainder a b
    | Modulo a b
    | BVAnd a b
    | BVOr a b
    | BVXor a b
    | BVShiftLeft a b
    | BVAShiftRight a b
    | BVLShiftRight a b
    | FPMax a b
    | FPMin a b
    | LessThan a b
    | LessEquals a b
    | GreaterThan a b
    | GreaterEquals a b
    | FPEquals a b
    | FPLessThan a b
    | FPGreaterThan a b
    | FPLessEquals a b
    | FPGreaterEquals a b
    | Equals a b
    | ElementOfSet a b
    | MultiplicityInBag a b
    | MapApply a b
    | SetAdd a b
    | SubsetOf a b
    | SetIntersection a b
    | SetDifference a b
    | SetUnion a b
    | BagAdd a b
    | BagIntersection a b
    | BagUnion a b
    | BagDifference a b
    | FPRound a b
    | Sqrt a b
    | FPCast w s a b
    | FPToBV w s a b
    | StringConcat a b =>
    obtain ⟨v0, _, rfl, e0, h⟩ := tcL_cons h
    obtain ⟨v1, _, rfl, e1, h⟩ := tcL_cons h
    cases tcL_nil h
    obtain ⟨k0, _, rfl, f0, h'⟩ := tcL_cons_r h'
    obtain ⟨k1, _, rfl, f1, h'⟩ := tcL_cons_r h'
    cases tcL_nil_r h'
    simp only [reKid, tcE, e0, f0, e1, f1]
  case FPAdd a b c
    | FPSub a b c
    | FPMul a b c
    | FPDiv a b c
    | MapUpdated a b c
    | MapMerge a b c
    | SubString a b c =>
    obtain ⟨v0, _, rfl, e0, h⟩ := tcL_cons h
    obtain ⟨v1, _, rfl, e1, h⟩ := tcL_cons h
    obtain ⟨v2, _, rfl, e2, h⟩ := tcL_cons h
    cases tcL_nil h
    obtain ⟨k0, _, rfl, f0, h'⟩ := tcL_cons_r h'
    obtain ⟨k1, _, rfl, f1, h'⟩ := tcL_cons_r h'
    obtain ⟨k2, _, rfl, f2, h'⟩ := tcL_cons_r h'
    cases tcL_nil_r h'
    simp only [reKid, tcE, e0, f0, e1, f1, e2, f2]
  case FPFMA a b c d =>
    obtain ⟨v0, _, rfl, e0, h⟩ := tcL_cons h
    obtain ⟨v1, _, rfl, e1, h⟩ := tcL_cons h
    obtain ⟨v2, _, rfl, e2, h⟩ := tcL_cons h
    obtain ⟨v3, _, rfl, e3, h⟩ := tcL_cons h
    cases tcL_nil h
    obtain ⟨k0, _, rfl, f0, h'⟩ := tcL_cons_r h'
    obtain ⟨k1, _, rfl, f1, h'⟩ := tcL_cons_r h'
    obtain ⟨k2, _, rfl, f2, h'⟩ := tcL_cons_r h'
    obtain ⟨k3, _, rfl, f3, h'⟩ := tcL_cons_r h'
    cases tcL_nil_r h'
    simp only [reKid, tcE, e0, f0, e1, f1, e2, f2, e3, f3]
  case Tuple es
    | FiniteSet es t =>
    simp only [reKid, tcE, h, h']
  all_goals simp only [reKid, tcE]

/-- The subexpressions of an operation that type checks do. -/
theorem kids_typed {e : Expr} (ho : opE e = true) {T : Ty} (hok : tcE cs ss GT σ Γ e = some T) :
    ∃ Ts, tcL cs ss GT σ Γ (kidsE e) = some Ts := by
  cases e <;> (first | (cases ho; done) | skip) <;> simp only [tcE] at hok <;> simp only [kidsE]
  case UMinus a
    | BVNot a
    | FPUMinus a
    | FPAbs a
    | FPIsZero a
    | FPIsInfinite a
    | FPIsNaN a
    | FPIsNegative a
    | FPIsPositive a
    | FPIsNormal a
    | FPIsSubnormal a
    | BVUnsignedToSigned a
    | BVSignedToUnsigned a
    | BVToInt a
    | FPToReal a
    | StringLength a
    | Not a
    | BVNarrowingCast a w
    | BVWideningCast a w
    | ADTSelector a w
    | TupleSelect a w
    | IsConstructor a w
    | IntToBV w s a
    | FPFromBinary w s a =>
    cases e0 : tcE cs ss GT σ Γ a with
    | none => simp [e0, sc1, sc2, isTy] at hok
    | some _ =>
    exact ⟨_, by simp only [tcL, e0]; rfl⟩
  case Plus a b
    | Minus a b
    | Times a b
    | Division a b
    | Remainder a b
    | Modulo a b
    | BVAnd a b
    | BVOr a b
    | BVXor a b
    | BVShiftLeft a b
    | BVAShiftRight a b
    | BVLShiftRight a b
    | FPMax a b
    | FPMin a b
    | LessThan a b
    | LessEquals a b
    | GreaterThan a b
    | GreaterEquals a b
    | FPEquals a b
    | FPLessThan a b
    | FPGreaterThan a b
    | FPLessEquals a b
    | FPGreaterEquals a b
    | Equals a b
    | ElementOfSet a b
    | MultiplicityInBag a b
    | MapApply a b
    | SetAdd a b
    | SubsetOf a b
    | SetIntersection a b
    | SetDifference a b
    | SetUnion a b
    | BagAdd a b
    | BagIntersection a b
    | BagUnion a b
    | BagDifference a b
    | FPRound a b
    | Sqrt a b
    | FPCast w s a b
    | FPToBV w s a b
    | StringConcat a b =>
    cases e0 : tcE cs ss GT σ Γ a with
    | none => simp [e0, sc1, sc2, isTy] at hok
    | some _ =>
    cases e1 : tcE cs ss GT σ Γ b with
    | none => simp [e1, sc1, sc2, isTy] at hok
    | some _ =>
    exact ⟨_, by simp only [tcL, e0, e1]; rfl⟩
  case FPAdd a b c
    | FPSub a b c
    | FPMul a b c
    | FPDiv a b c
    | MapUpdated a b c
    | MapMerge a b c
    | SubString a b c =>
    cases e0 : tcE cs ss GT σ Γ a with
    | none => simp [e0, sc1, sc2, isTy] at hok
    | some _ =>
    cases e1 : tcE cs ss GT σ Γ b with
    | none => simp [e1, sc1, sc2, isTy] at hok
    | some _ =>
    cases e2 : tcE cs ss GT σ Γ c with
    | none => simp [e2, sc1, sc2, isTy] at hok
    | some _ =>
    exact ⟨_, by simp only [tcL, e0, e1, e2]; rfl⟩
  case FPFMA a b c d =>
    cases e0 : tcE cs ss GT σ Γ a with
    | none => simp [e0, sc1, sc2, isTy] at hok
    | some _ =>
    cases e1 : tcE cs ss GT σ Γ b with
    | none => simp [e1, sc1, sc2, isTy] at hok
    | some _ =>
    cases e2 : tcE cs ss GT σ Γ c with
    | none => simp [e2, sc1, sc2, isTy] at hok
    | some _ =>
    cases e3 : tcE cs ss GT σ Γ d with
    | none => simp [e3, sc1, sc2, isTy] at hok
    | some _ =>
    exact ⟨_, by simp only [tcL, e0, e1, e2, e3]; rfl⟩
  case Tuple es
    | FiniteSet es t =>
    cases e : tcL cs ss GT σ Γ es with
    | none => simp [e] at hok
    | some Ts => exact ⟨Ts, rfl⟩
  all_goals exact ⟨[], by rw [tcL]⟩
end

end Inox.Joined
