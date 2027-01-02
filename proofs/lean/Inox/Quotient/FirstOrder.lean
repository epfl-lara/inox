/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Guarded
public import Inox.Quotient.Same
public import Inox.Joined.BoolRes
import all Inox.Semantics

@[expose] public section


/-!
# First-order invariants don't hang on what is assumed

The condition on invariants of `Inox/Quotient/Same.lean`, and that on the predicates that refine the
fields of data (`FieldOk`), hold of those that are first-order (`FirstOrder`): their bodies, and those of the functions that they call, don't build or
apply functions, build or assume propositions, or call uninterpreted functions, and give sets, bags
and maps types without parameters. What a value of a field holds doesn't matter, as these bodies
don't apply it. Their evaluation then consults no answer, and has the same result in type
environments that give types the same erasure (`eval_fo`). The bodies that end in a Boolean operator
have Boolean results (`eval_boolean`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv
open Inox.Semantics.Intended (resolveT resolveA)

mutual
/-- Types without parameters and refinements. -/
def closedT : Ty → Bool
  | .TupleType ts | .ADTType _ ts => closedA ts
  | .SetType t | .BagType t => closedT t
  | .MapType t u => closedT t && closedT u
  | .FunctionType ts u => closedA ts && closedT u
  | .TypeParameter _ | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => false
  | _ => true
def closedA : List Ty → Bool
  | [] => true
  | t :: ts => closedT t && closedA ts
end

mutual
theorem closed_resolve {tys : List TypeBinding} : ∀ {t : Ty}, closedT t = true → resolveT tys t = t
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [closedT] at h; rw [resolveT, closed_resolveA h]
  | .SetType t, h | .BagType t, h => by simp only [closedT] at h; rw [resolveT, closed_resolve h]
  | .MapType t u, h => by
    simp only [closedT, Bool.and_eq_true] at h; rw [resolveT, closed_resolve h.1, closed_resolve h.2]
  | .FunctionType ts u, h => by
    simp only [closedT, Bool.and_eq_true] at h; rw [resolveT, closed_resolveA h.1, closed_resolve h.2]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [closedT] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by unfold resolveT; rfl
theorem closed_resolveA {tys : List TypeBinding} : ∀ {ts : List Ty}, closedA ts = true →
    resolveA tys ts = ts
  | [], _ => by rw [resolveA]
  | t :: ts, h => by
    simp only [closedA, Bool.and_eq_true] at h
    rw [resolveA, closed_resolve h.1, closed_resolveA h.2]
end

mutual
/-- First-order expressions that call functions of `S`, and build values with constructors of `C`. -/
def foE (S C : Id → Bool) : Expr → Bool
  | .Assume a b | .Let _ a b | .Equals a b | .Implies a b | .StringConcat a b | .Plus a b
  | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b
  | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b
  | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b
  | .FPMax a b | .FPMin a b | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b => foE S C a && foE S C b
  | .Variable _ | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _
  | .FractionLiteral _ _ | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _
  | .UnitLiteral | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => true
  | .FunctionInvocation a _ b => S a && foEs S C b
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c
  | .FPDiv a b c | .MapUpdated a b c | .MapMerge a b c => foE S C a && foE S C b && foE S C c
  | .ADT c _ a => C c && foEs S C a
  | .And a | .Or a | .Tuple a => foEs S C a
  | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a | .UMinus a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a
  | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a
  | .FPFromBinary _ _ a | .FPToReal a | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a
  | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a
  | .TupleSelect a _ => foE S C a
  | .FPFMA a b c d => foE S C a && foE S C b && foE S C c && foE S C d
  | .FiniteSet a b => foEs S C a && closedT b
  | .FiniteBag a b => foPs S C a && closedT b
  | .FiniteMap a b c d => foPs S C a && foE S C b && closedT c && closedT d
  | _ => false
def foEs (S C : Id → Bool) : List Expr → Bool
  | [] => true
  | e :: es => foE S C e && foEs S C es
def foPs (S C : Id → Bool) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => foE S C a && foE S C b && foPs S C es
end

theorem foEs_mem {S C : Id → Bool} : ∀ {es : List Expr}, foEs S C es = true → ∀ e ∈ es, foE S C e = true
  | [], _, _, m => by cases m
  | _ :: _, h, e, m => by
    simp only [foEs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact h.1
    · exact foEs_mem h.2 e m

theorem foPs_mem {S C : Id → Bool} : ∀ {es : List ExprPair}, foPs S C es = true →
    ∀ a b, ExprPair.ExprPair a b ∈ es → foE S C a = true ∧ foE S C b = true
  | [], _, _, _, m => by cases m
  | .ExprPair _ _ :: _, h, a, b, m => by
    simp only [foPs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with e | m
    · cases e; exact h.1
    · exact foPs_mem h.2 a b m

/-- Expressions whose results are Booleans, where those of the functions of `B` are. -/
def boolE (B : Id → Bool) : Expr → Bool
  | .BooleanLiteral _ | .And _ | .Or _ | .Not _ | .Implies _ _ | .Equals _ _ | .LessThan _ _
  | .GreaterThan _ _ | .LessEquals _ _ | .GreaterEquals _ _ | .IsConstructor _ _
  | .ElementOfSet _ _ | .SubsetOf _ _ => true
  | .Let _ _ b | .Assume _ b => boolE B b
  | .IfExpr _ a b => boolE B a && boolE B b
  | .FunctionInvocation f _ _ => B f
  | _ => false

/-- The invariant of the sort of a constructor, if it has one, is in `S`. -/
def invIn (P : Program) (S : Id → Bool) (c : Id) : Bool :=
  match lookup_ctor (ctors P) c with
  | .Ok (.Constructor _ s _) =>
    match lookup_sort (sorts P) s with
    | .Ok (.Sort _ _ (some f) _) => S f
    | _ => true
  | _ => true

/-- The invariant of the sort of a constructor, if it has one, is in `S` and gives Booleans (`boolInv`), so
that building a value asks nothing of the assumptions of propositions. -/
def invInB (P : Program) (S : Id → Bool) (c : Id) : Bool :=
  match lookup_ctor (ctors P) c with
  | .Ok (.Constructor _ s _) =>
    match lookup_sort (sorts P) s with
    | .Ok (.Sort _ _ (some f) _) => S f && Inox.Joined.boolInv (funs P) f
    | _ => true
  | _ => true

/-- The functions of `B` have Boolean results. -/
def Bools (P : Program) (B : Id → Bool) : Prop := ∀ f g xs ps pt r b, B f = true →
  lookup_fun (funs P) f = .Ok (.FunDef g xs ps pt r b) → boolE B b = true

/-- The functions of `S` are first-order: their bodies only call functions of `S`, and only build
values of sorts whose invariants are in `S` and give Booleans. -/
def FirstOrder (P : Program) (S : Id → Bool) : Prop := ∀ f g xs ps pt r b, S f = true →
  lookup_fun (funs P) f = .Ok (.FunDef g xs ps pt r b) → foE S (invInB P S) b = true

/-! ## Evaluation -/

section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {n : Int} {t t' : List TypeBinding}

/-- The expression has the same result in two type environments and with two sets of answers. -/
def EqE (O : Oracle) (qa qa' : Question → Bool) (P : Program) (n : Int) (t t' : List TypeBinding)
    (e : Expr) : Prop :=
  ∀ vs, eval_with O qa P true n (.Env t vs) e = eval_with O qa' P true n (.Env t' vs) e

theorem fo_bool {e : Expr} (H : EqE O qa qa' P n t t' e) (vs : List Binding) :
    eval_bool_with O qa P true n (.Env t vs) e = eval_bool_with O qa' P true n (.Env t' vs) e := by
  rw [eval_bool_with, eval_bool_with, H]

theorem fo_int {e : Expr} (H : EqE O qa qa' P n t t' e) (vs : List Binding) :
    eval_int_with O qa P true n (.Env t vs) e = eval_int_with O qa' P true n (.Env t' vs) e := by
  rw [eval_int_with, eval_int_with, H]

theorem fo_rm {e : Expr} (H : EqE O qa qa' P n t t' e) (vs : List Binding) :
    eval_rm_with O qa P true n (.Env t vs) e = eval_rm_with O qa' P true n (.Env t' vs) e := by
  rw [eval_rm_with, eval_rm_with, H]

theorem fo_string {e : Expr} (H : EqE O qa qa' P n t t' e) (vs : List Binding) :
    eval_string_with O qa P true n (.Env t vs) e = eval_string_with O qa' P true n (.Env t' vs) e := by
  rw [eval_string_with, eval_string_with, H]

theorem fo_set {e : Expr} (H : EqE O qa qa' P n t t' e) (vs : List Binding) :
    eval_set_with O qa P true n (.Env t vs) e = eval_set_with O qa' P true n (.Env t' vs) e := by
  rw [eval_set_with, eval_set_with, H]

theorem fo_bag {e : Expr} (H : EqE O qa qa' P n t t' e) (vs : List Binding) :
    eval_bag_with O qa P true n (.Env t vs) e = eval_bag_with O qa' P true n (.Env t' vs) e := by
  rw [eval_bag_with, eval_bag_with, H]

theorem fo_list : ∀ {es : List Expr}, (∀ e ∈ es, EqE O qa qa' P n t t' e) → ∀ vs,
    eval_list_with O qa P true n (.Env t vs) es = eval_list_with O qa' P true n (.Env t' vs) es
  | [], _, vs => by rw [eval_list_with, eval_list_with]
  | e :: es, H, vs => by
    rw [eval_list_with, eval_list_with, H e (.head _) vs, fo_list fun a h => H a (.tail _ h)]

theorem fo_and : ∀ {es : List Expr}, (∀ e ∈ es, EqE O qa qa' P n t t' e) → ∀ vs,
    eval_and_with O qa P true n (.Env t vs) es = eval_and_with O qa' P true n (.Env t' vs) es
  | [], _, vs => by rw [eval_and_with, eval_and_with]
  | e :: es, H, vs => by
    rw [eval_and_with, eval_and_with, fo_bool (H e (.head _)) vs, fo_and fun a h => H a (.tail _ h)]

theorem fo_or : ∀ {es : List Expr}, (∀ e ∈ es, EqE O qa qa' P n t t' e) → ∀ vs,
    eval_or_with O qa P true n (.Env t vs) es = eval_or_with O qa' P true n (.Env t' vs) es
  | [], _, vs => by rw [eval_or_with, eval_or_with]
  | e :: es, H, vs => by
    rw [eval_or_with, eval_or_with, fo_bool (H e (.head _)) vs, fo_or fun a h => H a (.tail _ h)]

theorem fo_bags : ∀ {es : List ExprPair}, (∀ a b, ExprPair.ExprPair a b ∈ es →
    EqE O qa qa' P n t t' a ∧ EqE O qa qa' P n t t' b) → ∀ vs acc,
    eval_bag_entries_with O qa P true n (.Env t vs) acc es =
      eval_bag_entries_with O qa' P true n (.Env t' vs) acc es
  | [], _, vs, acc => by rw [eval_bag_entries_with, eval_bag_entries_with]
  | .ExprPair a b :: es, H, vs, acc => by
    have h := H a b (.head _)
    rw [eval_bag_entries_with, eval_bag_entries_with, h.1, fo_int h.2]
    simp only [fo_bags fun a b h => H a b (.tail _ h)]

theorem fo_maps : ∀ {es : List ExprPair}, (∀ a b, ExprPair.ExprPair a b ∈ es →
    EqE O qa qa' P n t t' a ∧ EqE O qa qa' P n t t' b) → ∀ vs acc,
    eval_map_entries_with O qa P true n (.Env t vs) acc es =
      eval_map_entries_with O qa' P true n (.Env t' vs) acc es
  | [], _, vs, acc => by rw [eval_map_entries_with, eval_map_entries_with]
  | .ExprPair a b :: es, H, vs, acc => by
    have h := H a b (.head _)
    rw [eval_map_entries_with, eval_map_entries_with, h.1, h.2]
    simp only [fo_maps fun a b h => H a b (.tail _ h)]

variable (hO : O.SoundRest) {S B : Id → Bool} (hP : FirstOrder P S)
include hO hP

omit hO in
/-- The calls of the functions of `S`. -/
theorem fo_call (hpred : 0 < n → ∀ {t t'}, SameEr t t' → ∀ e, foE S (invInB P S) e = true →
      EqE O qa qa' P (n - 1) t t' e) {f : Id} (hf : S f = true) {tps tps' : List Ty}
    (h : erase_all (resolveA t tps) = erase_all (resolveA t' tps')) (vs : List Value) :
    call_with O qa P true n f tps t vs = call_with O qa' P true n f tps' t' vs := by
  rw [call_with, call_with]
  split
  · rfl
  cases P with
  | Program fs cs ss is eqm ft =>
  cases hl : lookup_fun fs f with
  | Ok d =>
    obtain ⟨g, xs, ps, pt, r, b⟩ := d
    dsimp only
    split
    · exact hpred (by omega) (fun ts => by rw [erase_bindA, h, ← erase_bindA]) b
        (hP f g xs ps pt r b hf hl) _
    all_goals rfl
  | _ => rfl

theorem fo_construct (hpred : 0 < n → ∀ {t t'}, SameEr t t' → ∀ e, foE S (invInB P S) e = true →
      EqE O qa qa' P (n - 1) t t' e) (h : SameEr t t') {c : Id} (hc : invInB P S c = true)
    (tps : List Ty) (vs : List Binding) (xs : List Value) :
    construct_with O qa P true n (.Env t vs) c tps xs =
      construct_with O qa' P true n (.Env t' vs) c tps xs := by
  have hf : ∀ f, S f = true → ∀ us, call_with O qa P true n f tps t us =
      call_with O qa' P true n f tps t' us := fun f hf us => fo_call hP hpred hf (h tps) us
  rw [construct_with, construct_with]
  simp only [env_types, Intended.soundRest_resolve_all_eq hO, h tps]
  cases P with
  | Program fs cs ss is eqm ft =>
  dsimp only
  split
  · next hk =>
    split
    split
    · rfl
    · next hs =>
      have hc' := hc
      simp only [invInB, ctors, sorts, funs, hk, hs, Bool.and_eq_true] at hc'
      rw [hf _ hc'.1]
      split
      · next holds heq =>
        obtain ⟨b, rfl⟩ := Inox.Joined.boolInv_call_with hc'.2 heq
        cases b <;> rfl
      all_goals rfl
    all_goals rfl
  all_goals rfl

theorem eval_fo_step (hpred : 0 < n → ∀ {t t'}, SameEr t t' → ∀ e, foE S (invInB P S) e = true →
      EqE O qa qa' P (n - 1) t t' e) (h : SameEr t t') : ∀ e, foE S (invInB P S) e = true →
        EqE O qa qa' P n t t' e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → foE S (invInB P S) e = true → EqE O qa qa' P n t t' e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs hf vs
    have each : ∀ es : List Expr, sizeOf es < s → foEs S (invInB P S) es = true →
        ∀ e ∈ es, EqE O qa qa' P n t t' e := fun es hes hf e he =>
      ih e (by have := List.sizeOf_lt_of_mem he; omega) (foEs_mem hf e he)
    have pair : ∀ es : List ExprPair, sizeOf es < s → foPs S (invInB P S) es = true →
        ∀ a b, ExprPair.ExprPair a b ∈ es → EqE O qa qa' P n t t' a ∧ EqE O qa qa' P n t t' b :=
      fun es hes hf a b hm => by
        have := List.sizeOf_lt_of_mem hm
        simp only [ExprPair.ExprPair.sizeOf_spec] at this
        exact ⟨ih a (by omega) (foPs_mem hf a b hm).1, ih b (by omega) (foPs_mem hf a b hm).2⟩
    have he : ∀ e : Expr, sizeOf e < s → foE S (invInB P S) e = true → ∀ vs,
        eval_with O qa P true n (.Env t vs) e = eval_with O qa' P true n (.Env t' vs) e := ih
    have hL := fun es h1 h2 => fo_list (each es h1 h2)
    have hA := fun es h1 h2 => fo_and (each es h1 h2)
    have hR := fun es h1 h2 => fo_or (each es h1 h2)
    have hBE := fun es h1 h2 => fo_bags (pair es h1 h2)
    have hME := fun es h1 h2 => fo_maps (pair es h1 h2)
    have hb := fun e h1 h2 => fo_bool (ih e h1 h2)
    have hi := fun e h1 h2 => fo_int (ih e h1 h2)
    have hr := fun e h1 h2 => fo_rm (ih e h1 h2)
    have hst := fun e h1 h2 => fo_string (ih e h1 h2)
    have hse := fun e h1 h2 => fo_set (ih e h1 h2)
    have hbg := fun e h1 h2 => fo_bag (ih e h1 h2)
    have hc := fun f (hf : S f = true) tps us => fo_call hP hpred hf (h tps) us
    have hK := fun c (hc : invInB P S c = true) => fo_construct hO hP hpred h hc
    have hT := fun u (hu : closedT u = true) => (closed_resolve (tys := t) hu).trans
      (closed_resolve (tys := t') hu).symm
    cases e <;> simp only [foE, Bool.and_eq_true, Bool.false_eq_true] at hf <;> simp at hs <;>
      rw [eval_with, eval_with] <;>
      simp (disch := first | omega | simp only [hf]) only [env_bind, env_vars, env_types, he, hL, hA,
        hR, hBE, hME, hb, hi, hr, hst, hse, hbg, hc, hK, Intended.soundRest_resolve_eq hO, hT]

theorem eval_fo_k : ∀ (k : Nat) (n : Int), n.toNat ≤ k → ∀ {t t'}, SameEr t t' → ∀ e,
    foE S (invInB P S) e = true → EqE O qa qa' P n t t' e
  | 0, _, hk => fun h => eval_fo_step hO hP (fun hn => absurd hk (by omega)) h
  | k + 1, n, hk => fun h => eval_fo_step hO hP (fun _ => eval_fo_k k (n - 1) (by omega)) h

/-- First-order expressions have the same results whatever is assumed, in type environments that give
types the same erasure. -/
theorem eval_fo (h : SameEr t t') {e : Expr} (he : foE S (invInB P S) e = true) : EqE O qa qa' P n t t' e :=
  eval_fo_k hO hP _ n (Nat.le_refl _) h e he

omit hO hP in
theorem call_boolean (hB : Bools P B) (hpred : 0 < n → ∀ e env r, boolE B e = true →
      eval_with O qa P true (n - 1) env e = .Ok r → ∃ b, r = .BoolV b) {f : Id} (hf : B f = true)
    {tps : List Ty} {vs : List Value} {r : Value}
    (h : call_with O qa P true n f tps t vs = .Ok r) : ∃ b, r = .BoolV b := by
  rw [call_with] at h
  split at h
  · cases h
  cases P with
  | Program fs cs ss is eqm ft =>
  dsimp only at h
  split at h
  · next d hl =>
    obtain ⟨g, xs, ps, pt, u, b⟩ := d
    dsimp only at h
    split at h
    · exact hpred (by omega) b _ r (hB f g xs ps pt u b hf hl) h
    all_goals cases h
  all_goals cases h

omit hO hP in
theorem and_boolean {env : Env} : ∀ {es : List Expr} {r : Value},
    eval_and_with O qa P true n env es = .Ok r → ∃ b, r = .BoolV b
  | [], _, h => by rw [eval_and_with] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, _, h => by
    rw [eval_and_with] at h
    split at h
    · split at h
      · exact and_boolean h
      · cases h; exact ⟨_, rfl⟩
    all_goals cases h

omit hO hP in
theorem or_boolean {env : Env} : ∀ {es : List Expr} {r : Value},
    eval_or_with O qa P true n env es = .Ok r → ∃ b, r = .BoolV b
  | [], _, h => by rw [eval_or_with] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, _, h => by
    rw [eval_or_with] at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact or_boolean h
    all_goals cases h

omit hO hP in
theorem eval_boolean_step (hB : Bools P B) (hpred : 0 < n → ∀ e env r, boolE B e = true →
      eval_with O qa P true (n - 1) env e = .Ok r → ∃ b, r = .BoolV b) : ∀ (e : Expr) (env : Env)
    (r : Value), boolE B e = true → eval_with O qa P true n env e = .Ok r → ∃ b, r = .BoolV b
  | .Let _ _ b, env, r, hb, h | .Assume _ b, env, r, hb, h => by
    simp only [boolE] at hb
    rw [eval_with] at h
    repeat' split at h
    all_goals first | (cases h) | exact eval_boolean_step hB hpred b _ r hb h
  | .IfExpr _ a b, env, r, hb, h => by
    simp only [boolE, Bool.and_eq_true] at hb
    rw [eval_with] at h
    repeat' split at h
    all_goals first
      | (cases h)
      | exact eval_boolean_step hB hpred a _ r hb.1 ‹_›
      | exact eval_boolean_step hB hpred b _ r hb.2 ‹_›
  | .FunctionInvocation f tps es, env, r, hb, h => by
    simp only [boolE] at hb
    rw [eval_with] at h
    split at h
    · exact call_boolean hB hpred hb h
    all_goals cases h
  | .And _, env, r, _, h => by rw [eval_with] at h; exact and_boolean h
  | .Or _, env, r, _, h => by rw [eval_with] at h; exact or_boolean h
  | .BooleanLiteral _, env, r, _, h | .Not _, env, r, _, h | .Implies _ _, env, r, _, h
  | .Equals _ _, env, r, _, h | .LessThan _ _, env, r, _, h | .GreaterThan _ _, env, r, _, h
  | .LessEquals _ _, env, r, _, h | .GreaterEquals _ _, env, r, _, h
  | .IsConstructor _ _, env, r, _, h | .ElementOfSet _ _, env, r, _, h
  | .SubsetOf _ _, env, r, _, h => by
    rw [eval_with] at h
    repeat' split at h
    all_goals first | cases h; done | (cases h; exact ⟨_, rfl⟩)
termination_by e => sizeOf e

omit hO hP in
theorem eval_boolean_k (hB : Bools P B) : ∀ (k : Nat) (n : Int), n.toNat ≤ k → ∀ (e : Expr) (env : Env) (r : Value),
    boolE B e = true → eval_with O qa P true n env e = .Ok r → ∃ b, r = .BoolV b
  | 0, _, hk => eval_boolean_step hB fun hn => absurd hk (by omega)
  | k + 1, n, hk => eval_boolean_step hB fun _ => eval_boolean_k hB k (n - 1) (by omega)

omit hO hP in
/-- The expressions of `boolE` have Boolean results. -/
theorem eval_boolean (hB : Bools P B) {e : Expr} {env : Env} {r : Value} (he : boolE B e = true)
    (h : eval_with O qa P true n env e = .Ok r) : ∃ b, r = .BoolV b :=
  eval_boolean_k hB _ n (Nat.le_refl _) e env r he h

/-- The calls of a first-order function with Boolean results have the same whatever is assumed. -/
theorem FirstOrder.calls (hB : Bools P B) {f : Id} (h1 : S f = true) (h2 : B f = true) (θ : List Ty) (v : Value) :
    CallsAlike O P f θ v := by
  intro qa qa' n tps tps' tys tys' r e e' h
  simp only [Intended.soundRest_resolve_all_eq hO] at e e'
  obtain ⟨b, rfl⟩ := call_boolean hB (fun _ e env r he h => eval_boolean hB he h) h2 h
  refine ⟨b, n, rfl, ?_⟩
  rw [← h]
  exact (fo_call hP (fun _ _ _ h e he => eval_fo hO hP h he) h1 (e.trans e'.symm) [v]).symm

/-- A first-order function accepts the same values whatever is assumed. -/
theorem FirstOrder.taken {f : Id} (h1 : S f = true) (θ : List Ty) (v : Value) :
    CallsTaken O P f θ v := by
  intro qa qa' n tps tps' tys tys' r e e' h hr
  simp only [Intended.soundRest_resolve_all_eq hO] at e e'
  refine ⟨r, n, ?_, hr⟩
  rw [← h]
  exact (fo_call hP (fun _ _ _ h e he => eval_fo hO hP h he) h1 (e.trans e'.symm) [v]).symm

theorem FirstOrder.invDet (hB : Bools P B) (hI : ∀ s n xs f eq,
    lookup_sort (sorts P) s = .Ok (.Sort n xs (some f) eq) → S f = true ∧ B f = true)
    {W : Id → List Ty → Bool} : InvDet O P W := by
  intro s θ c k fs n ys f eq xs args tys _ _ _ hl _ _ _ _
  have h := hI _ _ _ _ _ hl
  have h : CallsAlike O P f θ (.ADTV c θ xs) := by
    intro _ _ _ _ _ _ _ _
    exact hP.calls hO hB h.1 h.2 θ _
  intro _ _ _ _ _ _ _
  exact h.same

theorem FirstOrder.invAlike (hI : ∀ s n xs f eq,
    lookup_sort (sorts P) s = .Ok (.Sort n xs (some f) eq) → S f = true)
    {D : Rules} {Rep : Id → List Ty → Value → Prop}
    {Te : List TypeBinding → List TypeBinding → Prop} : InvAlike D O P Rep Te := by
  intro c k s fs n ys f eq θ xs _ hl _
  have h := hI _ _ _ _ _ hl
  intro _ _ _ _ _ _ _ _
  exact hP.taken hO h θ _

end


end Inox.Quotient
