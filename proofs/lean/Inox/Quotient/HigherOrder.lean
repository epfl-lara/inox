/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Alike
public import Inox.Quotient.FirstOrder
import all Inox.Semantics

@[expose] public section


/-!
# Evaluation that doesn't hang on what is assumed

The results of expressions that don't assume propositions and don't call uninterpreted functions,
and that only call functions whose bodies are such expressions (`Clean`), don't depend on the
oracle, on types, or on whether assumptions are checked (`eval_vr`). They may build and apply
functions, as invariants that call `forall` on a list do, and build propositions.

The custom equalities of sorts are called without checking assumptions, so that their bodies may
have some.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Joined
open Inox.Equivalent (RR scalar)

/-- A key type of `infKey` erases to the same type with its type parameters resolved. -/
theorem erase_resolveT_infKey {tenv : List TypeBinding} : ∀ {t : Ty}, infKey t = true →
    erase (Intended.resolveT tenv t) = erase t
  | .RefinementType x u p, h => by
    rw [Intended.resolveT]; simp only [infKey, erase] at h ⊢
    exact erase_resolveT_infKey (t := u) h
  | .IntegerType, _ | .RealType, _ | .StringType, _ => by unfold Intended.resolveT; rfl
  | .BooleanType, h | .UnitType, h | .RoundingModeType, h | .BVType _ _, h | .CharType, h
  | .FPType _ _, h | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [infKey, erase] at h

/-- A key type of `keyT` erases to the same type with its type parameters resolved. -/
theorem erase_resolveT_keyT {tenv : List TypeBinding} {t : Ty} (h : keyT t = true) :
    erase (Intended.resolveT tenv t) = erase t := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact erase_resolveT_infKey h
  · exact erase_resolveT_finTy h

mutual
/-- Expressions that call functions of `S`, and don't call uninterpreted functions. With `g`, they
don't assume propositions either. -/
def hoE (g : Bool) (S K : Id → Bool) : Expr → Bool
  | .Assume a b | .Let _ a b | .Equals a b | .Implies a b | .StringConcat a b | .Plus a b
  | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b
  | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b
  | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b
  | .FPMax a b | .FPMin a b | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b => hoE g S K a && hoE g S K b
  | .Variable _ | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _
  | .FractionLiteral _ _ | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _
  | .UnitLiteral | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => true
  | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ | .Forall _ _ => true
  | .Lambda _ b => hoE g S K b
  | .Application a b => hoE g S K a && hoEs g S K b
  | .PropAssume _ b => !g && hoE g S K b
  | .UninterpretedCall _ _ _ => false
  | .FunctionInvocation a _ b => S a && hoEs g S K b
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c
  | .FPDiv a b c | .MapUpdated a b c | .MapMerge a b c => hoE g S K a && hoE g S K b && hoE g S K c
  | .ADT c _ a => (!g || K c) && hoEs g S K a
  | .And a | .Or a | .Tuple a => hoEs g S K a
  | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a | .UMinus a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a
  | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a
  | .FPFromBinary _ _ a | .FPToReal a | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a
  | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a
  | .TupleSelect a _ => hoE g S K a
  | .FPFMA a b c d => hoE g S K a && hoE g S K b && hoE g S K c && hoE g S K d
  | .FiniteSet a _ => hoEs g S K a
  | .FiniteBag a _ => hoPs g S K a
  | .FiniteMap a b k _ => hoPs g S K a && hoE g S K b && keyT k
def hoEs (g : Bool) (S K : Id → Bool) : List Expr → Bool
  | [] => true
  | e :: es => hoE g S K e && hoEs g S K es
def hoPs (g : Bool) (S K : Id → Bool) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => hoE g S K a && hoE g S K b && hoPs g S K es
end

theorem hoEs_mem {g : Bool} {S : Id → Bool} : ∀ {es : List Expr}, hoEs g S K es = true → ∀ e ∈ es, hoE g S K e = true
  | [], _, _, m => by cases m
  | _ :: _, h, e, m => by
    simp only [hoEs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact h.1
    · exact hoEs_mem h.2 e m

theorem hoPs_mem {g : Bool} {S : Id → Bool} : ∀ {es : List ExprPair}, hoPs g S K es = true →
    ∀ a b, ExprPair.ExprPair a b ∈ es → hoE g S K a = true ∧ hoE g S K b = true
  | [], _, _, _, m => by cases m
  | .ExprPair _ _ :: _, h, a, b, m => by
    simp only [hoPs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with e | m
    · cases e; exact h.1
    · exact hoPs_mem h.2 a b m

/-- The invariants of the sorts are functions of `S`, whose bodies only call functions of `S`. -/
structure Clean (P : Program) (g : Bool) (S K : Id → Bool) : Prop where
  inv : ∀ s n xs f eq, lookup_sort (sorts P) s = .Ok (.Sort n xs (some f) eq) → S f = true
  body : ∀ f h xs ps pt r b, S f = true → lookup_fun (funs P) f = .Ok (.FunDef h xs ps pt r b) →
    hoE g S K b = true
  /-- With `g`, the constructors of `K` are of sorts whose invariants, if any, never give
  propositions to guarded evaluation, which would decide them with the oracle. -/
  ctor : g = true → ∀ c c' s fs, K c = true → lookup_ctor (ctors P) c = .Ok (.Constructor c' s fs) →
    ∀ m xs f eq, lookup_sort (sorts P) s = .Ok (.Sort m xs (some f) eq) →
      ∀ (O : Oracle) qa n tps t vs p e, call_with O qa P true n f tps t vs ≠ .Ok (.PropV p e)

/-! ## Environments -/

section
variable {R : Value → Value → Prop}

theorem renv_lookup (x : Id) : ∀ {vs ws : List Binding}, REnv R vs ws →
    RR R (lookup_var vs x) (lookup_var ws x)
  | _, _, .nil => trivial
  | _, _, .cons h t => by
    simp only [lookup_var]; exact rr_dite (fun _ => h) fun _ => renv_lookup x t

theorem renv_trim (e : Expr) : ∀ {vs ws : List Binding} (seen : List Id), REnv R vs ws →
    REnv R (trim_vars e seen vs) (trim_vars e seen ws)
  | _, _, _, .nil => .nil
  | _, _, seen, .cons h t => by
    simp only [trim_vars]
    split
    · exact .cons h (renv_trim e _ t)
    · exact renv_trim e _ t

theorem renv_insert {x : Id} {a b : Value} (hab : R a b) : ∀ {vs ws : List Binding},
    REnv R vs ws → REnv R (insert_binding (.Binding x a) vs) (insert_binding (.Binding x b) ws)
  | _, _, .nil => .cons hab .nil
  | _, _, .cons h t => by
    simp only [insert_binding]
    split
    · exact .cons hab (.cons h t)
    · exact .cons h (renv_insert hab t)

theorem renv_sort : ∀ {vs ws : List Binding}, REnv R vs ws →
    REnv R (sort_bindings vs) (sort_bindings ws)
  | _, _, .nil => .nil
  | _, _, .cons h t => by simp only [sort_bindings]; exact renv_insert h (renv_sort t)

theorem renv_append : ∀ {bs cs vs ws : List Binding}, REnv R bs cs → REnv R vs ws →
    REnv R (append_env bs vs) (append_env cs ws)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h t, h' => .cons h (renv_append t h')

theorem renv_bind_all : ∀ (ids : List Id) {xs ys : List Value}, RVs R xs ys →
    RR (REnv R) (bind_all ids xs) (bind_all ids ys)
  | [], _, _, .nil => REnv.nil
  | [], _, _, .cons _ _ | _ :: _, _, _, .nil => trivial
  | x :: ids, _, _, .cons h t => by
    have := renv_bind_all ids t
    simp only [bind_all]
    revert this
    cases bind_all ids _ <;> cases bind_all ids _ <;> simp only [RR, imp_self]
    exact fun hb => .cons h hb

theorem rvs_nth : ∀ (i : Int) {xs ys : List Value}, RVs R xs ys → RR R (nth xs i) (nth ys i)
  | _, _, _, .nil => trivial
  | _, _, _, .cons h t => by
    simp only [nth]; exact rr_dite (fun _ => h) fun _ => rvs_nth _ t

theorem rvs_select (sel : Id) : ∀ (fs : List Param) {xs ys : List Value}, RVs R xs ys →
    RR R (select_field fs xs sel) (select_field fs ys sel)
  | [], _, _, _ => trivial
  | .Param _ _ :: _, _, _, .nil => trivial
  | .Param _ _ :: fs, _, _, .cons h t => by
    simp only [select_field]; exact rr_dite (fun _ => h) fun _ => rvs_select sel fs t

end

/-! ## Evaluation -/

/-- `VR`, for closures whose bodies are of `hoE`. -/
abbrev VRg (g : Bool) (S K : Id → Bool) : Value → Value → Prop := VR fun b => hoE g S K b = true

section
variable {O O' : Oracle} {P : Program} {g gd gd' : Bool} {S K : Id → Bool} {n : Int}
  {t t' : List TypeBinding} {vs ws : List Binding}

/-- The evaluations of the expression with two oracles, in environments of these types and
values, have related results. -/
def EvA (O O' : Oracle) (P : Program) (g gd gd' : Bool) (S K : Id → Bool) (n : Int) (e : Env) (e' : Env)
    (a : Expr) : Prop := RR (VRg g S K) (eval O P gd n e a) (eval O' P gd' n e' a)

variable {e e' : Env} {a : Expr} {H : Expr → Prop}

theorem vr_strict {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) (f : Value → Result α)
    (hf : ∀ a, scalar a = false → f a = .Stuck) {x y : Value} (h : VR H x y) : RR R (f x) (f y) := by
  rcases vr_scalar_or h with rfl | ⟨h1, h2⟩
  · exact RR.refl hR _
  · rw [hf _ h1, hf _ h2]; exact trivial

theorem eva_int (h : EvA O O' P g gd gd' S K n e e' a) :
    eval_int O P gd n e a = eval_int O' P gd' n e' a := by
  rw [eval_int_bnd, eval_int_bnd]
  exact rr_iff_eq (rr_bnd h fun _ _ h => vr_strict (fun _ => rfl)
    (fun v => match v with | .IntV i => .Ok i | _ => .Stuck)
    (by intro a h; cases a <;> simp_all [scalar]) h)

theorem eva_bool (h : EvA O O' P g gd gd' S K n e e' a) :
    eval_bool O P gd n e a = eval_bool O' P gd' n e' a := by
  rw [eval_bool_bnd, eval_bool_bnd]
  exact rr_iff_eq (rr_bnd h fun _ _ h => vr_strict (fun _ => rfl)
    (fun v => match v with | .BoolV i => .Ok i | _ => .Stuck)
    (by intro a h; cases a <;> simp_all [scalar]) h)

theorem eva_rm (h : EvA O O' P g gd gd' S K n e e' a) :
    eval_rm O P gd n e a = eval_rm O' P gd' n e' a := by
  rw [eval_rm_bnd, eval_rm_bnd]
  exact rr_iff_eq (rr_bnd h fun _ _ h => vr_strict (fun _ => rfl)
    (fun v => match v with | .RoundingModeV i => .Ok i | _ => .Stuck)
    (by intro a h; cases a <;> simp_all [scalar]) h)

theorem eva_string (h : EvA O O' P g gd gd' S K n e e' a) :
    eval_string O P gd n e a = eval_string O' P gd' n e' a := by
  rw [eval_string_bnd, eval_string_bnd]
  exact rr_iff_eq (rr_bnd h fun _ _ h => vr_strict (fun _ => rfl)
    (fun v => match v with | .StringV i => .Ok i | _ => .Stuck)
    (by intro a h; cases a <;> simp_all [scalar]) h)

/-- The results are sets or bags alike. -/
def SetR (H : Expr → Prop) (x y : Value) : Prop :=
  ∃ t u xs ys, x = .SetV t xs ∧ y = .SetV u ys ∧ RVs (VR H) xs ys
def BagR (H : Expr → Prop) (x y : Value) : Prop :=
  ∃ t u xs ys, x = .BagV t xs ∧ y = .BagV u ys ∧ RBs (VR H) xs ys

theorem eva_set (h : EvA O O' P g gd gd' S K n e e' a) :
    RR (SetR fun b => hoE g S K b = true) (eval_set O P gd n e a) (eval_set O' P gd' n e' a) := by
  rw [eval_set_bnd, eval_set_bnd]
  refine rr_bnd h fun x y h => ?_
  cases h <;> first | exact ⟨_, _, _, _, rfl, rfl, ‹_›⟩ | exact trivial | (cases x <;> first | exact trivial | cases ‹scalar _ = true›)

theorem eva_bag (h : EvA O O' P g gd gd' S K n e e' a) :
    RR (BagR fun b => hoE g S K b = true) (eval_bag O P gd n e a) (eval_bag O' P gd' n e' a) := by
  rw [eval_bag_bnd, eval_bag_bnd]
  refine rr_bnd h fun x y h => ?_
  cases h <;> first | exact ⟨_, _, _, _, rfl, rfl, ‹_›⟩ | exact trivial | (cases x <;> first | exact trivial | cases ‹scalar _ = true›)

theorem eva_list : ∀ {es : List Expr}, (∀ a ∈ es, EvA O O' P g gd gd' S K n e e' a) →
    RR (RVs (VRg g S K)) (eval_list O P gd n e es) (eval_list O' P gd' n e' es)
  | [], _ => by rw [eval_list_bnd, eval_list_bnd]; exact RVs.nil
  | a :: es, h => by
    rw [eval_list_bnd, eval_list_bnd]
    exact rr_bnd (h a (.head _)) fun _ _ h1 =>
      rr_bnd (eva_list fun a h' => h a (.tail _ h')) fun _ _ h2 => .cons h1 h2

theorem eva_and : ∀ {es : List Expr}, (∀ a ∈ es, EvA O O' P g gd gd' S K n e e' a) →
    RR (VRg g S K) (eval_and O P gd n e es) (eval_and O' P gd' n e' es)
  | [], _ => by rw [eval_and_bnd, eval_and_bnd]; exact VR.scalar rfl
  | a :: es, h => by
    rw [eval_and_bnd, eval_and_bnd]
    exact rr_eq (eva_bool (h a (.head _))) fun _ =>
      rr_dite (fun _ => eva_and fun a h' => h a (.tail _ h')) fun _ => .scalar rfl

theorem eva_or : ∀ {es : List Expr}, (∀ a ∈ es, EvA O O' P g gd gd' S K n e e' a) →
    RR (VRg g S K) (eval_or O P gd n e es) (eval_or O' P gd' n e' es)
  | [], _ => by rw [eval_or_bnd, eval_or_bnd]; exact VR.scalar rfl
  | a :: es, h => by
    rw [eval_or_bnd, eval_or_bnd]
    exact rr_eq (eva_bool (h a (.head _))) fun _ =>
      rr_dite (fun _ => .scalar rfl) fun _ => eva_or fun a h' => h a (.tail _ h')

/-- Evaluation at the fuel `n` gives related results in related environments. -/
def EvalAt (O O' : Oracle) (P : Program) (g gd gd' : Bool) (S K : Id → Bool) (n : Int) : Prop :=
  ∀ {t t' vs ws} {a : Expr}, hoE g S K a = true → REnv (VRg g S K) vs ws →
    EvA O O' P g gd gd' S K n (.Env t vs) (.Env t' ws) a

section
variable (hP : Clean P g S K) (hpred : 0 < n → EvalAt O O' P g gd gd' S K (n - 1))
include hpred

theorem apply_vr {f f' : Value} {xs ys : List Value} (hf : VRg g S K f f') (hx : RVs (VRg g S K) xs ys) :
    RR (VRg g S K) (apply O P gd n f xs) (apply O' P gd' n f' ys) := by
  rw [apply_bnd, apply_bnd]
  cases hf with
  | clo hb he =>
    dsimp only
    split
    · exact trivial
    · exact rr_bnd (renv_bind_all _ hx) fun _ _ h => hpred (by omega) hb (renv_append h he)
  | scalar h => cases f <;> first | exact trivial | cases h
  | _ => exact trivial

include hP

theorem call_vr {f : Id} (hf : S f = true) {tps tps' : List Ty} {xs ys : List Value}
    (hx : RVs (VRg g S K) xs ys) :
    RR (VRg g S K) (call O P gd n f tps t xs) (call O' P gd' n f tps' t' ys) := by
  rw [call_bnd, call_bnd]
  split
  · exact trivial
  cases P with
  | Program fs cs ss is eqm ft =>
  dsimp only
  cases hl : lookup_fun fs f with
  | Ok d =>
    obtain ⟨h, us, ps, pt, r, b⟩ := d
    simp only [bnd_ok]
    exact rr_bnd (renv_bind_all ps hx) fun _ _ h' =>
      hpred (by omega) (hP.body f h us ps pt r b hf hl) h'
  | _ => exact trivial

omit hP hpred in
theorem rr_bnd_eq {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {r : Result α}
    {s : Result β} {f : α → Result γ} {g : β → Result δ} (h : RR R r s)
    (k : ∀ a b, r = .Ok a → s = .Ok b → R a b → RR S (f a) (g b)) : RR S (bnd r f) (bnd s g) := by
  cases r <;> cases s <;> simp only [RR] at h <;> first | exact trivial | exact k _ _ rfl rfl h

theorem construct_vr (hg : g = false → gd = false ∧ gd' = false) {c : Id} (hK : g = true → K c = true)
    {tps : List Ty} {xs ys : List Value} (hx : RVs (VRg g S K) xs ys) :
    RR (VRg g S K) (construct O P gd n (.Env t vs) c tps xs)
      (construct O' P gd' n (.Env t' ws) c tps ys) := by
  rw [construct_bnd, construct_bnd]
  have hc := fun f (hf : S f = true) xs ys (h : RVs (VRg g S K) xs ys) =>
    call_vr (t := t) (t' := t') hP hpred hf (tps := tps) (tps' := tps) h
  have hi := hP.inv
  have hct := hP.ctor
  cases P with
  | Program fs cs ss is eqm ft =>
  dsimp only [sorts, ctors] at hi hct ⊢
  cases hk : lookup_ctor cs c with
  | Ok k =>
    obtain ⟨c', s, fs'⟩ := k
    simp only [bnd_ok]
    cases hl : lookup_sort ss s with
    | Ok d =>
      obtain ⟨m, us, inv, eq⟩ := d
      simp only [bnd_ok]
      cases inv with
      | none => exact VR.adt hx
      | some f =>
        refine rr_bnd_eq (hc f (hi _ _ _ _ _ hl) _ _ (.cons (.adt hx) .nil)) fun r r' er er' h => ?_
        cases h with
        | scalar h =>
          cases r <;> first
            | exact trivial
            | (simp [scalar] at h; done)
            | (rename_i b; cases b <;> first | exact trivial | exact VR.adt hx)
        | prop =>
          have no : ∀ {Oa : Oracle} {tt : List TypeBinding} {zs : List Value} {p : Expr} {e : Env},
              g = true → call Oa (.Program fs cs ss is eqm ft) true n f tps tt zs ≠ .Ok (.PropV p e) :=
            fun hg' he => hct hg' c c' s fs' (hK hg') hk m us f eq hl _ _ n tps _ _ _ _
              (by rw [call_with_answer_eq]; exact he)
          cases g with
          | false =>
            obtain ⟨rfl, rfl⟩ := hg rfl
            simp only [Bool.false_eq_true, dite_false]
            exact VR.adt hx
          | true =>
            cases gd with
            | true => exact absurd er (no rfl)
            | false =>
              cases gd' with
              | true => exact absurd er' (no rfl)
              | false =>
                simp only [Bool.false_eq_true, dite_false]
                exact VR.adt hx
        | _ => exact trivial
    | _ => exact trivial
  | _ => exact trivial

/-! ## The cases of evaluation -/

omit hP hpred in
theorem rr_dite' {α β : Type} {R : α → β → Prop} {c : Prop} [Decidable c] {x y : Result α}
    {x' y' : Result β} (ha : RR R x x') (hb : RR R y y') :
    RR R (if _h : c then x else y) (if _h : c then x' else y') :=
  rr_dite (fun _ => ha) fun _ => hb

variable (hO : O.SoundRest) (hO' : O'.SoundRest) {H' : Expr → Prop}
  (hC : ∀ {c f tps tps' xs ys}, sort_equality P c = some f → RVs (VRg g S K) xs ys →
    RR (VR H') (call O P false n f tps [] xs) (call O' P false n f tps' [] ys))
include hO hO' hC

omit hP hpred in
theorem eva_bags : ∀ {es : List ExprPair}, (∀ a b, ExprPair.ExprPair a b ∈ es →
    EvA O O' P g gd gd' S K n e e' a ∧ EvA O O' P g gd gd' S K n e e' b) → ∀ {acc acc'},
      RBs (VRg g S K) acc acc' → RR (RBs (VRg g S K)) (eval_bag_entries O P gd n e acc es)
        (eval_bag_entries O' P gd' n e' acc' es)
  | [], _, _, _, ha => by rw [eval_bag_entries_bnd, eval_bag_entries_bnd]; exact ha
  | .ExprPair a b :: es, h, _, _, ha => by
    rw [eval_bag_entries_bnd, eval_bag_entries_bnd]
    have h' := h a b (.head _)
    exact rr_bnd h'.1 fun _ _ h1 => rr_eq (eva_int h'.2) fun _ =>
      rr_bnd (rr_bag_set hO hO' hC h1 ha) fun _ _ h2 =>
        eva_bags (fun a b h' => h a b (.tail _ h')) h2

omit hP hpred in
theorem eva_maps : ∀ {es : List ExprPair}, (∀ a b, ExprPair.ExprPair a b ∈ es →
    EvA O O' P g gd gd' S K n e e' a ∧ EvA O O' P g gd gd' S K n e e' b) → ∀ {acc acc'},
      RMs (VRg g S K) acc acc' → RR (RMs (VRg g S K)) (eval_map_entries O P gd n e acc es)
        (eval_map_entries O' P gd' n e' acc' es)
  | [], _, _, _, ha => by rw [eval_map_entries_bnd, eval_map_entries_bnd]; exact ha
  | .ExprPair a b :: es, h, _, _, ha => by
    rw [eval_map_entries_bnd, eval_map_entries_bnd]
    have h' := h a b (.head _)
    exact rr_bnd h'.1 fun _ _ h1 => rr_bnd h'.2 fun _ _ h2 =>
      rr_bnd (rr_map_put hO hO' hC h1 h2 ha) fun _ _ h3 =>
        eva_maps (fun a b h' => h a b (.tail _ h')) h3

omit hP hpred hO hO' hC in
theorem rr_self {r : Result Value} (h : ∀ v, r = .Ok v → scalar v = true) : RR (VR H) r r := by
  cases r with
  | Ok v => exact .scalar (h v rfl)
  | _ => exact trivial

omit hP hpred hO hO' hC in
theorem vr_strict1 {f : Value → Result Value} (h1 : ∀ a, scalar a = false → f a = .Stuck)
    (hr : ∀ a v, f a = .Ok v → scalar v = true) {a a' : Value} (ha : VR H a a') :
    RR (VR H) (f a) (f a') := by
  rcases vr_scalar_or ha with rfl | ⟨h, h'⟩
  · exact rr_self (hr a)
  · rw [h1 _ h, h1 _ h']; exact trivial

omit hP hpred hO hO' hC in
theorem vr_bnd1 {f : Value → Result Value} {r r' : Result Value} (h : RR (VR H) r r')
    (h1 : ∀ a, scalar a = false → f a = .Stuck) (hr : ∀ a v, f a = .Ok v → scalar v = true) :
    RR (VR H) (bnd r f) (bnd r' f) :=
  rr_bnd h fun _ _ => vr_strict1 h1 hr

omit hP hpred hO hO' hC in
theorem vr_strict2 {f : Value → Value → Result Value} (h1 : ∀ a b, scalar a = false → f a b = .Stuck)
    (h2 : ∀ a b, scalar b = false → f a b = .Stuck) (hr : ∀ a b v, f a b = .Ok v → scalar v = true)
    {a a' b b' : Value} (ha : VR H a a') (hb : VR H b b') : RR (VR H) (f a b) (f a' b') := by
  rcases vr_scalar_or ha with rfl | ⟨h, h'⟩
  · exact vr_strict1 (h2 a) (hr a) hb
  · rw [h1 _ _ h, h1 _ _ h']; exact trivial

omit hP hpred hO hO' hC in
theorem eq_strict2 {α : Type} {f : Value → Value → Result α}
    (h1 : ∀ a b, scalar a = false → f a b = .Stuck) (h2 : ∀ a b, scalar b = false → f a b = .Stuck)
    {a a' b b' : Value} (ha : VR H a a') (hb : VR H b b') : f a b = f a' b' := by
  rcases vr_scalar_or ha with rfl | ⟨h, h'⟩
  · rcases vr_scalar_or hb with rfl | ⟨h, h'⟩
    · rfl
    · rw [h2 _ _ h, h2 _ _ h']
  · rw [h1 _ _ h, h1 _ _ h']

/-- The function is stuck on values that aren't scalars. -/
macro "stuck_tac" : tactic => `(tactic| (
  intros; first
    | (rename_i a h; cases a <;> simp [scalar] at h <;> rfl)
    | (rename_i a b h; cases b <;> simp [scalar] at h <;> cases a <;> rfl)
    | (rename_i a b h; cases a <;> simp [scalar] at h <;> rfl)
    | (rename_i a b h; cases a <;> simp [scalar] at h <;> cases b <;> simp [arith_le, arith_lt])))

/-- The results of the function are scalars. -/
macro "scalar_tac" : tactic => `(tactic| (
  intros
  rename_i h
  (try simp only [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
    arith_neg, bv_binary, bv_cast, fp_class, fp_binary, fp_rel, real, bv] at h)
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)))

set_option maxHeartbeats 4000000 in
theorem eval_vr_step (hg : g = false → gd = false ∧ gd' = false) : EvalAt O O' P g gd gd' S K n := by
  suffices H : ∀ s, ∀ {t t' vs ws} {e : Expr}, sizeOf e < s → hoE g S K e = true →
      REnv (VRg g S K) vs ws → EvA O O' P g gd gd' S K n (.Env t vs) (.Env t' ws) e by
    intro t t' vs ws e he hE; exact H _ (Nat.lt_succ_self _) he hE
  intro s
  induction s with
  | zero => intro _ _ _ _ e hs; omega
  | succ s ih =>
    intro t t' vs ws e hs hf hE
    have he := fun (e : Expr) (h1 : sizeOf e < s) (h2 : hoE g S K e = true) =>
      ih (t := t) (t' := t') h1 h2 hE
    have each : ∀ es : List Expr, sizeOf es < s → hoEs g S K es = true →
        ∀ e ∈ es, EvA O O' P g gd gd' S K n (.Env t vs) (.Env t' ws) e := fun es hes hf e hm =>
      he e (by have := List.sizeOf_lt_of_mem hm; omega) (hoEs_mem hf e hm)
    have pair : ∀ es : List ExprPair, sizeOf es < s → hoPs g S K es = true →
        ∀ a b, ExprPair.ExprPair a b ∈ es → EvA O O' P g gd gd' S K n (.Env t vs) (.Env t' ws) a ∧
          EvA O O' P g gd gd' S K n (.Env t vs) (.Env t' ws) b :=
      fun es hes hf a b hm => by
        have := List.sizeOf_lt_of_mem hm
        simp only [ExprPair.ExprPair.sizeOf_spec] at this
        exact ⟨he a (by omega) (hoPs_mem hf a b hm).1, he b (by omega) (hoPs_mem hf a b hm).2⟩
    have hcap : ∀ e, ∃ vs' ws', capture (.Env t vs) e = .Env t vs' ∧
        capture (.Env t' ws) e = .Env t' ws' ∧ REnv (VRg g S K) vs' ws' :=
      fun e => ⟨_, _, rfl, rfl, renv_sort (renv_trim e [] hE)⟩
    cases e <;> simp only [hoE, Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true] at hf <;>
      simp at hs
    case Plus | Minus | Times | Division | Remainder | Modulo | BVAnd | BVOr | BVXor
        | BVShiftLeft | BVAShiftRight | BVLShiftRight | FPEquals | FPMax | FPMin | FPLessThan
        | FPLessEquals =>
      rename_i a b
      simp only [EvA, eval_bnd_Plus, eval_bnd_Minus, eval_bnd_Times, eval_bnd_Division,
        eval_bnd_Remainder, eval_bnd_Modulo, eval_bnd_BVAnd, eval_bnd_BVOr, eval_bnd_BVXor,
        eval_bnd_BVShiftLeft, eval_bnd_BVAShiftRight, eval_bnd_BVLShiftRight, eval_bnd_FPEquals,
        eval_bnd_FPMax, eval_bnd_FPMin, eval_bnd_FPLessThan, eval_bnd_FPLessEquals]
      refine rr_bnd (he a (by omega) hf.1) fun x x' ha => rr_bnd (he b (by omega) hf.2)
        fun y y' hb => vr_strict2 ?_ ?_ ?_ ha hb <;> first | stuck_tac | scalar_tac
    case FPGreaterThan a b | FPGreaterEquals a b =>
      simp only [EvA, eval_bnd_FPGreaterThan, eval_bnd_FPGreaterEquals]
      refine rr_bnd (he a (by omega) hf.1) fun x x' ha => rr_bnd (he b (by omega) hf.2)
        fun y y' hb => vr_strict2 ?_ ?_ ?_ hb ha <;> first | stuck_tac | scalar_tac
    case LessThan a b | LessEquals a b =>
      simp only [EvA, eval_bnd_LessThan, eval_bnd_LessEquals]
      refine rr_bnd (he a (by omega) hf.1) fun x x' ha => rr_bnd (he b (by omega) hf.2)
        fun y y' hb => rr_eq (eq_strict2 ?_ ?_ ha hb) fun _ => .scalar rfl <;> stuck_tac
    case GreaterThan a b | GreaterEquals a b =>
      simp only [EvA, eval_bnd_GreaterThan, eval_bnd_GreaterEquals]
      refine rr_bnd (he a (by omega) hf.1) fun x x' ha => rr_bnd (he b (by omega) hf.2)
        fun y y' hb => rr_eq (eq_strict2 ?_ ?_ hb ha) fun _ => .scalar rfl <;> stuck_tac
    case UMinus a | BVNot a | BVNarrowingCast a _ | BVWideningCast a _ | BVUnsignedToSigned a
        | BVSignedToUnsigned a | BVToInt a | FPUMinus a | FPAbs a | FPFromBinary _ _ a | FPToReal a
        | FPIsZero a | FPIsInfinite a | FPIsNaN a | FPIsNegative a | FPIsPositive a | FPIsNormal a
        | FPIsSubnormal a =>
      simp only [EvA, eval_bnd_UMinus, eval_bnd_BVNot, eval_bnd_BVNarrowingCast,
        eval_bnd_BVWideningCast, eval_bnd_BVUnsignedToSigned, eval_bnd_BVSignedToUnsigned,
        eval_bnd_BVToInt, eval_bnd_FPUMinus, eval_bnd_FPAbs, eval_bnd_FPFromBinary,
        eval_bnd_FPToReal, eval_bnd_FPIsZero, eval_bnd_FPIsInfinite, eval_bnd_FPIsNaN,
        eval_bnd_FPIsNegative, eval_bnd_FPIsPositive, eval_bnd_FPIsNormal, eval_bnd_FPIsSubnormal]
      refine vr_bnd1 (he a (by omega) hf) ?_ ?_ <;>
        first | stuck_tac | scalar_tac
    case FPAdd r a b | FPSub r a b | FPMul r a b | FPDiv r a b =>
      simp only [EvA, eval_bnd_FPAdd, eval_bnd_FPSub, eval_bnd_FPMul, eval_bnd_FPDiv]
      refine rr_eq (eva_rm (he r (by omega) hf.1.1)) fun m =>
        rr_bnd (he a (by omega) hf.1.2) fun x x' ha => rr_bnd (he b (by omega) hf.2)
          fun y y' hb => vr_strict2 ?_ ?_ ?_ ha hb <;> first | stuck_tac | scalar_tac
    case FPRound r a | Sqrt r a | FPToBV _ _ r a =>
      simp only [EvA, eval_bnd_FPRound, eval_bnd_Sqrt, eval_bnd_FPToBV]
      refine rr_eq (eva_rm (he r (by omega) hf.1)) fun m =>
        vr_bnd1 (he a (by omega) hf.2) ?_ ?_ <;>
          first | stuck_tac | scalar_tac
    case FPCast r a =>
      simp only [EvA, eval_bnd_FPCast]
      refine rr_eq (eva_rm (he r (by omega) hf.1)) fun m =>
        rr_bnd (he a (by omega) hf.2) fun x x' ha => rr_eq ?_ fun _ => .scalar rfl
      rcases vr_scalar_or ha with rfl | ⟨h, h'⟩
      · rfl
      · cases x <;> simp [scalar] at h <;> cases x' <;> simp [scalar] at h' <;> rfl
    case FPFMA r a b c =>
      simp only [EvA, eval_bnd_FPFMA]
      refine rr_eq (eva_rm (he r (by omega) hf.1.1.1)) fun m =>
        rr_bnd (he a (by omega) hf.1.1.2) fun x x' ha => rr_bnd (he b (by omega) hf.1.2)
          fun y y' hb => rr_bnd (he c (by omega) hf.2) fun z z' hc => ?_
      rcases vr_scalar_or ha with rfl | ⟨h, h'⟩
      · cases x
        case FPV =>
          rcases vr_scalar_or hb with rfl | ⟨h, h'⟩
          · cases y
            case FPV =>
              rcases vr_scalar_or hc with rfl | ⟨h, h'⟩
              · exact rr_self (by scalar_tac)
              · cases z <;> simp [scalar] at h <;> cases z' <;> simp [scalar] at h' <;> exact trivial
            all_goals exact trivial
          · cases y <;> simp [scalar] at h <;> cases y' <;> simp [scalar] at h' <;> exact trivial
        all_goals exact trivial
      · cases x <;> simp [scalar] at h <;> cases x' <;> simp [scalar] at h' <;> exact trivial
    case IntToBV w sg a =>
      simp only [EvA, eval_bnd_IntToBV]
      exact rr_eq (eva_int (he a (by omega) hf)) fun i => rr_self (by scalar_tac)
    case CharLiteral | BVLiteral | IntegerLiteral | FPLiteral | BooleanLiteral | StringLiteral
        | UnitLiteral | RoundNearestTiesToEven | RoundNearestTiesToAway | RoundTowardPositive
        | RoundTowardNegative | RoundTowardZero =>
      simp only [EvA, eval_bnd_CharLiteral, eval_bnd_BVLiteral, eval_bnd_IntegerLiteral,
        eval_bnd_FPLiteral, eval_bnd_BooleanLiteral, eval_bnd_StringLiteral, eval_bnd_UnitLiteral,
        eval_bnd_RoundNearestTiesToEven, eval_bnd_RoundNearestTiesToAway,
        eval_bnd_RoundTowardPositive, eval_bnd_RoundTowardNegative, eval_bnd_RoundTowardZero]
      exact VR.scalar rfl
    case FractionLiteral =>
      simp only [EvA, eval_bnd_FractionLiteral]
      exact rr_self (by scalar_tac)
    case Error => simp only [EvA, eval_bnd_Error]; exact trivial
    case Not a =>
      simp only [EvA, eval_bnd_Not]
      exact rr_eq (eva_bool (he a (by omega) hf)) fun _ => .scalar rfl
    case StringLength a =>
      simp only [EvA, eval_bnd_StringLength]
      exact rr_eq (eva_string (he a (by omega) hf)) fun _ => .scalar rfl
    case StringConcat a b =>
      simp only [EvA, eval_bnd_StringConcat]
      exact rr_eq (eva_string (he a (by omega) hf.1)) fun _ =>
        rr_eq (eva_string (he b (by omega) hf.2)) fun _ => .scalar rfl
    case SubString a b c =>
      simp only [EvA, eval_bnd_SubString]
      exact rr_eq (eva_string (he a (by omega) hf.1.1)) fun _ =>
        rr_eq (eva_int (he b (by omega) hf.1.2)) fun _ =>
          rr_eq (eva_int (he c (by omega) hf.2)) fun _ => rr_dite' (.scalar rfl) (.scalar rfl)
    case Implies a b =>
      simp only [EvA, eval_bnd_Implies]
      exact rr_eq (eva_bool (he a (by omega) hf.1)) fun _ =>
        rr_dite' (rr_eq (eva_bool (he b (by omega) hf.2)) fun _ => .scalar rfl) (.scalar rfl)
    case And es => simp only [EvA, eval_bnd_And]; exact eva_and (each es (by omega) hf)
    case Or es => simp only [EvA, eval_bnd_Or]; exact eva_or (each es (by omega) hf)
    case IfExpr a b c =>
      simp only [EvA, eval_bnd_IfExpr]
      exact rr_eq (eva_bool (he a (by omega) hf.1.1)) fun _ =>
        rr_dite' (he b (by omega) hf.1.2) (he c (by omega) hf.2)
    case Assume a b =>
      simp only [EvA, eval_bnd_Assume]
      exact rr_eq (eva_bool (he a (by omega) hf.1)) fun _ => rr_dite' (he b (by omega) hf.2) trivial
    case PropAssume a b =>
      obtain ⟨rfl, rfl⟩ := hg hf.1
      simp only [EvA, eval_bnd_PropAssume, Bool.false_eq_true, dite_false]
      exact he b (by omega) hf.2
    case Variable x => simp only [EvA, eval_bnd_Variable, env_vars]; exact renv_lookup x hE
    case Let x a b =>
      simp only [EvA, eval_bnd_Let, env_bind]
      exact rr_bnd (he a (by omega) hf.1) fun _ _ h => ih (by omega) hf.2 (.cons h hE)
    case Lambda ps b =>
      simp only [EvA, eval_bnd_Lambda]
      obtain ⟨_, _, h1, h2, h3⟩ := hcap (.Lambda ps b)
      rw [h1, h2]
      exact VR.clo hf h3
    case Application a es =>
      simp only [EvA, eval_bnd_Application]
      exact rr_bnd (he a (by omega) hf.1) fun _ _ h =>
        rr_bnd (eva_list (each es (by omega) hf.2)) fun _ _ h' => apply_vr hpred h h'
    case FunctionInvocation f tps es =>
      simp only [EvA, eval_bnd_FunctionInvocation]
      exact rr_bnd (eva_list (each es (by omega) hf.2)) fun _ _ h => call_vr hP hpred hf.1 h
    case ADT c tps es =>
      simp only [EvA, eval_bnd_ADT]
      have hK : g = true → K c = true := fun e => by
        subst e; simpa using hf.1
      exact rr_bnd (eva_list (each es (by omega) hf.2)) fun _ _ h => construct_vr hP hpred hg hK h
    case Tuple es =>
      simp only [EvA, eval_bnd_Tuple]
      exact rr_bnd (eva_list (each es (by omega) hf)) fun _ _ h => .tup h
    case IsConstructor a c =>
      simp only [EvA, eval_bnd_IsConstructor]
      refine rr_bnd (he a (by omega) hf) fun x x' h => ?_
      cases h with
      | adt h => exact VR.scalar rfl
      | scalar h => cases x <;> first | exact trivial | cases h
      | _ => exact trivial
    case TupleSelect a i =>
      simp only [EvA, eval_bnd_TupleSelect]
      refine rr_bnd (he a (by omega) hf) fun x x' h => ?_
      cases h with
      | tup h => exact rvs_nth i h
      | scalar h => cases x <;> first | exact trivial | cases h
      | _ => exact trivial
    case ADTSelector a sel =>
      simp only [EvA, eval_bnd_ADTSelector]
      refine rr_bnd (he a (by omega) hf) fun x x' h => ?_
      cases h with
      | adt h => cases P; exact rr_eq rfl fun k => by cases k; exact rvs_select sel _ h
      | scalar h => cases x <;> first | exact trivial | cases h
      | _ => exact trivial
    case PropAnd | PropOr | PropImplies | PropNot | PropEquals | PropIf | ExtEquals
        | ExtElementOfSet | ExtSubsetOf | Forall =>
      simp only [EvA, eval_bnd_PropAnd, eval_bnd_PropOr, eval_bnd_PropImplies, eval_bnd_PropNot,
        eval_bnd_PropEquals, eval_bnd_PropIf, eval_bnd_ExtEquals, eval_bnd_ExtElementOfSet,
        eval_bnd_ExtSubsetOf, eval_bnd_Forall]
      obtain ⟨_, _, h1, h2, h3⟩ := hcap _
      rw [h1, h2]
      exact VR.prop h3
    case Equals a b =>
      simp only [EvA, eval_bnd_Equals]
      exact rr_bnd (he a (by omega) hf.1) fun _ _ h => rr_bnd (he b (by omega) hf.2) fun _ _ h' =>
        rr_eq (vr_value_eq hO hO' hC h h') fun _ => .scalar rfl
    case FiniteSet es u =>
      simp only [EvA, eval_bnd_FiniteSet]
      exact rr_bnd (eva_list (each es (by omega) hf)) fun _ _ h =>
        rr_bnd (rr_insert_all hO hO' hC h .nil) fun _ _ h => .set h
    case SetAdd a b =>
      simp only [EvA, eval_bnd_SetAdd]
      refine rr_bnd (eva_set (he a (by omega) hf.1)) fun _ _ h => ?_
      obtain ⟨_, _, _, _, rfl, rfl, h⟩ := h
      exact rr_bnd (he b (by omega) hf.2) fun _ _ h' =>
        rr_bnd (rr_insert hO hO' hC h' h) fun _ _ h => .set h
    case ElementOfSet a b =>
      simp only [EvA, eval_bnd_ElementOfSet]
      refine rr_bnd (he a (by omega) hf.1) fun _ _ h' =>
        rr_bnd (eva_set (he b (by omega) hf.2)) fun _ _ h => ?_
      obtain ⟨_, _, _, _, rfl, rfl, h⟩ := h
      exact rr_eq (rr_contains hO hO' hC h' h) fun _ => .scalar rfl
    case SubsetOf a b | SetIntersection a b | SetUnion a b | SetDifference a b =>
      simp only [EvA, eval_bnd_SubsetOf, eval_bnd_SetIntersection, eval_bnd_SetUnion,
        eval_bnd_SetDifference]
      refine rr_bnd (eva_set (he a (by omega) hf.1)) fun _ _ h =>
        rr_bnd (eva_set (he b (by omega) hf.2)) fun _ _ h' => ?_
      obtain ⟨_, _, _, _, rfl, rfl, h⟩ := h
      obtain ⟨_, _, _, _, rfl, rfl, h'⟩ := h'
      first
        | exact rr_eq (rr_subset hO hO' hC h' h) fun _ => .scalar rfl
        | exact rr_bnd (rr_filter hO hO' hC h' h) fun _ _ h => .set h
        | exact rr_bnd (rr_insert_all hO hO' hC h' h) fun _ _ h => .set h
    case FiniteBag es u =>
      simp only [EvA, eval_bnd_FiniteBag]
      exact rr_bnd (eva_bags hO hO' hC (pair es (by omega) hf) .nil) fun _ _ h => .bag h
    case BagAdd a b =>
      simp only [EvA, eval_bnd_BagAdd]
      refine rr_bnd (eva_bag (he a (by omega) hf.1)) fun _ _ h => ?_
      obtain ⟨_, _, _, _, rfl, rfl, h⟩ := h
      exact rr_bnd (he b (by omega) hf.2) fun _ _ h' => rr_eq (rr_bag_get hO hO' hC h' h) fun _ =>
        rr_bnd (rr_bag_set hO hO' hC h' h) fun _ _ h => .bag h
    case MultiplicityInBag a b =>
      simp only [EvA, eval_bnd_MultiplicityInBag]
      refine rr_bnd (he a (by omega) hf.1) fun _ _ h' =>
        rr_bnd (eva_bag (he b (by omega) hf.2)) fun _ _ h => ?_
      obtain ⟨_, _, _, _, rfl, rfl, h⟩ := h
      exact rr_eq (rr_bag_get hO hO' hC h' h) fun _ => .scalar rfl
    case BagIntersection a b | BagUnion a b | BagDifference a b =>
      simp only [EvA, eval_bnd_BagIntersection, eval_bnd_BagUnion, eval_bnd_BagDifference]
      refine rr_bnd (eva_bag (he a (by omega) hf.1)) fun _ _ h =>
        rr_bnd (eva_bag (he b (by omega) hf.2)) fun _ _ h' => ?_
      obtain ⟨_, _, _, _, rfl, rfl, h⟩ := h
      obtain ⟨_, _, _, _, rfl, rfl, h'⟩ := h'
      first
        | exact rr_bnd (rr_bag_merge hO hO' hC h' h .nil) fun _ _ h => .bag h
        | exact rr_bnd (rr_bag_add_all hO hO' hC h' h) fun _ _ h => .bag h
    case FiniteMap es d k u =>
      simp only [EvA, eval_bnd_FiniteMap]
      exact rr_bnd (eva_maps hO hO' hC (pair es (by omega) hf.1.1) .nil) fun _ _ h =>
        rr_bnd (he d (by omega) hf.1.2) fun _ _ h' => .map h h' (by
          rw [Intended.soundRest_resolve_eq hO, Intended.soundRest_resolve_eq hO',
            erase_resolveT_keyT hf.2, erase_resolveT_keyT hf.2])
    case MapApply a b =>
      simp only [EvA, eval_bnd_MapApply]
      refine rr_bnd (he a (by omega) hf.1) fun x _ h => rr_bnd (he b (by omega) hf.2) fun _ _ h' => ?_
      cases h with
      | map h hd _ => exact rr_map_get hO hO' hC h' hd h
      | scalar h => cases x <;> first | exact trivial | cases h
      | _ => exact trivial
    case MapUpdated a b c =>
      simp only [EvA, eval_bnd_MapUpdated]
      refine rr_bnd (he a (by omega) hf.1.1) fun x _ h => rr_bnd (he b (by omega) hf.1.2)
        fun _ _ h1 => rr_bnd (he c (by omega) hf.2) fun _ _ h2 => ?_
      cases h with
      | map h hd hk => exact rr_bnd (rr_map_put hO hO' hC h1 h2 h) fun _ _ h => .map h hd hk
      | scalar h => cases x <;> first | exact trivial | cases h
      | _ => exact trivial
    case MapMerge a b c =>
      simp only [EvA, eval_bnd_MapMerge]
      refine rr_bnd (eva_set (he a (by omega) hf.1.1)) fun _ _ hs => rr_bnd (he b (by omega) hf.1.2)
        fun x _ h1 => rr_bnd (he c (by omega) hf.2) fun y _ h2 => ?_
      obtain ⟨_, _, _, _, rfl, rfl, hs⟩ := hs
      cases h1 with
      | map h hd _ =>
        cases h2 with
        | map h' hd' hk =>
          exact rr_bnd (rr_map_without hO hO' hC hs h') fun _ _ h1 =>
            rr_bnd (rr_map_take hO hO' hC h hd hs h1) fun _ _ h => .map h hd' hk
        | scalar h => cases y <;> first | exact trivial | cases h
        | _ => exact trivial
      | scalar h => cases x <;> first | exact trivial | cases h
      | _ => exact trivial

end

end

/-! ## Weaker conditions on bodies -/

section
variable {R R' : Value → Value → Prop}

theorem rvs_mono : ∀ {xs ys : List Value}, (∀ x ∈ xs, ∀ y, R x y → R' x y) → RVs R xs ys → RVs R' xs ys
  | _, _, _, .nil => .nil
  | _, _, h, .cons h1 t => .cons (h _ (.head _) _ h1) (rvs_mono (fun x m => h x (.tail _ m)) t)

theorem rbs_mono : ∀ {xs ys : List BagEntry}, (∀ x k, BagEntry.BagEntry x k ∈ xs → ∀ y, R x y → R' x y) →
    RBs R xs ys → RBs R' xs ys
  | _, _, _, .nil => .nil
  | _, _, h, .cons h1 t => .cons (h _ _ (.head _) _ h1) (rbs_mono (fun x k m => h x k (.tail _ m)) t)

theorem rms_mono : ∀ {xs ys : List MapEntry}, (∀ x v, MapEntry.MapEntry x v ∈ xs →
    (∀ y, R x y → R' x y) ∧ ∀ y, R v y → R' v y) → RMs R xs ys → RMs R' xs ys
  | _, _, _, .nil => .nil
  | _, _, h, .cons h1 h2 t => .cons ((h _ _ (.head _)).1 _ h1) ((h _ _ (.head _)).2 _ h2)
      (rms_mono (fun x v m => h x v (.tail _ m)) t)

theorem renv_mono : ∀ {xs ys : List Binding}, (∀ x v, Binding.Binding x v ∈ xs → ∀ y, R v y → R' v y) →
    REnv R xs ys → REnv R' xs ys
  | _, _, _, .nil => .nil
  | _, _, h, .cons h1 t => .cons (h _ _ (.head _) _ h1) (renv_mono (fun x v m => h x v (.tail _ m)) t)

theorem vr_mono_size {H H' : Expr → Prop} (hH : ∀ b, H b → H' b) : ∀ (s : Nat) {v : Value},
    sizeOf v < s → ∀ w, VR H v w → VR H' v w := by
  intro s
  induction s with
  | zero => intro v hs; omega
  | succ s ih =>
    intro v hs w h
    cases h with
    | scalar h => exact .scalar h
    | tup h =>
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact .tup (rvs_mono (fun x m => ih (by have := List.sizeOf_lt_of_mem m; omega)) h)
    | set h =>
      simp only [Value.SetV.sizeOf_spec] at hs
      exact .set (rvs_mono (fun x m => ih (by have := List.sizeOf_lt_of_mem m; omega)) h)
    | adt h =>
      simp only [Value.ADTV.sizeOf_spec] at hs
      exact .adt (rvs_mono (fun x m => ih (by have := List.sizeOf_lt_of_mem m; omega)) h)
    | bag h =>
      simp only [Value.BagV.sizeOf_spec] at hs
      refine .bag (rbs_mono (fun x k m => ih ?_) h)
      have := List.sizeOf_lt_of_mem m
      simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega
    | map h h' hk =>
      simp only [Value.MapV.sizeOf_spec] at hs
      refine .map (rms_mono (fun x v m => ?_) h) (ih (by omega) _ h') hk
      have := List.sizeOf_lt_of_mem m
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨ih (by omega), ih (by omega)⟩
    | clo h h' =>
      simp only [Value.ClosureV.sizeOf_spec, Env.Env.sizeOf_spec] at hs
      refine .clo (hH _ h) (renv_mono (fun x v m => ih ?_) h')
      have := List.sizeOf_lt_of_mem m
      simp only [Binding.Binding.sizeOf_spec] at this; omega
    | prop h' =>
      simp only [Value.PropV.sizeOf_spec, Env.Env.sizeOf_spec] at hs
      refine .prop (renv_mono (fun x v m => ih ?_) h')
      have := List.sizeOf_lt_of_mem m
      simp only [Binding.Binding.sizeOf_spec] at this; omega

theorem VR.mono {H H' : Expr → Prop} (hH : ∀ b, H b → H' b) {v w : Value} (h : VR H v w) :
    VR H' v w := vr_mono_size hH _ (Nat.lt_succ_self _) w h

end

section
variable {S Q K : Id → Bool} (hS : ∀ f, S f = true → Q f = true)
include hS

theorem hoE_mono_size : ∀ (s : Nat), (∀ e : Expr, sizeOf e < s → hoE true S K e = true →
      hoE false Q K e = true) ∧ (∀ es : List Expr, sizeOf es < s → hoEs true S K es = true →
        hoEs false Q K es = true) ∧ ∀ es : List ExprPair, sizeOf es < s → hoPs true S K es = true →
          hoPs false Q K es = true := by
  intro s
  induction s with
  | zero => exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  | succ s ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨fun e hs he => ?_, fun es hs he => ?_, fun es hs he => ?_⟩
    · cases e <;> simp only [hoE, Bool.and_eq_true, Bool.not_true, Bool.false_eq_true,
          false_and] at he <;> simp at hs <;> simp only [hoE, Bool.and_eq_true, Bool.not_false, Bool.true_or, true_and] <;>
        simp (disch := first | omega | simp only [he]) only [h1, h2, h3, hS, and_self]
      exact ⟨trivial, he.2⟩
    · cases es with
      | nil => rfl
      | cons e es =>
        simp only [hoEs, Bool.and_eq_true] at he ⊢
        simp at hs
        exact ⟨h1 e (by omega) he.1, h2 es (by omega) he.2⟩
    · cases es with
      | nil => rfl
      | cons e es =>
        obtain ⟨a, b⟩ := e
        simp only [hoPs, Bool.and_eq_true] at he ⊢
        simp at hs
        exact ⟨⟨h1 a (by omega) he.1.1, h1 b (by omega) he.1.2⟩, h3 es (by omega) he.2⟩

theorem hoE_mono {e : Expr} (h : hoE true S K e = true) : hoE false Q K e = true :=
  (hoE_mono_size hS _).1 e (Nat.lt_succ_self _) h

end

/-! ## Evaluation, at any fuel -/

/-- The equivalences of the sorts are functions of `Q`. -/
def EqsIn (P : Program) (Q : Id → Bool) : Prop := ∀ c f, sort_equality P c = some f → Q f = true

section
variable {O O' : Oracle} (hO : O.SoundRest) (hO' : O'.SoundRest) {P : Program} {S Q K : Id → Bool}
  (hQ : Clean P false Q K) (hE : EqsIn P Q)
include hO hO' hQ hE

theorem eval_unguarded_k : ∀ (k : Nat) (n : Int), n.toNat ≤ k → EvalAt O O' P false false false Q K n
  | 0, n, hk => eval_vr_step hQ (fun h => by omega) hO hO'
      (fun h hx => call_vr hQ (fun h => by omega) (hE _ _ h) hx) fun _ => ⟨rfl, rfl⟩
  | k + 1, n, hk => eval_vr_step hQ (fun _ => eval_unguarded_k k (n - 1) (by omega)) hO hO'
      (fun h hx => call_vr hQ (fun _ => eval_unguarded_k k (n - 1) (by omega)) (hE _ _ h) hx)
      fun _ => ⟨rfl, rfl⟩

/-- Evaluation that doesn't check assumptions doesn't hang on the oracle. -/
theorem eval_unguarded (n : Int) : EvalAt O O' P false false false Q K n :=
  eval_unguarded_k hO hO' hQ hE _ n (Nat.le_refl _)

variable (hS : Clean P true S K) (hSQ : ∀ f, S f = true → Q f = true) {gd gd' : Bool}
include hS hSQ

omit hS in
theorem eqs_call {n : Int} {c f : Id} {tps tps' : List Ty} {xs ys : List Value}
    (h : sort_equality P c = some f) (hx : RVs (VRg true S K) xs ys) :
    RR (VRg false Q K) (call O P false n f tps [] xs) (call O' P false n f tps' [] ys) :=
  call_vr hQ (fun _ => eval_unguarded hO hO' hQ hE _) (hE _ _ h)
    (rvs_mono (fun _ _ _ h => h.mono fun _ => hoE_mono hSQ) hx)

theorem eval_vr_k : ∀ (k : Nat) (n : Int), n.toNat ≤ k → EvalAt O O' P true gd gd' S K n
  | 0, n, hk => eval_vr_step hS (fun h => by omega) hO hO' (eqs_call hO hO' hQ hE hSQ)
      fun h => by cases h
  | k + 1, n, hk => eval_vr_step hS (fun _ => eval_vr_k k (n - 1) (by omega)) hO hO'
      (eqs_call hO hO' hQ hE hSQ) fun h => by cases h

/-- The evaluation of expressions of `hoE` has related results in related environments, whatever
the oracle, the types and whether assumptions are checked. -/
theorem eval_vr (n : Int) : EvalAt O O' P true gd gd' S K n :=
  eval_vr_k hO hO' hQ hE hS hSQ _ n (Nat.le_refl _)

end

end Inox.Quotient
