/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Applied
import Inox.Typing
import Inox.MonoWith
import Inox.ExtCoherent

/-!
# Function values, where the program compares them by their values

A program that compares functions by their values takes two closures as equal where they have
the same values at the arguments of the types of their parameters, so the integers of the
function values of the bridge can't be those of the classes of equivalent closures
(`Inox.Classes.classCode`): two closures that are written differently and have the same values
are equal in the program and would be different integers. Here the classes are of the closures
with the same values (`XSame`): the least equivalence that holds of equivalent values and of
closures with parameters of the same erased types, with their type parameters replaced by what
they stand for, that have no values or equal values at each list of arguments of these types
(`Alike`), either way. `extCodes` gives each class an integer.

For the functions from integers, Booleans and bit-vectors to one of these (`BaseTy`), which the
oracle types, the values of a class have the same values at the arguments of these types
(`agrees_same`). The semantics doesn't compare closures with `Equals`, which is stuck on them
(`value_eq_closure`): their equality is the proposition `ext_equal` (`ext_equal_closure`), and
two of them are extensionally equal where they are of one class (`alike_of_ext_equal`). The
oracle's answer to that proposition is determined (`det_ext_equal_typed`), as it asks only
whether arguments are of base types and whether values of base types are equal, so the evaluator
of the proofs decides it. A
dispatcher of such function values is
then one of the typing of the programs (`appSig_ext`), as `appSig_noGraph` is for the programs
that don't compare functions. Two of them of different classes have arguments where one has a
value and the other has none or another one (`witness_of_ne`).

A step between two closures asks for the same values either way, as the values are compared by
the extensional equality of the semantics.
-/

namespace Inox.Bridge

open Inox.Semantics
open Inox.Equivalent
open Inox.Classes

/-- The types of integers, Booleans and bit-vectors. -/
def BaseTy : Ty → Prop
  | .IntegerType | .BooleanType | .BVType _ _ => True
  | _ => False

variable {O : Oracle} {P : Program}

theorem resolve_refinement (hO : O.Sound) (tenv : List TypeBinding) (x : Id) (u : Ty) (p : Expr) :
    O.resolve tenv (.RefinementType x u p) = .RefinementType x (O.resolve tenv u) p := by
  rw [hO.resolve]

theorem resolve_cons (hO : O.Sound) (tenv : List TypeBinding) (t : Ty) (ts : List Ty) :
    O.resolve_all tenv (t :: ts) = O.resolve tenv t :: O.resolve_all tenv ts := by
  rw [hO.resolve_all]

/-- A type of `BaseTy` has no type parameters to resolve. -/
theorem resolve_base (hO : O.Sound) (tenv : List TypeBinding) {T : Ty} (hT : BaseTy T) :
    O.resolve tenv T = T := by
  cases T <;> first | exact hT.elim | rw [hO.resolve]

theorem resolve_all_base (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {Ts : List Ty}, (∀ T ∈ Ts, BaseTy T) → O.resolve_all tenv Ts = Ts
  | [], _ => by rw [hO.resolve_all]
  | T :: Ts, h => by
    rw [resolve_cons hO, resolve_base hO tenv (h T List.mem_cons_self),
      resolve_all_base hO tenv fun U hU => h U (List.mem_cons_of_mem _ hU)]

mutual
/-- Without bindings, a type has no type parameters to resolve. -/
theorem resolve_empty (hO : O.Sound) : ∀ T : Ty, O.resolve [] T = T
  | .TypeParameter _ => by rw [hO.resolve]; simp only [lookup_type]
  | .TupleType ts => by rw [hO.resolve]; simp only [resolve_all_empty hO ts]
  | .SetType u => by rw [hO.resolve]; simp only [resolve_empty hO u]
  | .BagType u => by rw [hO.resolve]; simp only [resolve_empty hO u]
  | .MapType u w => by rw [hO.resolve]; simp only [resolve_empty hO u, resolve_empty hO w]
  | .FunctionType ts u => by
    rw [hO.resolve]; simp only [resolve_all_empty hO ts, resolve_empty hO u]
  | .ADTType _ ts => by rw [hO.resolve]; simp only [resolve_all_empty hO ts]
  | .RefinementType _ u _ => by rw [hO.resolve]; simp only [resolve_empty hO u]
  | .PiType ps u => by
    rw [hO.resolve]; simp only [resolve_params_empty hO ps, resolve_empty hO u]
  | .SigmaType ps u => by
    rw [hO.resolve]; simp only [resolve_params_empty hO ps, resolve_empty hO u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]

theorem resolve_all_empty (hO : O.Sound) : ∀ Ts : List Ty, O.resolve_all [] Ts = Ts
  | [] => by rw [hO.resolve_all]
  | T :: Ts => by
    rw [hO.resolve_all]; simp only [resolve_empty hO T, resolve_all_empty hO Ts]

theorem resolve_params_empty (hO : O.Sound) : ∀ ps : List Param, O.resolve_params [] ps = ps
  | [] => by rw [hO.resolve_params]
  | .Param _ T :: ps => by
    rw [hO.resolve_params]; simp only [resolve_empty hO T, resolve_params_empty hO ps]
end

/-- Types that equivalence pairs resolve, in a type environment, to types that erase to the same
type, where one of these is of `BaseTy`. -/
theorem pair_type_base (hO : O.Sound) (tenv : List TypeBinding) (t : Ty) :
    ∀ (u : Ty) (rho : List IdPair) (ps : List IdPair), pair_type rho t u = some ps →
      (BaseTy (erase (O.resolve tenv t)) ∨ BaseTy (erase (O.resolve tenv u))) →
      erase (O.resolve tenv t) = erase (O.resolve tenv u) := by
  induction hn : sizeOf t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    intro u rho ps h hb
    cases t <;> cases u <;>
      first
      | (simp [pair_type] at h; done)
      | rfl
      | skip
    case BVType.BVType s w s' w' =>
      simp only [pair_type, join_pairs, pairs_if] at h
      by_cases h1 : s = s' <;> by_cases h2 : w = w' <;> simp [h1, h2] at h ⊢
    case TypeParameter.TypeParameter x y =>
      simp only [pair_type, pairs_if] at h
      by_cases h1 : x = y <;> simp [h1] at h ⊢
    case RefinementType.RefinementType x b p y c q =>
      simp only [pair_type] at h
      rw [resolve_refinement hO, resolve_refinement hO] at hb ⊢
      simp only [erase] at hb ⊢
      cases h1 : pair_type rho b c with
      | none => simp [h1, join_pairs] at h
      | some l =>
        exact ih (sizeOf b) (by subst hn; simp only [Ty.RefinementType.sizeOf_spec]; omega) b rfl
          c rho l h1 hb
    all_goals
      rw [hO.resolve, hO.resolve] at hb
      simp [BaseTy, erase] at hb

/-- Parameters that equivalence pairs resolve to the same erased types, where the types of one
resolve and erase to types of `BaseTy`. -/
theorem pair_params_base (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ (ps qs : List Param) (rho : List IdPair) (l : List IdPair),
    pair_params rho ps qs = some l →
    ((∀ T ∈ erase_all (O.resolve_all tenv (param_types ps)), BaseTy T) ∨
      (∀ T ∈ erase_all (O.resolve_all tenv (param_types qs)), BaseTy T)) →
    erase_all (O.resolve_all tenv (param_types ps)) =
      erase_all (O.resolve_all tenv (param_types qs))
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp [pair_params] at h
  | .Param _ _ :: _, [], _, _, h, _ => by simp [pair_params] at h
  | .Param x t :: ps, .Param y u :: qs, rho, l, h, hb => by
    simp only [pair_params] at h
    cases h1 : pair_type rho t u with
    | none => simp [h1, join_pairs] at h
    | some l1 =>
      cases h2 : pair_params (.IdPair x y :: rho) ps qs with
      | none => simp [h1, h2, join_pairs] at h
      | some l2 =>
        simp only [param_types, resolve_cons hO, erase_all, List.mem_cons,
          forall_eq_or_imp] at hb ⊢
        rw [pair_type_base hO tenv t u rho l1 h1 (hb.imp (·.1) (·.1)),
          pair_params_base hO tenv ps qs _ l2 h2 (hb.imp (·.2) (·.2))]

variable {O : Oracle} {P : Program}

/-- The values of the types of `BaseTy`. -/
def BaseV : Value → Prop
  | .IntV _ | .BoolV _ | .BVV _ _ _ => True
  | _ => False

theorem erase_base {T : Ty} (hT : BaseTy T) : erase T = T := by
  cases T <;> first | rfl | exact hT.elim

theorem erase_all_base : ∀ {Ts : List Ty}, (∀ T ∈ Ts, BaseTy T) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [erase_all, erase_base (h T List.mem_cons_self),
      erase_all_base fun U hU => h U (List.mem_cons_of_mem _ hU)]

/-- The oracle types a value at a type of `BaseTy` whatever the environment, and the value is of
`BaseV`. -/
theorem has_type_base (hO : O.Sound) {T : Ty} (hT : BaseTy T) (env env' : Env) (v : Value) :
    O.has_type P env v T = O.has_type P env' v T ∧
    (O.has_type P env v T = true → BaseV v) := by
  cases T <;> try exact hT.elim
  all_goals
    rw [hO.has_type _ _ _ _ (by wf_leaf), hO.has_type _ _ _ _ (by wf_leaf)]
    cases v <;> simp [BaseV]

theorem have_types_base_wf (hO : O.Sound) (env : Env) : ∀ {vs : List Value} {Ts : List Ty},
    (∀ T ∈ Ts, BaseTy T) → O.WF (.have_types P env vs Ts)
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by wf_leaf
  | v :: vs, T :: Ts, h => by
    have hw : O.WF (.has_type P env v T) := by
      have hT := h T List.mem_cons_self
      cases T <;> first | exact hT.elim | wf_leaf
    exact wf_have_types_cons (hO.det_answer hw) fun _ =>
      have_types_base_wf hO env fun U hU => h U (List.mem_cons_of_mem _ hU)

theorem have_types_base (hO : O.Sound) (env env' : Env) : ∀ {vs : List Value} {Ts : List Ty},
    (∀ T ∈ Ts, BaseTy T) → O.have_types P env vs Ts = O.have_types P env' vs Ts
  | [], [], _ => by rw [hO.have_types _ _ _ _ (by wf_leaf), hO.have_types _ _ _ _ (by wf_leaf)]
  | [], _ :: _, _ => by rw [hO.have_types _ _ _ _ (by wf_leaf), hO.have_types _ _ _ _ (by wf_leaf)]
  | _ :: _, [], _ => by rw [hO.have_types _ _ _ _ (by wf_leaf), hO.have_types _ _ _ _ (by wf_leaf)]
  | v :: vs, T :: Ts, h => by
    rw [hO.have_types _ _ _ _ (have_types_base_wf hO env h),
      hO.have_types (env := env') _ _ _ (have_types_base_wf hO env' h)]
    simp only [(has_type_base hO (h T List.mem_cons_self) env env' v).1,
      have_types_base hO env env' (vs := vs) fun U hU => h U (List.mem_cons_of_mem _ hU)]

/-- The equality of the semantics at a value of `BaseV` is that of the values. -/
theorem value_eq_base (hO : O.Sound) {a : Value} (ha : BaseV a) (b : Value) :
    O.value_eq P fuel a b = .Ok true ↔ a = b := by
  cases a <;> first | exact ha.elim | (rw [hO.value_eq]; cases b <;> simp)

/-- The value `r` is an integer or a Boolean, as the type `U` says. -/
def RT (U : Ty) (r : Value) : Prop :=
  (U = .IntegerType ∧ ∃ i, r = .IntV i) ∨ (U = .BooleanType ∧ ∃ b, r = .BoolV b)

open Classical in
/-- The equality of the semantics compares values of the same type of `RT` as they are. -/
theorem value_eq_rt (hO : O.Sound) {U : Ty} {a b : Value} (ha : RT U a) (hb : RT U b) :
    O.value_eq P fuel a b = .Ok (decide (a = b)) := by
  rcases ha with ⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩ <;> rcases hb with ⟨h, j, rfl⟩ | ⟨h, j, rfl⟩ <;>
    cases h <;> rw [hO.value_eq] <;> try simp

/-- The equality of the semantics at a value of `BaseV`, at some fuel, is that of the values. -/
theorem value_eq_base' (hO : O.Sound) {a : Value} (ha : BaseV a) (b : Value) :
    (∃ n, O.value_eq P n a b = .Ok true) ↔ a = b :=
  ⟨fun ⟨n, h⟩ => (value_eq_base (fuel := n) hO ha b).1 h,
    fun h => ⟨0, (value_eq_base hO ha b).2 h⟩⟩

/-- A value that is equivalent to one of `BaseV` is that value. -/
theorem ev_base {a b : Value} (h : EV a b) (hb : BaseV a ∨ BaseV b) : a = b := by
  rcases Same.scalar_or (Gen.step h) with rfl | ⟨h1, h2⟩
  · rfl
  · rcases hb with hb | hb
    · cases a <;> first | exact hb.elim | simp [scalar] at h1
    · cases b <;> first | exact hb.elim | simp [scalar] at h2

/-! ## The equality of closures -/

/-- The function value `f` has the value `a` at `vs`. -/
def Has (O : Oracle) (P : Program) (f : Value) (vs : List Value) (a : Value) : Prop :=
  ∃ n, apply O P true n f vs = .Ok a

/-- The values of `f` at `vs` are the same with all answers that agree with determination: the
assumptions that its applications go through are determined. -/
def HasFixed (O : Oracle) (P : Program) (f : Value) (vs : List Value) : Prop :=
  ∀ qa, O.Consistent qa → ∀ a, (∃ n, apply_with O qa P true n f vs = .Ok a) ↔ Has O P f vs a

theorem Has.unique (hO : O.Sound) {f : Value} {vs : List Value} {a b : Value}
    (ha : Has O P f vs a) (hb : Has O P f vs b) : a = b := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  exact apply_ok_unique hO hn hm

/-- Some arguments of the types `Ts` are ones where `f` or `g` has no result whatever the
fuel. -/
def Diverges (O : Oracle) (P : Program) (env : Env) (Ts : List Ty) (f g : Value) : Prop :=
  ∃ vs, O.have_types P env vs Ts = true ∧
    ((∀ n, apply O P true n f vs = .OutOfFuel) ∨ (∀ n, apply O P true n g vs = .OutOfFuel))

/-- At the arguments of the types `Ts`, `f` and `g` have no values, or values that the semantics
compares equal. -/
def Alike (O : Oracle) (P : Program) (env : Env) (Ts : List Ty) (f g : Value) : Prop :=
  ∀ vs, O.have_types P env vs Ts = true →
    ((∀ a, ¬Has O P f vs a) ∧ (∀ a, ¬Has O P g vs a)) ∨
    ∃ a b, Has O P f vs a ∧ Has O P g vs b ∧ ∃ n, O.value_eq P n a b = .Ok true

/-- The program compares functions by their values. -/
def IsExt : Program → Prop
  | .Program _ _ _ _ eq _ => eq = .ExtensionalEquality

/-- The oracle answers the extensional equality of `a` and `b` as its definition does: where it is
well-founded (`ExtEqn.of_wf`), or where the oracle's answers to extensional equalities are those
of their definitions (`Oracle.ExtCoherent`). -/
@[simp] theorem answer_have_types (P : Program) (env : Env) (vs : List Value) (ts : List Ty) :
    O.answer (.have_types P env vs ts) = O.have_types P env vs ts := rfl

@[simp] theorem answer_ext_equal (P : Program) (a b : Value) :
    O.answer (.ext_equal P a b) = O.ext_equal P a b := rfl

def ExtEqn (O : Oracle) (P : Program) (a b : Value) : Prop :=
  O.answer (.ext_equal P a b) = O.rhsWith O.answer (.ext_equal P a b)

theorem ExtEqn.of_wf (hO : O.Sound) {a b : Value} (hw : O.WF (.ext_equal P a b)) :
    ExtEqn O P a b :=
  hO.answer hw

/-- The semantics doesn't compare closures by `value_eq`: their equality is a proposition. -/
theorem value_eq_closure (hO : O.Sound) (ps : List Param) (b : Expr) (env : Env) (g : Value) :
    O.value_eq P fuel (.ClosureV ps b env) g = .Stuck := by
  rw [hO.value_eq]

/-- Where the program compares functions by their values, two closures are equal where, at each
list of arguments of the types of the parameters of the first, neither has a value, or both have
values that are equal. -/
theorem ext_equal_closure (hO : O.Sound) (hE : IsExt P) {ps ps' : List Param} {b b' : Expr}
    {env env' : Env} (hw : ExtEqn O P (.ClosureV ps b env) (.ClosureV ps' b' env')) :
    O.ext_equal P (.ClosureV ps b env) (.ClosureV ps' b' env') = true ↔
      ∀ vs, O.have_types P noEnv vs
          (erase_all (O.resolve_all (env_types env) (param_types ps))) = true →
        ((∀ a, ¬Has O P (.ClosureV ps b env) vs a) ∧
          (∀ a, ¬Has O P (.ClosureV ps' b' env') vs a)) ∨
        ∃ a c, Has O P (.ClosureV ps b env) vs a ∧ Has O P (.ClosureV ps' b' env') vs c ∧
          O.ext_equal P a c = true := by
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  simp only [IsExt] at hE
  subst hE
  change O.answer (.ext_equal _ _ _) = true ↔ _
  rw [hw]
  simp only [Oracle.rhsWith]
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_false_iff_not]
  simp only [apply_with_answer', answer_have_types, answer_ext_equal]
  refine forall_congr' fun vs => ?_
  constructor
  · rintro (h | h | ⟨n, a, c, ⟨ha, hc⟩, he⟩) hvs
    · rw [hvs] at h; cases h
    · exact .inl ⟨fun a ⟨n, hn⟩ => (h n a).1 hn, fun a ⟨n, hn⟩ => (h n a).2 hn⟩
    · exact .inr ⟨a, c, ⟨n, ha⟩, ⟨n, hc⟩, he⟩
  · intro h
    by_cases hvs : O.have_types (.Program fs cs ss is .ExtensionalEquality ft) noEnv vs
        (erase_all (O.resolve_all (env_types env) (param_types ps))) = true
    · rcases h hvs with ⟨h1, h2⟩ | ⟨a, c, ⟨n, hn⟩, ⟨m, hm⟩, he⟩
      · exact .inr (.inl fun n a => ⟨fun hn => h1 a ⟨n, hn⟩, fun hn => h2 a ⟨n, hn⟩⟩)
      · exact .inr (.inr ⟨max n m, a, c,
          ⟨(apply_mono_all hO (Int.le_max_left n m) _ vs).ok hn,
            (apply_mono_all hO (Int.le_max_right n m) _ vs).ok hm⟩, he⟩)
    · exact .inl (by simpa using hvs)

/-- Values of `BaseV` are equal where `value_eq` compares them equal. -/
theorem ext_equal_base (hO : O.Sound) {a : Value} (ha : BaseV a) (c : Value) :
    O.ext_equal P a c = true ↔ ∃ n, O.value_eq P n a c = .Ok true := by
  cases a <;> simp only [BaseV] at ha <;> rw [hO.ext_equal _ _ _ (by wf_leaf)] <;>
    simp [hO.value_eq]

/-- A value of `BaseV` has a determined extensional equality to any value. -/
theorem wf_ext_equal_base {a : Value} (ha : BaseV a) (c : Value) :
    O.WF (.ext_equal P a c) := by
  cases a <;> first | exact ha.elim | wf_leaf

/-- The definition of the extensional equality of two function values at arguments where their
values are the same with all answers that agree with determination, read with such answers. -/
theorem ext_rhs_iff (hO : O.Sound) {qa : Question → Bool} (hqa : O.Consistent qa) {f g : Value}
    {vs : List Value} (hf : HasFixed O P f vs) (hg : HasFixed O P g vs) (Q : Value → Value → Prop) :
    ((∀ (fuel : Int) (x : Value), ¬apply_with O qa P true fuel f vs = .Ok x ∧
        ¬apply_with O qa P true fuel g vs = .Ok x) ∨
      ∃ (fuel : Int) (x y : Value), (apply_with O qa P true fuel f vs = .Ok x ∧
        apply_with O qa P true fuel g vs = .Ok y) ∧ Q x y) ↔
    (((∀ x, ¬Has O P f vs x) ∧ (∀ x, ¬Has O P g vs x)) ∨
      ∃ x y, Has O P f vs x ∧ Has O P g vs y ∧ Q x y) := by
  constructor
  · rintro (h | ⟨n, x, y, ⟨h1, h2⟩, hq⟩)
    · exact .inl ⟨fun x hx => let ⟨n, hn⟩ := (hf qa hqa x).2 hx; (h n x).1 hn,
        fun x hx => let ⟨n, hn⟩ := (hg qa hqa x).2 hx; (h n x).2 hn⟩
    · exact .inr ⟨x, y, (hf qa hqa x).1 ⟨n, h1⟩, (hg qa hqa y).1 ⟨n, h2⟩, hq⟩
  · rintro (⟨h1, h2⟩ | ⟨x, y, hx, hy, hq⟩)
    · exact .inl fun n x => ⟨fun hn => h1 x ((hf qa hqa x).1 ⟨n, hn⟩),
        fun hn => h2 x ((hg qa hqa x).1 ⟨n, hn⟩)⟩
    · obtain ⟨n, hn⟩ := (hf qa hqa x).2 hx
      obtain ⟨m, hm⟩ := (hg qa hqa y).2 hy
      exact .inr ⟨max n m, x, y,
        ⟨(Inox.BridgeWith.apply_mono_all hO (Int.le_max_left n m) _ vs).ok hn,
          (Inox.BridgeWith.apply_mono_all hO (Int.le_max_right n m) _ vs).ok hm⟩, hq⟩

/-- The extensional equality of a closure whose parameters are of types of `BaseTy`, and whose
values at arguments of these types are of `BaseV`, to another value is determined, where the
values of both at these arguments are the same with all answers that agree with determination:
it asks only whether the arguments have these types, and whether the values are equal. -/
theorem wf_ext_equal_closure (hO : O.Sound) {ps : List Param} {b : Expr} {env : Env} {g : Value}
    (hAs : ∀ T ∈ erase_all (O.resolve_all (env_types env) (param_types ps)), BaseTy T)
    (hres : ∀ vs, O.have_types P noEnv vs
        (erase_all (O.resolve_all (env_types env) (param_types ps))) = true →
      ∀ n x, apply O P true n (.ClosureV ps b env) vs = .Ok x → BaseV x)
    (hf : ∀ vs, O.have_types P noEnv vs
        (erase_all (O.resolve_all (env_types env) (param_types ps))) = true →
      HasFixed O P (.ClosureV ps b env) vs)
    (hg : ∀ vs, O.have_types P noEnv vs
        (erase_all (O.resolve_all (env_types env) (param_types ps))) = true → HasFixed O P g vs) :
    O.WF (.ext_equal P (.ClosureV ps b env) g) := by
  have key : ∀ qa qa', O.Consistent qa → O.Consistent qa' →
      O.rhsWith qa (.ext_equal P (.ClosureV ps b env) g) =
        O.rhsWith qa' (.ext_equal P (.ClosureV ps b env) g) := by
    intro qa qa' hqa hqa'
    obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
    cases g <;> simp only [Oracle.rhsWith]
    case ClosureV =>
      cases eq
      · rfl
      · simp only [decide_eq_decide]
        refine forall_congr' fun vs => ?_
        have hw := have_types_base_wf (P := .Program fs cs ss is .ExtensionalEquality ft) hO noEnv
          (vs := vs) hAs
        rw [hw.agree hqa hqa']
        cases hty : qa' (.have_types (.Program fs cs ss is .ExtensionalEquality ft) noEnv vs
            (erase_all (O.resolve_all (env_types env) (param_types ps))))
        · simp
        · have hty' := (hw.agree hqa' hO.consistent).symm.trans hty
          simp only [Oracle.answer] at hty'
          simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
            Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          refine (ext_rhs_iff hO hqa (hf vs hty') (hg vs hty') _).trans
            (Iff.trans ?_ (ext_rhs_iff hO hqa' (hf vs hty') (hg vs hty') _).symm)
          refine or_congr Iff.rfl (exists_congr fun x => exists_congr fun y =>
            and_congr_right fun ⟨n, hx⟩ => and_congr_right fun _ => ?_)
          rw [(wf_ext_equal_base (hres vs hty' n x hx) y).agree hqa hqa']
  exact Oracle.WF.intro fun qa hqa => key qa _ hqa Oracle.consistent_detAnswer

/-! ## The classes of closures with the same values -/

/-- The erased types of the parameters of a closure, with its type parameters replaced by what
they stand for. -/
def ptypes (O : Oracle) : Value → Option (List Ty)
  | .ClosureV ps _ env => some (erase_all (O.resolve_all (env_types env) (param_types ps)))
  | _ => none

/-- Equivalent values, and closures with parameters of the same erased types that have the same
values at the arguments of these types, either way. -/
def XStep (O : Oracle) (P : Program) (a b : Value) : Prop :=
  EV a b ∨ ∃ Ts, ptypes O a = some Ts ∧ ptypes O b = some Ts ∧
    Alike O P noEnv Ts a b ∧ Alike O P noEnv Ts b a

/-- Values of the same class of closures with the same values. -/
abbrev XSame (O : Oracle) (P : Program) : Value → Value → Prop := Gen (XStep O P)

theorem XSame.refl (v : Value) : XSame O P v v := .step (.inl (eqv_refl v))

theorem gen_iff {α : Type} {R : α → α → Prop} {p : α → Prop} (h : ∀ a b, R a b → (p a ↔ p b))
    {a b : α} (hab : Gen R a b) : p a ↔ p b := by
  induction hab with
  | step hs => exact h _ _ hs
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Equivalent values have parameters of the same erased types, where these are of `BaseTy`. -/
theorem ev_ptypes (hO : O.Sound) {h h' : Value} (hev : EV h h') {As : List Ty}
    (hAs : ∀ T ∈ As, BaseTy T) :
    ptypes O h = some As ↔ ptypes O h' = some As := by
  refine eqv_elim (motive := fun v w => ptypes O v = some As ↔ ptypes O w = some As) h h' hev
    (fun _ _ => Iff.rfl) (fun _ _ _ => by simp [ptypes]) ?_ (fun _ _ _ _ => by simp [ptypes])
    (fun _ _ _ _ => by simp [ptypes]) (fun _ _ _ _ _ _ _ _ => by simp [ptypes])
    (fun _ _ _ _ _ => by simp [ptypes]) (fun _ _ _ _ _ _ _ _ => by simp [ptypes])
  intro ps b tys vars qs c vars2 pairs h1 _
  cases hp : pair_params [] ps qs with
  | none => simp [hp, join_pairs] at h1
  | some l =>
    have := pair_params_base hO tys ps qs [] l hp
    simp only [ptypes, env_types, Option.some.injEq]
    constructor
    · intro e
      rw [← this (.inl (e ▸ hAs))]; exact e
    · intro e
      rw [this (.inr (e ▸ hAs))]; exact e

/-- The function value `h` has parameters of the erased types `As` and the values of `f` at the
arguments of these types. -/
def AgreesAt (O : Oracle) (P : Program) (As : List Ty) (f h : Value) : Prop :=
  ptypes O h = some As ∧
  ∀ vs, O.have_types P noEnv vs As = true → ∀ a, Has O P f vs a ↔ Has O P h vs a

/-- The values of `f` at the arguments of the types `As` are of `BaseV`. -/
def BaseFun (O : Oracle) (P : Program) (As : List Ty) (f : Value) : Prop :=
  ∀ vs, O.have_types P noEnv vs As = true → ∀ a, Has O P f vs a → BaseV a

theorem agrees_ev (hO : O.Sound) (hR : O.Respects) {As : List Ty} (hAs : ∀ T ∈ As, BaseTy T)
    {f : Value} (hf : BaseFun O P As f) {h h' : Value} (hev : EV h h') :
    AgreesAt O P As f h ↔ AgreesAt O P As f h' := by
  have hrr : ∀ n vs, RR EV (apply O P true n h vs) (apply O P true n h' vs) := fun n vs =>
    (eqr_iff _ _).1 (apply_respects hR n hev (values_refl' vs))
  constructor
  · intro ⟨hp, ha⟩
    refine ⟨(ev_ptypes hO hev hAs).1 hp,
      fun vs hvs a => ⟨fun hfa => ?_, fun ⟨n, hn⟩ => ?_⟩⟩
    · obtain ⟨n, hn⟩ := (ha vs hvs a).1 hfa
      obtain ⟨b, hb, hab⟩ := (hrr n vs).ok hn
      rw [← ev_base hab (.inl (hf vs hvs a hfa))] at hb
      exact ⟨n, hb⟩
    · have := hrr n vs
      rw [hn] at this
      cases h0 : apply O P true n h vs with
      | Ok a0 =>
        rw [h0] at this
        have hfa0 := (ha vs hvs a0).2 ⟨n, h0⟩
        rw [← ev_base (show EV a0 a from this) (.inl (hf vs hvs a0 hfa0))]
        exact hfa0
      | Stuck => rw [h0] at this; exact this.elim
      | OutOfFuel => rw [h0] at this; exact this.elim
  · intro ⟨hp, ha⟩
    refine ⟨(ev_ptypes hO hev hAs).2 hp,
      fun vs hvs a => ⟨fun hfa => ?_, fun ⟨n, hn⟩ => ?_⟩⟩
    · obtain ⟨n, hn⟩ := (ha vs hvs a).1 hfa
      have := hrr n vs
      rw [hn] at this
      cases h0 : apply O P true n h vs with
      | Ok a0 =>
        rw [h0] at this
        rw [← ev_base (show EV a0 a from this) (.inr (hf vs hvs a hfa))]
        exact ⟨n, h0⟩
      | Stuck => rw [h0] at this; exact this.elim
      | OutOfFuel => rw [h0] at this; exact this.elim
    · obtain ⟨b, hb, hab⟩ := (hrr n vs).ok hn
      have hfb := (ha vs hvs b).2 ⟨n, hb⟩
      rw [ev_base hab (.inr (hf vs hvs b hfb))]
      exact hfb

theorem agrees_alike (hO : O.Sound) {As : List Ty} {f : Value} (hf : BaseFun O P As f)
    {h h' : Value} (hp' : ptypes O h' = some As) (hal : Alike O P noEnv As h h') :
    AgreesAt O P As f h → AgreesAt O P As f h' := by
  intro ⟨_, ha⟩
  refine ⟨hp', fun vs hvs a => ?_⟩
  rcases hal vs hvs with ⟨h1, h2⟩ | ⟨a1, b1, h1, h2, h3⟩
  · exact ⟨fun hfa => (h1 a ((ha vs hvs a).1 hfa)).elim, fun hh => (h2 a hh).elim⟩
  · have hfa1 := (ha vs hvs a1).2 h1
    have hb1 : a1 = b1 := (value_eq_base' hO (hf vs hvs a1 hfa1) b1).1 h3
    subst hb1
    exact ⟨fun hfa => Has.unique hO hfa1 hfa ▸ h2, fun hh => Has.unique hO h2 hh ▸ hfa1⟩

/-- Values of the same class have the values of `f`, where one does. -/
theorem agrees_same (hO : O.Sound) (hR : O.Respects) {As : List Ty}
    (hAs : ∀ T ∈ As, BaseTy T) {f : Value} (hf : BaseFun O P As f) {h h' : Value}
    (hs : XSame O P h h') : AgreesAt O P As f h ↔ AgreesAt O P As f h' :=
  gen_iff (p := AgreesAt O P As f) (fun a b hab => by
    rcases hab with hev | ⟨Ts, hpa, hpb, h1, h2⟩
    · exact agrees_ev hO hR hAs hf hev
    · constructor
      · intro hag
        have hT : Ts = As := Option.some.inj (hpa.symm.trans hag.1)
        subst hT
        exact agrees_alike hO hf hpb h1 hag
      · intro hag
        have hT : Ts = As := Option.some.inj (hpb.symm.trans hag.1)
        subst hT
        exact agrees_alike hO hf hpa h2 hag) hs

/-- A function value that the oracle types from types of `BaseTy` to one has parameters of these
types and values of `BaseV`. -/
theorem typed_fun (hO : O.Sound) {f : Value} {As : List Ty} {B : Ty} (hAs : ∀ T ∈ As, BaseTy T)
    (hB : BaseTy B) (hd : O.Det (.has_type P noEnv f (.FunctionType As B)) true) :
    ptypes O f = some As ∧ BaseFun O P As f := by
  have hw := hd.wf
  have h0 : O.has_type P noEnv f (.FunctionType As B) = true := hO.det hd
  have h := h0
  rw [hO.has_type _ _ _ _ hw] at h
  cases f <;> simp at h
  case ClosureV ps b env =>
    refine ⟨by
      simp only [ptypes]
      rw [h.1.1, env_types, resolve_all_base hO _ hAs, erase_all_base hAs],
      fun vs hvs a ⟨n, hn⟩ => ?_⟩
    exact (has_type_base hO hB noEnv noEnv a).2 (apply_has_type hO hw h0 hvs hn)

/-- The extensional equality of a function value of a type from types of `BaseTy` to one, to a
value, is determined, where the values of both at the arguments of these types are the same with
all answers that agree with determination, so `ftruth` decides it. -/
theorem det_ext_equal_typed (hO : O.Sound) {f : Value} {As : List Ty} {B : Ty}
    (hAs : ∀ T ∈ As, BaseTy T) (hB : BaseTy B)
    (hd : O.Det (.has_type P noEnv f (.FunctionType As B)) true) (g : Value)
    (hfx : ∀ vs, O.have_types P noEnv vs As = true → HasFixed O P f vs)
    (hgx : ∀ vs, O.have_types P noEnv vs As = true → HasFixed O P g vs) :
    O.Det (.ext_equal P f g) (O.ext_equal P f g) := by
  obtain ⟨hp, hf⟩ := typed_fun hO hAs hB hd
  cases f <;> simp only [ptypes, reduceCtorEq] at hp
  case ClosureV ps b env =>
    cases hp
    exact hO.det_answer (wf_ext_equal_closure hO hAs (fun vs hvs n x hx =>
      hf vs hvs x ⟨n, hx⟩) hfx hgx)

/-- Function values with values of `BaseV` have the same values either way. -/
theorem alike_symm (hO : O.Sound) {As : List Ty} {f g : Value} (hf : BaseFun O P As f)
    (h : Alike O P noEnv As f g) : Alike O P noEnv As g f := by
  intro vs hvs
  rcases h vs hvs with ⟨h1, h2⟩ | ⟨a, b', h1, h2, h3⟩
  · exact .inl ⟨h2, h1⟩
  · have hab : a = b' := (value_eq_base' hO (hf vs hvs a h1) b').1 h3
    subst hab
    exact .inr ⟨a, a, h2, h1, h3⟩

/-- Function values that the semantics compares equal have the same values: `value_eq` doesn't
compare closures. -/
theorem alike_of_value_eq (hO : O.Sound) {As : List Ty} {f g : Value}
    (hpf : ptypes O f = some As) (h : O.value_eq P fuel f g = .Ok true) :
    Alike O P noEnv As f g := by
  cases f <;> try (simp [ptypes] at hpf; done)
  rw [value_eq_closure hO] at h
  cases h

/-- Function values that are equal, of functions whose values are of `BaseV`, have the same
values. -/
theorem alike_of_ext_equal (hO : O.Sound) (hE : IsExt P) {As : List Ty}
    (hAs : ∀ T ∈ As, BaseTy T) {f g : Value} (hpf : ptypes O f = some As)
    (hf : BaseFun O P As f)
    (hw : ExtEqn O P f g) (h : O.ext_equal P f g = true) : Alike O P noEnv As f g := by
  cases f <;> try (simp [ptypes] at hpf; done)
  rename_i ps b env
  simp only [ptypes, Option.some.injEq] at hpf
  cases g
  case ClosureV ps' b' env' =>
    rw [ext_equal_closure hO hE hw] at h
    intro vs hvs
    rcases h vs (by rw [hpf]; exact hvs) with h1 |
      ⟨a, c, ha, hc, he⟩
    · exact .inl h1
    · refine .inr ⟨a, c, ha, hc, ?_⟩
      exact (ext_equal_base hO (hf vs hvs a ha) c).1 he
  all_goals
    have e := hw
    unfold ExtEqn at e
    answer_rhs e
    have h' : O.answer (.ext_equal P _ _) = true := h
    rw [e] at h'
    obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
    simp at h'

/-- The semantics doesn't compare a function value by `value_eq`. -/
theorem value_eq_agrees (hO : O.Sound) {As : List Ty} {f g : Value} (hpf : ptypes O f = some As)
    {c : Bool} (h : O.value_eq P fuel f g = .Ok c) : O.value_eq P fuel f g = .Ok true := by
  cases f <;> try (simp [ptypes] at hpf; done)
  rw [value_eq_closure hO] at h
  cases h

/-! ## One integer per class -/

/-- The value chosen in the class of `v`. -/
noncomputable def xrep (O : Oracle) (P : Program) (v : Value) : Value :=
  Classical.choose (⟨v, XSame.refl v⟩ : ∃ w, XSame O P v w)

theorem xrep_same (v : Value) : XSame O P v (xrep O P v) :=
  Classical.choose_spec (⟨v, XSame.refl v⟩ : ∃ w, XSame O P v w)

theorem xrep_eq {v w : Value} (h : XSame O P v w) : xrep O P v = xrep O P w :=
  choose_congr (funext fun _ => propext ⟨fun a => .trans (.symm h) a, fun a => .trans h a⟩) _ _

/-- The integer of the class of `v`. -/
noncomputable def xcode (O : Oracle) (P : Program) (v : Value) : Int :=
  Inox.Countable.valueCode (xrep O P v)

theorem xcode_eq_iff {v w : Value} : xcode O P v = xcode O P w ↔ XSame O P v w := by
  constructor
  · intro h
    have := Inox.Countable.valueCode_inj h
    exact .trans (xrep_same v) (this ▸ .symm (xrep_same w))
  · intro h; simp only [xcode, xrep_eq h]

/-- The coding of the function values by the classes of closures with the same values. -/
noncomputable def extCodes (O : Oracle) (P : Program) : FunCodes :=
  ⟨xcode O P, fun h => xcode_eq_iff.2 (Gen.map id (fun _ _ h => .inl h) h)⟩

variable {D : List Data}

/-- Values of a type of `BaseTy` that are the same value of Logos are the same. -/
theorem eq_of_trV_base [FunTyping] [FunCodes] {v w : Value} {T : Ty} (hT : ArgTy T)
    (hb : BaseTy T) (hv : HasV D v T) (hw : HasV D w T) (h : trV D v = trV D w) : v = w := by
  cases T <;> try exact hb.elim
  case IntegerType =>
    obtain ⟨i, rfl⟩ := hasV_int hv; obtain ⟨j, rfl⟩ := hasV_int hw
    simp only [trV, Smtm.SmtValue.Numeral.injEq] at h; rw [h]
  case BooleanType =>
    obtain ⟨i, rfl⟩ := hasV_bool hv; obtain ⟨j, rfl⟩ := hasV_bool hw
    simp only [trV, Smtm.SmtValue.Boolean.injEq] at h; rw [h]
  case BVType s w' =>
    obtain ⟨x, rfl, -⟩ := hasV_bv hv; obtain ⟨y, rfl, -⟩ := hasV_bv hw
    simp only [trV, Smtm.SmtValue.Binary.injEq] at h; rw [h.2]

theorem eqs_of_trV_base [FunTyping] [FunCodes] : ∀ {vs ws : List Value} {Ts : List Ty},
    ArgTys Ts → (∀ T ∈ Ts, BaseTy T) → List.Forall₂ (HasV D) vs Ts →
    List.Forall₂ (HasV D) ws Ts → vs.map (trV D) = ws.map (trV D) → vs = ws
  | [], [], _, _, _, _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, hT, hb, .cons hv hvs, .cons hw hws, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [eq_of_trV_base (hT _ List.mem_cons_self) (hb _ List.mem_cons_self) hv hw h.1,
      eqs_of_trV_base (fun T hm => hT T (List.mem_cons_of_mem _ hm))
        (fun T hm => hb T (List.mem_cons_of_mem _ hm)) hvs hws h.2]

/-- With the coding by the closures with the same values, closures are the same value of Logos
exactly when they are of the same class. -/
theorem trV_closure_iff {f g : Value} {As Bs : List Ty} (hf : ptypes O f = some As)
    (hg : ptypes O g = some Bs) :
    (letI := extCodes O P; trV D f = trV D g) ↔ XSame O P f g := by
  letI := extCodes O P
  cases f <;> try (simp [ptypes] at hf; done)
  cases g <;> try (simp [ptypes] at hg; done)
  simp only [trV, Smtm.SmtValue.Numeral.injEq]
  exact xcode_eq_iff

/-- Two function values of different classes have arguments where one has a value and the other
has none or another one. -/
theorem witness_of_ne (hO : O.Sound) {As : List Ty} {f g : Value} (hpf : ptypes O f = some As)
    (hf : BaseFun O P As f) (hpg : ptypes O g = some As) (h : ¬XSame O P f g) :
    ∃ vs, O.have_types P noEnv vs As = true ∧
      ¬(((∀ a, ¬Has O P f vs a) ∧ (∀ a, ¬Has O P g vs a)) ∨
        ∃ a, Has O P f vs a ∧ Has O P g vs a) := by
  refine Classical.byContradiction fun hn => h ?_
  have hal : Alike O P noEnv As f g := by
    intro vs hvs
    rcases Classical.not_not.mp (fun hc => hn ⟨vs, hvs, hc⟩) with h1 | ⟨a, h1, h2⟩
    · exact .inl h1
    · exact .inr ⟨a, a, h1, h2, (value_eq_base' hO (hf vs hvs a h1) a).2 rfl⟩
  exact .step (.inr ⟨As, hpf, hpg, hal, alike_symm hO hf hal⟩)

/-- Two function values of different integers, with the coding by the closures with the same
values, have arguments of their types where one has a value and the other has none, or where both
have values that differ: the witnesses that the check takes two function values to differ by
(`WitV` of `Inox/Reached.lean`) exist. -/
theorem witness_differ (hO : O.Sound) {As : List Ty} {f g : Value} (hpf : ptypes O f = some As)
    (hf : BaseFun O P As f) (hpg : ptypes O g = some As)
    (h : letI := extCodes O P; trV D f ≠ trV D g) :
    ∃ vs, O.have_types P noEnv vs As = true ∧
      (((∀ a, ¬Has O P f vs a) ∧ ∃ a, Has O P g vs a) ∨
        ((∃ a, Has O P f vs a) ∧ ∀ a, ¬Has O P g vs a) ∨
        ∃ a b, Has O P f vs a ∧ Has O P g vs b ∧ a ≠ b) := by
  obtain ⟨vs, hvs, hn⟩ := witness_of_ne hO hpf hf hpg
    (fun hx => h ((trV_closure_iff hpf hpg).2 hx))
  refine ⟨vs, hvs, ?_⟩
  by_cases h1 : ∃ a, Has O P f vs a
  · by_cases h2 : ∃ b, Has O P g vs b
    · obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      exact .inr (.inr ⟨a, b, ha, hb, fun e => hn (.inr ⟨a, ha, e ▸ hb⟩)⟩)
    · exact .inr (.inl ⟨h1, fun a ha => h2 ⟨a, ha⟩⟩)
  · by_cases h2 : ∃ b, Has O P g vs b
    · exact .inl ⟨fun a ha => h1 ⟨a, ha⟩, h2⟩
    · exact absurd (.inl ⟨fun a ha => h1 ⟨a, ha⟩, fun a ha => h2 ⟨a, ha⟩⟩) hn

/-- With the coding by the closures with the same values, two function values from types of
`BaseTy` to one that have the same results at every list of arguments and every fuel are the same
value of Logos: the condition `AppExt` of `Inox/Reached.lean` on the dispatchers of these
types. -/
theorem trV_eq_of_fapply_eq (hO : O.Sound) {As : List Ty} {B : Ty} (hAb : ∀ T ∈ As, BaseTy T)
    (hBb : BaseTy B) {f g : Value}
    (hf : letI := oracleTyping O P; letI := extCodes O P; HasV D f (.FunctionType As B))
    (hg : letI := oracleTyping O P; letI := extCodes O P; HasV D g (.FunctionType As B))
    (h : ∀ n vs, fapply noGraph O P n f vs = fapply noGraph O P n g vs) :
    letI := oracleTyping O P; letI := extCodes O P; trV D f = trV D g := by
  letI := oracleTyping O P
  letI := extCodes O P
  obtain ⟨hpf, hbf⟩ :=
    typed_fun hO hAb hBb (det_of_hasV_arg' (P := P) hO (T := .FunctionType As B) trivial hf)
  obtain ⟨hpg, -⟩ :=
    typed_fun hO hAb hBb (det_of_hasV_arg' (P := P) hO (T := .FunctionType As B) trivial hg)
  have hal : Alike O P noEnv As f g := by
    intro vs hvs
    by_cases hh : ∃ a, Has O P f vs a
    · obtain ⟨a, n, hn⟩ := hh
      refine .inr ⟨a, a, ⟨n, hn⟩, ⟨n, ?_⟩, (value_eq_base' hO (hbf vs hvs a ⟨n, hn⟩) a).2 rfl⟩
      have := h n vs
      rw [fapply_none_of_hasV O P hf, fapply_none_of_hasV O P hg] at this
      rw [← this]; exact hn
    · refine .inl ⟨fun a ha => hh ⟨a, ha⟩, fun a ⟨n, hn⟩ => hh ⟨a, n, ?_⟩⟩
      have := h n vs
      rw [fapply_none_of_hasV O P hf, fapply_none_of_hasV O P hg] at this
      rw [this]; exact hn
  exact (trV_closure_iff hpf hpg).2 (.step (.inr ⟨As, hpf, hpg, hal, alike_symm hO hbf hal⟩))

/-- A dispatcher of the function values from `As` to `B`, types of integers, Booleans and
bit-vectors, is one of the typing of the programs without a graph that compare functions by
their values, where the oracle types the function values and answers alike on equivalent values,
and the integers of the function values are those of the classes of closures with the same
values: function values with the same integer have the same values, and the semantics compares
two of them equal exactly when they have the same integer. -/
theorem appSig_ext (hO : O.Sound) (hR : O.Respects) (hE : IsExt P) {s : Sig} {As : List Ty}
    {B : Ty} (happ : s.app = true) (hps : s.params.map Prod.snd = .FunctionType As B :: As)
    (hret : s.ret = B) (hAs : ArgTys As) (hAb : ∀ T ∈ As, BaseTy T) (hB : ArgTy B)
    (hBb : BaseTy B)
    (hno : match P with | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs s.name ≠ .Ok fd) :
    letI := oracleTyping O P; letI := extCodes O P; AppSig noGraph O P D s := by
  letI := oracleTyping O P
  letI := extCodes O P
  have htyped : ∀ {f : Value}, HasV D f (.FunctionType As B) →
      ptypes O f = some As ∧ BaseFun O P As f := fun hf =>
    typed_fun hO hAb hBb (det_of_hasV_arg' (P := P) hO (T := .FunctionType As B) trivial hf)
  refine ⟨happ, rfl, hno, fun n f vs v hvs ha => ?_, fun n f vs v f' vs' hvs hvs' he ha => ?_,
    fun _ T f g c hT hf hg he => ?_⟩
  · rw [hps] at hvs
    rw [hret]
    cases hvs with
    | cons hf hvs =>
    rw [fapply_none_of_hasV O P hf] at ha
    have hfT := has_type_of_hasV_arg' (P := P) hO (T := .FunctionType As B) trivial hf
    have hF : FragTy D B := by
      cases f <;> try (simp [HasV] at hf; done)
      exact hf.1.2
    exact hasV_of_has_type_arg hO hB hF (by cases B <;> first | exact hBb.elim | wf_leaf)
      (apply_has_type hO (det_of_hasV_arg' (P := P) hO (T := .FunctionType As B) trivial hf).wf hfT
        ((have_types_iff hO noEnv (have_types_wf_of_hasV hO hAs hvs)).2
          (have_types_of_hasV hO hAs hvs)) ha) ((pure_of_hasV O P hf).2 _ _ _ ha)
  · rw [hps] at hvs hvs'
    cases hvs with
    | cons hf hvs =>
    cases hvs' with
    | cons hf' hvs' =>
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨hpf, hbf⟩ := htyped hf
    obtain ⟨hpf', -⟩ := htyped hf'
    have hx : XSame O P f f' := (trV_closure_iff hpf hpf').1 he.1
    have hvv := eqs_of_trV_base hAs hAb hvs hvs' he.2
    subst hvv
    have hty := (have_types_iff hO noEnv (have_types_wf_of_hasV (P := P) hO hAs hvs)).2
      (have_types_of_hasV (P := P) hO hAs hvs)
    rw [fapply_none_of_hasV O P hf] at ha
    have hag := (agrees_same hO hR hAb hbf hx).1 ⟨hpf, fun _ _ _ => Iff.rfl⟩
    obtain ⟨m, hm⟩ := (hag.2 vs hty v).1 ⟨n, ha⟩
    exact ⟨m, v, by rw [fapply_none_of_hasV O P hf']; exact hm, rfl⟩
  · have hT' : T = .FunctionType As B := by
      cases hp : s.params with
      | nil => simp [hp] at hps
      | cons q qs =>
        rw [hp] at hps hT
        simp only [List.map_cons, List.cons.injEq] at hps
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hT
        rw [← hT, hps.1]
    subst hT'
    obtain ⟨hpf, hbf⟩ := htyped hf
    obtain ⟨hpg, -⟩ := htyped hg
    cases c with
    | true =>
      have hal := alike_of_value_eq hO hpf he
      exact (decide_eq_true ((trV_closure_iff hpf hpg).2
        (.step (.inr ⟨As, hpf, hpg, hal, alike_symm hO hbf hal⟩)))).symm
    | false =>
      refine (decide_eq_false fun h => ?_).symm
      have hag := (agrees_same hO hR hAb hbf ((trV_closure_iff hpf hpg).1 h)).1
        ⟨hpf, fun _ _ _ => Iff.rfl⟩
      have := value_eq_agrees hO hpf he
      rw [he] at this
      cases this

end Inox.Bridge
