/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ArgSteps
public import Inox.Joined.FreeVars
public import Inox.Joined.TypedEval
public import Inox.Joined.Never
public import Inox.Joined.PerClass
public import Inox.Local
public import Inox.MonoAll
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# What is known of the variables in scope

`Known` has what is known, where an expression is evaluated, of the values of the variables in scope:
the function values that have values at every argument of some types (`funs`), the expressions that
have a value (`vals`), the conditions that hold or fail (`trues`), and the types of lambdas (`lams`). `KnownV` says that an
environment is so. What is known stays so under binders that don't bind the variables that it is
about (`Known.keep`, `knownV_keep`), and the branches of a conditional know its condition
(`Known.assume`, `knownV_assume`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- A function, at the type arguments `θ`, that has a value, of the type `U` for the semantics if there is one, at all
arguments that are of the types `Ts` for the semantics. -/
structure ValuedCall where
  fn : Callee
  θ : List Ty
  Ts : List Ty
  U : Option Ty

/-- What is known of the values of the variables in scope. -/
structure Known where
  /-- Variables of function values that have values at every argument of these types. -/
  funs : List (Id × List Ty) := []
  /-- Expressions that have a value. -/
  vals : List Expr := []
  /-- Expressions that have a value of these types for the semantics. -/
  tvals : List (Expr × Ty) := []
  /-- Conditions, with their value. -/
  trues : List (Bool × Expr) := []
  /-- The types of the values of lambdas for the semantics, where the given conditions have their values and the values of
  the variables are of the given types for the semantics. -/
  lams : List (Bool × Expr) → List (Id × Ty) → Expr → Option Ty := fun _ _ _ => none
  /-- Functions that have values at arguments of some types for the semantics. -/
  calls : List ValuedCall := []
  /-- Functions in whose bodies the expression is: these aren't looked into again. -/
  seen : List Id := []

/-- The condition `e`, of the value `b`, and those, `n` deep, whose value this determines. -/
def truths : Nat → Bool → Expr → List (Bool × Expr)
  | 0, b, e => [(b, e)]
  | n + 1, b, e => (b, e) :: match e with
    | .Not a => truths n (!b) a
    | .And es => if b then es.flatMap (truths n true) else []
    | .Or es => if b then [] else es.flatMap (truths n false)
    | .Implies a c => if b then [] else truths n true a ++ truths n false c
    | _ => []

/-- What is known of the variables that `q` keeps. -/
def Known.keep (K : Known) (q : Id → Bool) : Known where
  funs := K.funs.filter fun p => q p.1
  vals := K.vals.filter fun e => (fvE e).all q
  tvals := K.tvals.filter fun p => (fvE p.1).all q
  trues := K.trues.filter fun p => (fvE p.2).all q
  lams := K.lams
  calls := K.calls
  seen := K.seen

/-- What is known where the condition `e` has the value `b` too. -/
def Known.assume (K : Known) (b : Bool) (e : Expr) : Known :=
  { K with trues := truths 1000 b e ++ K.trues }

/-- The expression has a value. -/
def Known.hasVal (K : Known) (e : Expr) : Bool := K.vals.any (exprBeq · e)

/-- The type of the value of the expression for the semantics. -/
def Known.tyOf (K : Known) (e : Expr) : Option Ty := (K.tvals.find? fun p => exprBeq p.1 e).map (·.2)

/-- The value of a numeral. -/
def numeralV : Expr → Option Value
  | .IntegerLiteral n => some (.IntV n)
  | .FractionLiteral n d => match real n d with
    | .Ok v => some v
    | _ => none
  | _ => none

/-- The operands of a comparison of numbers, and what it gives for their values. -/
def numCmp : Expr → Option (Expr × Expr × (Value → Value → Result Bool))
  | .LessThan a b => some (a, b, arith_lt)
  | .GreaterThan a b => some (a, b, fun v w => arith_lt w v)
  | .LessEquals a b => some (a, b, arith_le)
  | .GreaterEquals a b => some (a, b, fun v w => arith_le w v)
  | .Equals a b => some (a, b, fun v w => match v, w with
    | .IntV i, .IntV j => .Ok (decide (i = j))
    | .RealV n d, .RealV n' d' => .Ok (decide (n = n' ∧ d = d'))
    | _, _ => .Stuck)
  | _ => none

/-- The value of `a` isn't `z`: a comparison with a numeral has another value at `z` than it is known to have. -/
def Known.isnt (K : Known) (z : Value) (a : Expr) : Bool :=
  let other := fun (b : Bool) (r : Result Bool) => match r with
    | .Ok b' => b' != b
    | _ => false
  K.trues.any fun p => match numCmp p.2 with
    | some (x, y, f) => exprBeq x a && (numeralV y).any (fun l => other p.1 (f z l)) ||
      exprBeq y a && (numeralV x).any (fun l => other p.1 (f l z))
    | none => false

/-- The value of `a` isn't of the constructor `c`. -/
def Known.notCtor (K : Known) (a : Expr) (c : Id) : Bool :=
  K.trues.any fun
    | (b, .IsConstructor a' c') => (if b then c' != c else c' == c) && exprBeq a' a
    | _ => false

variable {A : Ask} {O : Oracle} {P : Program}

/-- The function values of the variables of `F` have values at every argument of the types that `F`
gives. -/
def FunsV (A : Ask) (O : Oracle) (P : Program) (F : List (Id × List Ty)) (vs : List Binding) : Prop :=
  ∀ f Ts w, F.lookup f = some Ts → lookup_var vs f = .Ok w →
    ∀ xs, TCVLA A P Ts xs → ∃ r, Has O P w xs r

/-- The variables of `S` have values in the environment of the types that `S` gives them for the
semantics, of a sound oracle that admits every closure, in a program of total functions where `S`
is not empty. -/
def TysV (O : Oracle) (P : Program) (S : List (Id × Ty)) (vs : List Binding) : Prop :=
  (S ≠ [] → O.Sound ∧ O.TypingWF P ∧ TotalFns P) ∧
    ∀ x T, S.lookup x = some T → ∃ v, lookup_var vs x = .Ok v ∧ O.has_type P (.Env [] []) v T = true

/-- The result of a call. -/
noncomputable def calledAt (O : Oracle) (P : Program) (n : Int) (g : Callee) (tps : List Ty) (tys : List TypeBinding)
    (xs : List Value) : Result Value :=
  match g with
  | .DefinedFun f => call O P true n f tps tys xs
  | .UninterpretedFun f => callInterp O P true n f tps tys xs
  | .Assumption .. => .Stuck

/-- The functions of `W` have values, of the types that it gives, at all arguments that the checker and the semantics type as
it says, at type arguments that are so in every environment of types. -/
def ValuedCalls (O : Oracle) (P : Program) (W : List ValuedCall) : Prop :=
  ∀ w ∈ W, ∀ (tps : List Ty) (tys : List TypeBinding) (xs : List Value),
    erase_all (Intended.resolveA tys tps) = w.θ → TCVLA (.none O) P w.Ts xs →
    List.Forall₂ (fun x T => O.has_type P (.Env [] []) x T = true) xs w.Ts →
    ∃ n r, calledAt O P n w.fn tps tys xs = .Ok r ∧ ∀ U, w.U = some U → O.has_type P (.Env [] []) r U = true

/-- What `K` says holds of the values that the environment gives. -/
structure KnownV (A : Ask) (O : Oracle) (P : Program) (tys : List TypeBinding) (K : Known)
    (vs : List Binding) : Prop where
  funs : FunsV A O P K.funs vs
  vals : ∀ e ∈ K.vals, ∃ v m, eval O P true m (.Env tys vs) e = .Ok v
  trues : ∀ p ∈ K.trues, ∃ m, eval O P true m (.Env tys vs) p.2 = .Ok (.BoolV p.1)
  lams : ∀ C S l T us τ, K.lams C S l = some T → S ≠ [] → TysV O P S us → τ = tys ∨ τ = [] →
    (∀ p ∈ C, ∃ m, eval O P true m (.Env τ us) p.2 = .Ok (.BoolV p.1)) →
    ∃ v m, eval O P true m (.Env τ us) l = .Ok v ∧ O.has_type P (.Env [] []) v T = true
  calls : ValuedCalls O P K.calls
  tvals : ∀ p ∈ K.tvals, ∃ v m, eval O P true m (.Env tys vs) p.1 = .Ok v ∧ O.has_type P (.Env [] []) v p.2 = true

theorem valuedCalls_nil : ValuedCalls O P [] := fun _ h => by cases h

/-- What is known of function values alone. -/
theorem knownV_funs {tys : List TypeBinding} {vs : List Binding} {F : List (Id × List Ty)}
    (h : FunsV A O P F vs) : KnownV A O P tys { funs := F } vs :=
  ⟨h, fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h, valuedCalls_nil, fun _ h => by simp at h⟩

theorem knownV_nil {tys : List TypeBinding} {vs : List Binding} : KnownV A O P tys {} vs :=
  ⟨fun _ _ _ hf => by simp at hf, fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h, valuedCalls_nil, fun _ h => by simp at h⟩

/-- What is known of lambdas alone, which is so in every environment without bindings of types. -/
theorem knownV_lams {tys : List TypeBinding} {K : Known} {vs vs' : List Binding} (h : KnownV A O P tys K vs) {A' : Ask} :
    KnownV A' O P [] { lams := K.lams } vs' :=
  ⟨fun _ _ _ hf => by simp at hf, fun _ h => by simp at h, fun _ h => by simp at h,
    fun C S l T us _ hl hS hu hτ => h.lams C S l T us _ hl hS hu (.inr (hτ.elim id id)), valuedCalls_nil, fun _ h => by simp at h⟩

/-- What is known in the body of a function: of lambdas, where it has no type parameters, and of calls. -/
def Known.inBody (K : Known) (f : Id) (tparams : List Id) : Known where
  lams := if tparams.isEmpty then K.lams else fun _ _ _ => none
  calls := K.calls
  seen := f :: K.seen

theorem knownV_inBody {tys tys0 : List TypeBinding} {K : Known} {vs vs' : List Binding} (h : KnownV A O P tys0 K vs) {A' : Ask}
    {f : Id} {tparams : List Id} {tps : List Ty} :
    KnownV A' O P (bind_types tparams tps tys) (K.inBody f tparams) vs' := by
  refine ⟨fun _ _ _ hf => by simp [Known.inBody] at hf, fun _ h => by simp [Known.inBody] at h,
    fun _ h => by simp [Known.inBody] at h, fun C S l T us τ hl hS hu hτ hC => ?_, h.calls, fun _ h => by simp [Known.inBody] at h⟩
  cases tparams with
  | nil => exact h.lams C S l T us τ hl hS hu (.inr (hτ.elim (fun h => by simpa [bind_types] using h) id)) hC
  | cons => simp [Known.inBody] at hl

theorem lookup_filter_some {β : Type} {q : Id → Bool} : ∀ {F : List (Id × β)} {f : Id} {b : β},
    (F.filter fun p => q p.1).lookup f = some b → q f = true ∧ F.lookup f = some b
  | [], _, _, h => by simp at h
  | (g, c) :: F, f, b, h => by
    rw [List.filter_cons] at h
    by_cases hf : f = g
    · subst hf
      split at h
      · next hq => exact ⟨hq, by simpa using h⟩
      · next hq => exact absurd (lookup_filter_some h).1 hq
    · have hb : (f == g) = false := by simpa using hf
      rw [List.lookup_cons, hb]
      split at h
      · rw [List.lookup_cons, hb] at h; exact lookup_filter_some h
      · exact lookup_filter_some h

/-- The function values of `F` but of the variables bound are those of the environment extended. -/
theorem funsV_bind {F : List (Id × List Ty)} {vs bs : List Binding} (h : FunsV A O P F vs)
    {ids : List Id} {xs : List Value} (hb : bind_all ids xs = .Ok bs) {q : Id → Bool}
    (hq : ∀ f, q f = true → f ∉ ids) : FunsV A O P (F.filter fun p => q p.1) (append_env bs vs) := by
  intro f Ts w hf hw
  obtain ⟨h1, h2⟩ := lookup_filter_some hf
  rw [Inox.Bridge.lookup_bind_not vs hb (hq f h1)] at hw
  exact h f Ts w h2 hw

/-- What is known of the variables that `q` keeps holds in environments that give them the same
values. -/
theorem knownV_keep {tys : List TypeBinding} {K : Known} {vs vs' : List Binding}
    (h : KnownV A O P tys K vs) {q : Id → Bool}
    (hq : ∀ x, q x = true → lookup_var vs' x = lookup_var vs x) : KnownV A O P tys (K.keep q) vs' := by
  have hev : ∀ {e : Expr}, (fvE e).all q = true → ∀ m,
      eval O P true m (.Env tys vs') e = eval O P true m (.Env tys vs) e := fun he m =>
    Inox.Local.eval_local (fun z hz => hq z (List.all_eq_true.mp he z (fvE_sound _ hz))) m
  refine ⟨fun f Ts w hf hw => ?_, fun e he => ?_, fun p hp => ?_, h.lams, h.calls, fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := lookup_filter_some hf
    rw [hq f h1] at hw
    exact h.funs f Ts w h2 hw
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp he
    simp only [hev h2]
    exact h.vals e h1
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
    simp only [hev h2]
    exact h.trues p h1
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
    simp only [hev h2]
    exact h.tvals p h1

theorem of_eval_bool {m : Int} {env : Env} {e : Expr} {b : Bool}
    (h : eval_bool O P true m env e = .Ok b) : eval O P true m env e = .Ok (.BoolV b) := by
  unfold eval_bool at h
  split at h
  · next v hv => cases v <;> simp_all
  · cases h
  · cases h

theorem eval_and_all {m : Int} {env : Env} : ∀ {es : List Expr},
    eval_and O P true m env es = .Ok (.BoolV true) →
      ∀ e ∈ es, eval O P true m env e = .Ok (.BoolV true)
  | [], _, _, he => by cases he
  | a :: es, h, e, he => by
    rw [eval_and] at h
    split at h
    · next c hc =>
      cases c
      · simp at h
      · simp only [dite_true] at h
        rcases List.mem_cons.mp he with rfl | he
        · exact of_eval_bool hc
        · exact eval_and_all h e he
    · cases h
    · cases h

theorem eval_or_none {m : Int} {env : Env} : ∀ {es : List Expr},
    eval_or O P true m env es = .Ok (.BoolV false) →
      ∀ e ∈ es, eval O P true m env e = .Ok (.BoolV false)
  | [], _, _, he => by cases he
  | a :: es, h, e, he => by
    rw [eval_or] at h
    split at h
    · next c hc =>
      cases c
      · simp only [Bool.false_eq_true, dite_false] at h
        rcases List.mem_cons.mp he with rfl | he
        · exact of_eval_bool hc
        · exact eval_or_none h e he
      · simp at h
    · cases h
    · cases h

/-- The conditions of `truths` have the values that it gives. -/
theorem truths_ok {m : Int} {env : Env} : ∀ {n : Nat} {b : Bool} {e : Expr},
    eval O P true m env e = .Ok (.BoolV b) →
      ∀ p ∈ truths n b e, eval O P true m env p.2 = .Ok (.BoolV p.1)
  | 0, b, e, h, p, hp => by
    rw [truths, List.mem_singleton] at hp; subst hp; exact h
  | n + 1, b, e, h, p, hp => by
    unfold truths at hp
    rcases List.mem_cons.mp hp with rfl | hp1
    · exact h
    clear hp
    rename' hp1 => hp
    split at hp
    · next a =>
      refine truths_ok ?_ p hp
      rw [eval] at h
      split at h
      · next c hc =>
        cases h
        rw [Bool.not_not]
        exact of_eval_bool hc
      · cases h
      · cases h
    · next es =>
      split at hp
      · next hb =>
        subst hb
        obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
        rw [eval] at h
        exact truths_ok (eval_and_all h a ha) p hp
      · simp at hp
    · next es =>
      split at hp
      · simp at hp
      · next hb =>
        rw [Bool.not_eq_true] at hb
        subst hb
        obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
        rw [eval] at h
        exact truths_ok (eval_or_none h a ha) p hp
    · next a c =>
      split at hp
      · simp at hp
      · next hb =>
        rw [Bool.not_eq_true] at hb
        subst hb
        have ha : eval O P true m env a = .Ok (.BoolV true) ∧
            eval O P true m env c = .Ok (.BoolV false) := by
          rw [eval] at h
          split at h
          · next d hd =>
            cases d
            · simp at h
            · simp only [dite_true] at h
              split at h
              · next d' hd' =>
                cases h
                exact ⟨of_eval_bool hd, of_eval_bool hd'⟩
              · cases h
              · cases h
          · cases h
          · cases h
        rcases List.mem_append.mp hp with hp | hp
        · exact truths_ok ha.1 p hp
        · exact truths_ok ha.2 p hp
    · simp at hp

/-- What is known where a condition has a value. -/
theorem knownV_assume {tys : List TypeBinding} {K : Known} {vs : List Binding}
    (h : KnownV A O P tys K vs) {m : Int} {b : Bool} {e : Expr}
    (he : eval O P true m (.Env tys vs) e = .Ok (.BoolV b)) :
    KnownV A O P tys (K.assume b e) vs :=
  ⟨h.funs, h.vals, fun p hp => (List.mem_append.mp hp).elim (fun hp => ⟨m, truths_ok he p hp⟩)
    (h.trues p), h.lams, h.calls, h.tvals⟩

/-- An expression that has a value, as known. -/
theorem Known.hasVal_ok {tys : List TypeBinding} {K : Known} {vs : List Binding}
    (h : KnownV A O P tys K vs) {e : Expr} (he : K.hasVal e = true) :
    ∃ v m, eval O P true m (.Env tys vs) e = .Ok v := by
  obtain ⟨a, ha, he⟩ := List.any_eq_true.mp he
  rw [← exprBeq_eq _ _ he]
  exact h.vals a ha

theorem Known.tyOf_ok {tys : List TypeBinding} {K : Known} {vs : List Binding}
    (h : KnownV A O P tys K vs) {e : Expr} {T : Ty} (he : K.tyOf e = some T) :
    ∃ v m, eval O P true m (.Env tys vs) e = .Ok v ∧ O.has_type P (.Env [] []) v T = true := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp he
  have hb := List.find?_some hp
  rw [← exprBeq_eq _ _ hb]
  exact h.tvals p (List.mem_of_find?_eq_some hp)

theorem numeralV_eval {e : Expr} {v : Value} (h : numeralV e = some v) (m : Int) (env : Env) : eval O P true m env e = .Ok v := by
  unfold numeralV at h
  split at h
  · cases h; rw [eval]
  · next n d =>
    split at h
    · next hr => cases h; rw [eval, hr]
    · cases h
  · cases h

/-- The value of a comparison of numbers is that of the values of its operands. -/
theorem numCmp_eval (hO : O.SoundRest) {e x y : Expr} {f : Value → Value → Result Bool} (h : numCmp e = some (x, y, f)) {m : Int}
    {env : Env} {b : Bool} (he : eval O P true m env e = .Ok (.BoolV b)) :
    ∃ v w, eval O P true m env x = .Ok v ∧ eval O P true m env y = .Ok w ∧ ∀ c, f v w = .Ok c → c = b := by
  unfold numCmp at h
  split at h <;> cases h <;> rw [eval] at he <;> split at he <;> try cases he
  all_goals
    next v hv =>
    split at he <;> try cases he
    next w hw =>
    refine ⟨v, w, hv, hw, fun c hc => ?_⟩
    first
      | (rw [hc] at he; cases he; rfl)
      | (dsimp only at hc; rw [hc] at he; cases he; rfl)
      | (dsimp only at hc
         rw [hO.value_eq] at he
         split at hc <;> cases hc <;> simpa [equiv_value] using he)

/-- The value of an expression isn't `z`, as known. -/
theorem Known.isnt_ok (hO : EvalOk O P) {tys : List TypeBinding} {K : Known} {vs : List Binding}
    (h : KnownV A O P tys K vs) {a : Expr} {z : Value} (hc : K.isnt z a = true) {m : Int} {v : Value}
    (ha : eval O P true m (.Env tys vs) a = .Ok v) : v ≠ z := by
  rintro rfl
  obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp hc
  split at hc
  rotate_left
  · cases hc
  next x y f hf =>
  obtain ⟨k, hk⟩ := h.trues _ hp
  obtain ⟨v1, w1, h1, h2, h3⟩ := numCmp_eval hO.rest hf hk
  have up : ∀ {e u}, eval O P true k (.Env tys vs) e = .Ok u → eval O P true (max k m) (.Env tys vs) e = .Ok u :=
    fun h => (hO.eval (le_max_left k m) _ _).ok h
  have ha := (hO.eval (le_max_right k m) a (.Env tys vs)).ok ha
  have key : ∀ {r : Result Bool}, (match r with | .Ok b' => b' != p.1 | _ => false) = true → (∀ c, r = .Ok c → c = p.1) → False := by
    intro r hr h
    split at hr
    · simp [h _ rfl] at hr
    · cases hr
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨he, hl⟩ | ⟨he, hl⟩ <;> obtain rfl := exprBeq_eq _ _ he <;>
    obtain ⟨l, hl, hr⟩ := (Option.any_eq_true _ _).mp hl
  · have e1 := up h1; rw [ha] at e1; cases e1
    rw [numeralV_eval hl] at h2; cases h2
    exact key hr h3
  · have e1 := up h2; rw [ha] at e1; cases e1
    rw [numeralV_eval hl] at h1; cases h1
    exact key hr h3

/-- The value of an expression isn't of a constructor, as known. -/
theorem Known.notCtor_ok (hO : EvalOk O P) {tys : List TypeBinding} {K : Known} {vs : List Binding}
    (h : KnownV A O P tys K vs) {a : Expr} {c : Id} (hc : K.notCtor a c = true) {m : Int} {d : Id}
    {tps : List Ty} {xs : List Value} (ha : eval O P true m (.Env tys vs) a = .Ok (.ADTV d tps xs)) :
    d ≠ c := by
  rintro rfl
  obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp hc
  split at hc
  rotate_left
  · cases hc
  next b a' c' =>
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hc, he⟩ := hc
  obtain rfl := exprBeq_eq _ _ he
  obtain ⟨k, hk⟩ := h.trues _ hp
  dsimp only at hk
  rw [eval] at hk
  split at hk
  rotate_left
  · cases hk
  · cases hk
  next v hv =>
  have h1 := (hO.eval (le_max_left k m) a' (.Env tys vs)).ok hv
  rw [(hO.eval (le_max_right k m) a' (.Env tys vs)).ok ha] at h1
  cases h1
  cases b <;> simp_all

end Inox.Joined
