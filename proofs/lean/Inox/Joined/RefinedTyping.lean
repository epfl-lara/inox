/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BoolInv
public import Inox.Joined.InvTyped
public import Inox.Joined.OpenTyping
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The values of terms have their types, refinements and invariants included

A term is of a type in an environment (`EvalTy`) if Inox gives this type to its values, with any
answers that agree with determination. The types are any types of Inox: refined, dependent, of
function values, and of data with invariants and refined fields. The rules of this module give the
type of a term by those of its parts:

* a call is of the type of the result of the function if the arguments are of the types of the
  parameters and the contract of the function holds (`evalTy_call`),
* so is the application of a function value (`evalTy_app`, `evalTy_app_pi`),
* data has its type if its fields have theirs, as evaluation checks the invariant (`evalTy_adt`),
* a function value has its type if its body has the type of the result at all arguments that aren't
  determined not to be of the types of the parameters (`typed_closure`, `typed_closure_pi`),
* a value has a refinement of a type if it has the type and the predicate holds (`evalTy_refine`),
  which is what a verification condition says.
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Bridge
open Inox.QaFree

section
variable {O : Oracle} {P : Program}

/-- The value `v` has the type `T` in `E`, by determination. -/
abbrev HasTy (O : Oracle) (P : Program) (E : Env) (v : Value) (T : Ty) : Prop :=
  O.DetC QEquiv.SQ (.has_type P E v T) true

/-- The values of `e` in `E` have the type `T` in `E'`, whatever the answers that evaluation reads. -/
def EvalTyIn (O : Oracle) (P : Program) (E : Env) (e : Expr) (E' : Env) (T : Ty) : Prop :=
  ∀ qa, O.ConsistentC qa → ∀ n v, eval_with O qa P true n E e = .Ok v → HasTy O P E' v T

/-- The values of `e` in `E` have the type `T` there. -/
abbrev EvalTy (O : Oracle) (P : Program) (E : Env) (e : Expr) (T : Ty) : Prop := EvalTyIn O P E e E T

/-- The values of `es` in `E` have the types `Ts` in `E'`. -/
def EvalTys (O : Oracle) (P : Program) (E : Env) (es : List Expr) (E' : Env) (Ts : List Ty) : Prop :=
  ∀ qa, O.ConsistentC qa → ∀ n vs, eval_list_with O qa P true n E es = .Ok vs →
    O.DetC QEquiv.SQ (.have_types P E' vs Ts) true

/-- The values of `es` in `E` have the types of the parameters `ps` in `E'`, where the type of each
may read the parameters before it. -/
def EvalPs (O : Oracle) (P : Program) (E : Env) (es : List Expr) (E' : Env) (ps : List Param) : Prop :=
  ∀ qa, O.ConsistentC qa → ∀ n vs, eval_list_with O qa P true n E es = .Ok vs →
    O.DetC QEquiv.SQ (.params_have_types P E' vs ps) true

/-- With the answers of the oracle, the values of a term have its type. -/
theorem EvalTyIn.eval (hT : O.Answered) {E E' : Env} {e : Expr} {T : Ty} (h : EvalTyIn O P E e E' T)
    {n : Int} {v : Value} (he : eval_with O O.answer P true n E e = .Ok v) :
    O.has_type P E' v T = true :=
  hT.detC _ _ (h _ hT.consistentC _ _ he)

/-- A term of a type is of another one that its values have where they have the first. -/
theorem EvalTyIn.sub {E E' E'' : Env} {e : Expr} {T U : Ty} (h : EvalTyIn O P E e E' T)
    (hs : ∀ qa, O.ConsistentC qa → ∀ n v, eval_with O qa P true n E e = .Ok v →
      HasTy O P E' v T → HasTy O P E'' v U) : EvalTyIn O P E e E'' U :=
  fun qa hqa n v he => hs qa hqa n v he (h qa hqa n v he)

theorem evalTy_var {E E' : Env} {x : Id} {T : Ty}
    (h : ∀ v, lookup_var (env_vars E) x = .Ok v → HasTy O P E' v T) :
    EvalTyIn O P E (.Variable x) E' T := fun qa _ n v he => by
  rw [eval_with] at he; exact h v he

theorem evalTy_let {E E1 E' : Env} {x : Id} {a b : Expr} {A T : Ty} (ha : EvalTyIn O P E a E1 A)
    (hb : ∀ v, HasTy O P E1 v A → EvalTyIn O P (env_bind E x v) b E' T) :
    EvalTyIn O P E (.Let x a b) E' T := fun qa hqa n v he => by
  rw [eval_with] at he
  split at he
  · rename_i w hw
    exact hb w (ha qa hqa n w hw) qa hqa n v he
  all_goals cases he

theorem eval_bool_with_ok {qa : Question → Bool} {n : Int} {E : Env} {c : Expr} {b : Bool}
    (h : eval_bool_with O qa P true n E c = .Ok b) :
    eval_with O qa P true n E c = .Ok (.BoolV b) := by
  rw [eval_bool_with] at h
  split at h
  · rename_i w hw
    split at h
    · cases h; exact hw
    · cases h
  all_goals cases h

/-- The condition of an `if` evaluates to `b` with some answers. -/
def CondIs (O : Oracle) (P : Program) (E : Env) (c : Expr) (b : Bool) : Prop :=
  ∃ qa, O.ConsistentC qa ∧ ∃ n, eval_with O qa P true n E c = .Ok (.BoolV b)

theorem evalTy_if {E E' : Env} {c t e : Expr} {T : Ty}
    (ht : CondIs O P E c true → EvalTyIn O P E t E' T)
    (he : CondIs O P E c false → EvalTyIn O P E e E' T) :
    EvalTyIn O P E (.IfExpr c t e) E' T := fun qa hqa n v h => by
  rw [eval_with] at h
  split at h
  · rename_i b hb
    have hb := eval_bool_with_ok hb
    split at h
    · next h1 => subst h1; exact ht ⟨qa, hqa, n, hb⟩ qa hqa n v h
    · next h1 =>
      rw [Bool.not_eq_true] at h1; subst h1; exact he ⟨qa, hqa, n, hb⟩ qa hqa n v h
  all_goals cases h

theorem evalTy_assume {E E' : Env} {c e : Expr} {T : Ty}
    (he : CondIs O P E c true → EvalTyIn O P E e E' T) :
    EvalTyIn O P E (.Assume c e) E' T := fun qa hqa n v h => by
  rw [eval_with] at h
  split at h
  · rename_i b hb
    have hb := eval_bool_with_ok hb
    split at h
    · next h1 => subst h1; exact he ⟨qa, hqa, n, hb⟩ qa hqa n v h
    · cases h
  all_goals cases h

/-! ## Lists of terms -/

theorem eval_list_cons {qa : Question → Bool} {n : Int} {E : Env} {e : Expr} {es : List Expr}
    {vs : List Value} (h : eval_list_with O qa P true n E (e :: es) = .Ok vs) :
    ∃ v ws, vs = v :: ws ∧ eval_with O qa P true n E e = .Ok v ∧
      eval_list_with O qa P true n E es = .Ok ws := by
  rw [eval_list_with] at h
  split at h
  · rename_i v hv
    split at h
    · rename_i ws hws; cases h; exact ⟨v, ws, rfl, hv, hws⟩
    all_goals cases h
  all_goals cases h

variable (hT : O.Answered)
include hT

theorem evalTys_nil {E E' : Env} : EvalTys O P E [] E' [] := fun qa _ n vs h => by
  rw [eval_list_with] at h; cases h
  exact hT.step fun _ _ => by simp only [Oracle.rhsWith]

theorem evalTys_cons {E E' : Env} {e : Expr} {es : List Expr} {T : Ty} {Ts : List Ty}
    (h : EvalTyIn O P E e E' T) (hs : EvalTys O P E es E' Ts) :
    EvalTys O P E (e :: es) E' (T :: Ts) := fun qa hqa n vs he => by
  obtain ⟨v, ws, rfl, h1, h2⟩ := eval_list_cons he
  have h1 := h qa hqa n v h1
  have h2 := hs qa hqa n ws h2
  exact hT.step fun qa hq => by
    simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, Bool.and_self]

theorem evalPs_nil {E E' : Env} : EvalPs O P E [] E' [] := fun qa _ n vs h => by
  rw [eval_list_with] at h; cases h
  exact hT.step fun _ _ => by simp only [Oracle.rhsWith]

theorem evalPs_cons {E E' : Env} {e : Expr} {es : List Expr} {x : Id} {T : Ty} {ps : List Param}
    (h : EvalTyIn O P E e E' T)
    (hs : ∀ v, HasTy O P E' v T → EvalPs O P E es (env_bind E' x v) ps) :
    EvalPs O P E (e :: es) E' (.Param x T :: ps) := fun qa hqa n vs he => by
  obtain ⟨v, ws, rfl, h1, h2⟩ := eval_list_cons he
  have h1 := h qa hqa n v h1
  have h2 := hs v h1 qa hqa n ws h2
  exact hT.step fun qa hq => by
    simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, Bool.and_self]

/-! ## Refinements, tuples and their parts -/

/-- A value has a refinement of a type if it has the type and the predicate holds of it. -/
theorem typed_refine {E : Env} {v : Value} {x : Id} {T : Ty} {p : Expr} (h : HasTy O P E v T)
    (hp : O.DetC QEquiv.SQ (.holds P (env_bind E x v) p) true) :
    HasTy O P E v (.RefinementType x T p) :=
  hT.step fun qa hq => by simp only [Oracle.rhsWith, hq.2 _ _ h, hq.2 _ _ hp, Bool.and_self]

/-- The predicate of a refinement is what a verification condition says of the values of a term. -/
theorem evalTy_refine {E E' : Env} {e : Expr} {x : Id} {T : Ty} {p : Expr}
    (h : EvalTyIn O P E e E' T)
    (hp : ∀ qa, O.ConsistentC qa → ∀ n v, eval_with O qa P true n E e = .Ok v → HasTy O P E' v T →
      O.holds P (env_bind E' x v) p = true) :
    EvalTyIn O P E e E' (.RefinementType x T p) :=
  h.sub fun qa hqa n v he hv => typed_refine hT hv
    (hT.true_detC _ (by simp [Question.IsExt]) (hp qa hqa n v he hv))

/-- What the definition of a typing says holds with any answers that agree with determination, and
determines the typings of the parts. -/
theorem typed_part {q r : Question} (h : O.DetC QEquiv.SQ q true)
    (hk : ∀ qa, O.rhsWith qa q = true → qa r = true) : O.DetC QEquiv.SQ r true :=
  hT.flip h hT.consistentC fun qa' _ _ hr => hk qa' hr

/-- A value of a refinement is one of the type that it refines. -/
theorem typed_unrefine {E : Env} {v : Value} {x : Id} {T : Ty} {p : Expr}
    (h : HasTy O P E v (.RefinementType x T p)) :
    HasTy O P E v T ∧ O.DetC QEquiv.SQ (.holds P (env_bind E x v) p) true := by
  constructor <;> refine typed_part hT h fun qa hr => ?_ <;>
    · simp only [Oracle.rhsWith, Bool.and_eq_true] at hr
      first | exact hr.1 | exact hr.2

theorem evalTy_unrefine {E E' : Env} {e : Expr} {x : Id} {T : Ty} {p : Expr}
    (h : EvalTyIn O P E e E' (.RefinementType x T p)) : EvalTyIn O P E e E' T :=
  h.sub fun _ _ _ _ _ hv => (typed_unrefine hT hv).1

theorem evalTy_tuple {E E' : Env} {es : List Expr} {Ts : List Ty} (h : EvalTys O P E es E' Ts) :
    EvalTyIn O P E (.Tuple es) E' (.TupleType Ts) := fun qa hqa n v he => by
  rw [eval_with] at he
  split at he
  · rename_i vs hvs
    cases he
    have h1 := h qa hqa n vs hvs
    exact hT.step fun qa hq => by simp only [Oracle.rhsWith, hq.2 _ _ h1]
  all_goals cases he

/-- The components of a tuple have their types. -/
theorem typed_nth {E : Env} : ∀ {vs : List Value} {Ts : List Ty} {i : Int} {v : Value} {T : Ty},
    O.DetC QEquiv.SQ (.have_types P E vs Ts) true → nth vs i = .Ok v → 1 ≤ i →
    Ts[(i - 1).toNat]? = some T → HasTy O P E v T
  | [], _, _, _, _, _, h, _, _ => by simp [nth] at h
  | v :: vs, [], _, _, _, _, _, _, h => by simp at h
  | v :: vs, U :: Ts, i, w, T, h, hv, hi, hU => by
    have h1 : HasTy O P E v U := typed_part hT h fun qa hr => by
      simp only [Oracle.rhsWith, Bool.and_eq_true] at hr; exact hr.1
    have h2 : O.DetC QEquiv.SQ (.have_types P E vs Ts) true := typed_part hT h fun qa hr => by
      simp only [Oracle.rhsWith, Bool.and_eq_true] at hr; exact hr.2
    rw [nth] at hv
    split at hv
    · next hi => subst hi; cases hv; simp at hU; subst hU; exact h1
    · next h3 =>
      refine typed_nth h2 hv (by omega) ?_
      have : (i - 1).toNat = (i - 1 - 1).toNat + 1 := by omega
      rwa [this, List.getElem?_cons_succ] at hU

theorem evalTy_tupleSelect {E E' : Env} {e : Expr} {Ts : List Ty} {i : Int} {T : Ty}
    (h : EvalTyIn O P E e E' (.TupleType Ts)) (hi : 1 ≤ i) (hU : Ts[(i - 1).toNat]? = some T) :
    EvalTyIn O P E (.TupleSelect e i) E' T := fun qa hqa n v he => by
  rw [eval_with] at he
  split at he
  · rename_i t ht
    split at he
    · exact typed_nth hT (typed_part hT (h qa hqa n _ ht) fun qa hr => by
        simp only [Oracle.rhsWith] at hr; exact hr) he hi hU
    · cases he
  all_goals cases he

/-! ## Applications and calls -/

/-- The result of a function value of a type, with any answers that agree with determination, is of
the type of its results, at arguments that aren't determined not to be of the types of the
parameters. -/
theorem typed_app {E : Env} {f r : Value} {As : List Ty} {U : Ty} {vs : List Value}
    (h : HasTy O P E f (.FunctionType As U)) {qa : Question → Bool} (hqa : O.ConsistentC qa) {n : Int}
    (hr : apply_with O qa P true n f vs = .Ok r)
    (hvs : openAns O (.have_types P E vs As) = true) : HasTy O P E r U := by
  have h1 : O.DetC QEquiv.SQ (.function_has_type P E f As U) true := typed_part hT h fun qa hr => by
    cases f <;> simp only [Oracle.rhsWith, Bool.and_eq_true, Bool.false_eq_true] at hr
    exact hr.1.2
  exact hT.true_detC _ (by simp [Question.IsExt]) (fn_result hT hqa (hT.detC _ _ h1) hr hvs)

/-- `typed_app` for a dependent function type. -/
theorem typed_app_pi {E : Env} {f r : Value} {ps : List Param} {U : Ty} {vs : List Value}
    {bs : List Binding} (h : HasTy O P E f (.PiType ps U)) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) {n : Int} (hb : bind_all (param_ids ps) vs = .Ok bs)
    (hr : apply_with O qa P true n f vs = .Ok r)
    (hvs : openAns O (.params_have_types P E vs ps) = true) :
    HasTy O P (.Env (env_types E) (append_env bs (env_vars E))) r U := by
  have h1 : O.DetC QEquiv.SQ (.pi_has_type P E f ps U) true := typed_part hT h fun qa hr => by
    cases f <;> simp only [Oracle.rhsWith, Bool.and_eq_true, Bool.false_eq_true] at hr
    exact hr.1.2
  exact hT.true_detC _ (by simp [Question.IsExt]) (pi_result hT hqa (hT.detC _ _ h1) hb hr hvs)

/-- As many arguments as parameters are typed, so that they bind the parameters. -/
theorem bind_of_params {E : Env} : ∀ {ps : List Param} {vs : List Value},
    O.DetC QEquiv.SQ (.params_have_types P E vs ps) true →
      ∃ bs, bind_all (param_ids ps) vs = .Ok bs := by
  intro ps
  induction ps generalizing E with
  | nil =>
    intro vs h
    cases vs with
    | nil => exact ⟨[], by simp [param_ids, bind_all]⟩
    | cons => have := h.rhs hT.consistentC; simp [Oracle.rhsWith] at this
  | cons p ps ih =>
    intro vs h
    obtain ⟨x, T⟩ := p
    cases vs with
    | nil => have := h.rhs hT.consistentC; simp [Oracle.rhsWith] at this
    | cons v vs =>
      obtain ⟨bs, hb⟩ := ih (E := env_bind E x v) (vs := vs) (typed_part hT h fun qa hr => by
        simp only [Oracle.rhsWith, Bool.and_eq_true] at hr; exact hr.2)
      exact ⟨.Binding x v :: bs, by simp [param_ids, bind_all, hb]⟩

omit hT in
theorem eval_app_parts {qa : Question → Bool} {n : Int} {E : Env} {f : Expr} {es : List Expr}
    {r : Value} (h : eval_with O qa P true n E (.Application f es) = .Ok r) :
    ∃ g vs, eval_with O qa P true n E f = .Ok g ∧ eval_list_with O qa P true n E es = .Ok vs ∧
      apply_with O qa P true n g vs = .Ok r := by
  rw [eval_with] at h
  split at h
  · rename_i g hg
    split at h
    · rename_i vs hvs; exact ⟨g, vs, hg, hvs, h⟩
    all_goals cases h
  all_goals cases h

/-- The application of a term of a function type to terms of the types of its parameters is of the
type of its result. -/
theorem evalTy_app {E E' : Env} {f : Expr} {es : List Expr} {As : List Ty} {U : Ty}
    (hf : EvalTyIn O P E f E' (.FunctionType As U)) (he : EvalTys O P E es E' As) :
    EvalTyIn O P E (.Application f es) E' U := fun qa hqa n r h => by
  obtain ⟨g, vs, hg, hvs, h⟩ := eval_app_parts h
  exact typed_app hT (hf qa hqa n g hg) hqa h
    (openAns_of hT.consistentC (hT.detC _ _ (he qa hqa n vs hvs)))

/-- `evalTy_app` for a dependent function type, whose result is typed where the parameters are bound
to the arguments (`hU`: in a type `T` of the environment of the application, the terms of the
arguments stand for the parameters). -/
theorem evalTy_app_pi {E E' : Env} {f : Expr} {es : List Expr} {ps : List Param} {U T : Ty}
    (hf : EvalTyIn O P E f E' (.PiType ps U)) (he : EvalPs O P E es E' ps)
    (hU : ∀ qa, O.ConsistentC qa → ∀ n vs bs, eval_list_with O qa P true n E es = .Ok vs →
      bind_all (param_ids ps) vs = .Ok bs → ∀ r,
        HasTy O P (.Env (env_types E') (append_env bs (env_vars E'))) r U → HasTy O P E' r T) :
    EvalTyIn O P E (.Application f es) E' T := fun qa hqa n r h => by
  obtain ⟨g, vs, hg, hvs, h⟩ := eval_app_parts h
  have hp := he qa hqa n vs hvs
  obtain ⟨bs, hb⟩ := bind_of_params hT hp
  exact hU qa hqa n vs bs hvs hb r (typed_app_pi hT (hf qa hqa n g hg) hqa hb h
    (openAns_of hT.consistentC (hT.detC _ _ hp)))

/-- The results of the function `f` at the arguments `vs`, whatever the answers that evaluation reads,
have the type `T` in `E'`. -/
def CallTy (O : Oracle) (P : Program) (f : Id) (tps : List Ty) (tenv : List TypeBinding)
    (vs : List Value) (E' : Env) (T : Ty) : Prop :=
  ∀ qa, O.ConsistentC qa → ∀ n r, call_with O qa P true n f tps tenv vs = .Ok r → HasTy O P E' r T

/-- The contract of a function gives the type of its results, refinements included, in the
environment with the arguments: its body is a function value of the type of the parameters and the
result (`InputRead.ContractsHold`), and the arguments are of the types of the parameters. -/
theorem callTy_of_contract {f c : Id} {tparams : List Id} {ps : List Param} {Ts : List Ty} {T U : Ty}
    {body : Expr} {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {bs : List Binding}
    (hf : lookup_fun (pFs P) f = .Ok (.FunDef c tparams (param_ids ps) Ts T body))
    (hc : HasTy O P (.Env (bind_types tparams tps tenv) [])
      (.ClosureV ps body (.Env (bind_types tparams tps tenv) [])) (.PiType ps U))
    (hb : bind_all (param_ids ps) vs = .Ok bs)
    (hvs : openAns O (.params_have_types P (.Env (bind_types tparams tps tenv) []) vs ps) = true) :
    CallTy O P f tps tenv vs (.Env (bind_types tparams tps tenv) bs) U := fun qa hqa n r h => by
  have h1 : apply_with O qa P true n
      (.ClosureV ps body (.Env (bind_types tparams tps tenv) [])) vs = .Ok r := by
    rw [apply_with]
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    simp only [call_with, show lookup_fun fs f = _ from hf] at h
    simpa only [hb, append_env_nil] using h
  have := typed_app_pi hT hc hqa hb h1 hvs
  simpa only [env_types, env_vars, append_env_nil] using this

omit hT in
/-- A call is of the type of the results of the function at the values of the arguments. -/
theorem evalTy_call {E E' : Env} {f : Id} {tps : List Ty} {es : List Expr} {T : Ty}
    (h : ∀ qa, O.ConsistentC qa → ∀ n vs, eval_list_with O qa P true n E es = .Ok vs →
      CallTy O P f tps (env_types E) vs E' T) :
    EvalTyIn O P E (.FunctionInvocation f tps es) E' T := fun qa hqa n r he => by
  rw [eval_with] at he
  split at he
  · rename_i vs hvs; exact h qa hqa n vs hvs qa hqa n r he
  all_goals cases he

/-! ## Data -/

/-- The invariants of the program give Booleans, none a proposition. -/
def AllInvsBool (O : Oracle) (P : Program) : Prop :=
  ∀ s s0 tps f eq, lookup_sort (pSs P) s = .Ok (.Sort s0 tps (some f) eq) → BoolFn O P f

/-- `AllInvsBool`, as a check: all sorts of `ss` keep their invariants in `boolSorts`. -/
def allInvsBool (fs : List FunDef) (ss : List ADTSort) : Bool := (invNames ss).all (boolInv fs)

omit hT in
theorem allInvsBool_sound (hO : O.Sound) {fs : List FunDef} {cs ss is eqs ft}
    (h : allInvsBool fs ss = true) : AllInvsBool O (.Program fs cs ss is eqs ft) := by
  intro s s0 tps f eq hs fuel tps' tenv vs r hc
  have h := List.all_eq_true.1 h f (lookup_sort_inv hs)
  simp only [boolInv, boolExpr, boolRes, Bool.and_eq_true] at h
  exact call_boolRes hO h.2 fuel.toNat fuel (Nat.le_refl _) f h.1 _ _ _ _ hc

/-- Data that evaluation constructs satisfies the invariant of its sort, whatever the answers that
evaluation reads. -/
def InvChecked (O : Oracle) (P : Program) (E : Env) (c : Id) (tps : List Ty) (vs : List Value) : Prop :=
  ∀ c' s fs k tparams f eqf, lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs) →
    lookup_sort (pSs P) s = .Ok (.Sort k tparams (some f) eqf) →
      O.DetC QEquiv.SQ (.invariant_holds P f tps (env_types E)
        (.ADTV c (erase_all (O.resolve_all (env_types E) tps)) vs)) true

omit hT in
/-- The calls of the invariants of a program that read no answers give Booleans with any answers, if
they do with those of the oracle. -/
theorem inv_bool (hO : O.Sound) {F : Id → Bool} (hF : QaProg F P) (hB : AllInvsBool O P) {s k f : Id}
    {tparams : List Id} {eqf : Option Id}
    (hs : lookup_sort (pSs P) s = .Ok (.Sort k tparams (some f) eqf)) {qa : Question → Bool} {n : Int}
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {r : Value}
    (h : call_with O qa P true n f tps tenv vs = .Ok r) : ∃ b, r = .BoolV b := by
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  have h1 : call_with O O.answer _ true n f tps tenv vs = .Ok r :=
    (le_call_qf hF (Int.le_refl n) (fun _ e env he => eval_qaFree hO hF (Int.le_refl _) env he) f
      (hF.2 _ _ _ _ _ hs) tps tenv vs).ok h
  rw [call_with_answer_eq] at h1
  exact hB _ _ _ _ _ hs n tps tenv vs r h1

/-- The construction of data checks its invariant, where the invariants of the program read no
answers and give Booleans. -/
theorem invChecked_of_construct (hO : O.Sound) {F : Id → Bool} (hP : QaProg F P) (hB : AllInvsBool O P)
    {qa : Question → Bool} {n : Int} {E : Env} {c : Id} {tps : List Ty} {vs : List Value} {w : Value}
    (h : construct_with O qa P true n E c tps vs = .Ok w) : InvChecked O P E c tps vs := by
  intro c' s fs k tparams f eqf hc hs
  have hm := invOk_of_construct hc (fun _ _ _ _ hs r hr e E' he => by
    obtain ⟨b, hb⟩ := inv_bool hO hP hB hs hr
    cases hb.symm.trans he) h _ _ _ _ hs
  have hf : F f = true := by
    cases P with | Program => exact hP.2 _ _ _ _ _ hs
  refine hT.step fun qa _ => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  exact ⟨n, .BoolV true, by simp [call_with_of_false hO hP hf hm, value_holds_with]⟩

/-- Data has its type if its fields have theirs and it satisfies the invariant of its sort. -/
theorem typed_adt {E : Env} {c c' s k : Id} {fs : List Param} {tparams : List Id}
    {inv eqf : Option Id} {tps : List Ty} {vs : List Value}
    (hc : lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs))
    (hs : lookup_sort (pSs P) s = .Ok (.Sort k tparams inv eqf))
    (hvs : O.DetC QEquiv.SQ
      (.params_have_types P (.Env (bind_types tparams tps (env_types E)) []) vs fs) true)
    (hi : InvChecked O P E c tps vs) :
    HasTy O P E (.ADTV c (erase_all (O.resolve_all (env_types E) tps)) vs) (.ADTType s tps) := by
  have hi := hi c' s fs k tparams
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  have hc' : lookup_ctor cs c = _ := hc
  have hs' : lookup_sort ss s = _ := hs
  refine hT.step fun qa hq => ?_
  simp only [Oracle.rhsWith, hc', hs', hq.2 _ _ hvs, decide_true, Bool.true_and]
  cases inv with
  | none => rfl
  | some f => exact hq.2 _ _ (hi f eqf hc hs)

omit hT in
theorem construct_value {qa : Question → Bool} {n : Int} {E : Env} {c : Id} {tps : List Ty}
    {vs : List Value} {w : Value} (h : construct_with O qa P true n E c tps vs = .Ok w) :
    w = .ADTV c (erase_all (O.resolve_all (env_types E) tps)) vs := by
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  simp only [construct_with] at h
  repeat' split at h
  all_goals first | (injection h with h; exact h.symm) | cases h

/-- The data that a term constructs has its type if the fields have theirs, refinements included. -/
theorem evalTy_adt {E : Env} {c c' s k : Id} {fs : List Param} {tparams : List Id}
    {inv eqf : Option Id} {tps : List Ty} {es : List Expr}
    (hc : lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs))
    (hs : lookup_sort (pSs P) s = .Ok (.Sort k tparams inv eqf))
    (he : EvalPs O P E es (.Env (bind_types tparams tps (env_types E)) []) fs)
    (hi : ∀ qa, O.ConsistentC qa → ∀ n vs w, eval_list_with O qa P true n E es = .Ok vs →
      construct_with O qa P true n E c tps vs = .Ok w → InvChecked O P E c tps vs) :
    EvalTy O P E (.ADT c tps es) (.ADTType s tps) := fun qa hqa n v h => by
  rw [eval_with] at h
  split at h
  · rename_i vs hvs
    have h1 := hi qa hqa n vs v hvs h
    have h2 := typed_adt hT hc hs (he qa hqa n vs hvs) h1
    rwa [construct_value h]
  all_goals cases h

/-- The fields of data have their types, where the fields before them are bound. -/
def fieldAt : Env → List Param → List Value → Id → Option (Env × Ty)
  | E, .Param x T :: fs, v :: vs, sel => if x = sel then some (E, T) else fieldAt (env_bind E x v) fs vs sel
  | _, _, _, _ => none

theorem typed_field {sel : Id} : ∀ {fs : List Param} {vs : List Value} {E : Env} {v : Value},
    O.DetC QEquiv.SQ (.params_have_types P E vs fs) true → select_field fs vs sel = .Ok v →
      ∃ E' T, fieldAt E fs vs sel = some (E', T) ∧ HasTy O P E' v T
  | [], _, _, _, _, h => by simp [select_field] at h
  | .Param x T :: fs, [], _, _, _, h => by simp [select_field] at h
  | .Param x T :: fs, w :: vs, E, v, ht, h => by
    rw [select_field] at h
    split at h
    · next hx =>
      cases h
      exact ⟨E, T, by simp [fieldAt, hx], typed_part hT ht fun qa hr => by
        simp only [Oracle.rhsWith, Bool.and_eq_true] at hr; exact hr.1⟩
    · next hx =>
      obtain ⟨E', U, h1, h2⟩ := typed_field (E := env_bind E x w) (typed_part hT ht fun qa hr => by
        simp only [Oracle.rhsWith, Bool.and_eq_true] at hr; exact hr.2) h
      exact ⟨E', U, by simp [fieldAt, hx, h1], h2⟩

/-- Data of a type has fields of their types, refinements included, and satisfies its invariant. -/
theorem typed_adt_parts {E : Env} {s : Id} {tps : List Ty} {v : Value}
    (h : HasTy O P E v (.ADTType s tps)) :
    ∃ c c' k fs tparams inv eqf vs,
      v = .ADTV c (erase_all (O.resolve_all (env_types E) tps)) vs ∧
      lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs) ∧
      lookup_sort (pSs P) s = .Ok (.Sort k tparams inv eqf) ∧
      O.DetC QEquiv.SQ
        (.params_have_types P (.Env (bind_types tparams tps (env_types E)) []) vs fs) true ∧
      InvChecked O P E c tps vs := by
  have h0 := h.rhs hT.consistentC
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h0
  rename_i c us vs
  split at h0
  · rename_i c' s2 fs hc
    split at h0
    · rename_i k tparams inv eqf hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h0
      refine ⟨c, c', k, fs, tparams, inv, eqf, vs, rfl, hc, hs, typed_part hT h fun qa hr => ?_, ?_⟩
      · simp only [Oracle.rhsWith, hc, hs, Bool.and_eq_true] at hr; exact hr.2.1
      · intro c1 s1 fs1 k1 tp1 f1 eq1 hc1 hs1
        have := hc.symm.trans hc1; cases this
        have := hs.symm.trans hs1; cases this
        refine typed_part hT h fun qa hr => ?_
        simp only [Oracle.rhsWith, hc, hs, Bool.and_eq_true] at hr; exact hr.2.2
    · cases h0
  · cases h0

/-- A field that a term selects is of its type, refinements included, where the fields before it are
bound. -/
theorem evalTy_select {E E' E'' : Env} {e : Expr} {s sel : Id} {tps : List Ty} {T : Ty}
    (h : EvalTyIn O P E e E' (.ADTType s tps))
    (hs : ∀ c c' k fs tparams inv eqf vs, lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs) →
      lookup_sort (pSs P) s = .Ok (.Sort k tparams inv eqf) → ∀ E1 U,
      fieldAt (.Env (bind_types tparams tps (env_types E')) []) fs vs sel = some (E1, U) →
        ∀ v, HasTy O P E1 v U → HasTy O P E'' v T) :
    EvalTyIn O P E (.ADTSelector e sel) E'' T := fun qa hqa n v he => by
  rw [eval_with] at he
  split at he
  · rename_i w hw
    obtain ⟨c, c', k, fs, tparams, inv, eqf, vs, rfl, hc, hk, hp, -⟩ :=
      typed_adt_parts hT (h qa hqa n w hw)
    obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
    simp only [show lookup_ctor cs c = _ from hc] at he
    obtain ⟨E1, U, h1, h2⟩ := typed_field hT hp he
    exact hs _ _ _ _ _ _ _ _ hc hk _ _ h1 _ h2
  all_goals cases he

/-! ## Function values -/

/-- A closure of the type of functions from `As` to `U` in `E`: at arguments that aren't determined
not to be of `As` its results are of `U`, refinements included, and so for the types without
refinements; Inox admits it, it is congruent, and it terminates where functions are total. -/
theorem typed_closure {E : Env} {ps : List Param} {b : Expr} {e : Env} {As : List Ty} {U : Ty}
    (hps : erase_all (O.resolve_all (env_types e) (param_types ps)) =
      erase_all (O.resolve_all (env_types E) As))
    (hr : ∀ qa, O.ConsistentC qa → ∀ n vs r, apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r →
      openAns O (.have_types P E vs As) = true → HasTy O P E r U)
    (h0 : ∀ qa, O.ConsistentC qa → ∀ n vs r, apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r →
      openAns O (.have_types P (.Env [] (env_vars E)) vs (erase_all (O.resolve_all (env_types E) As))) = true →
        HasTy O P (.Env [] (env_vars E)) r (erase (O.resolve (env_types E) U)))
    (hterm : O.DetC QEquiv.SQ (.function_terminates P E (.ClosureV ps b e) As) true)
    (hcg : O.DetC QEquiv.SQ (.congruent P (.ClosureV ps b e)) true)
    (hadm : admitted O P (O.resolve (env_types E) (.FunctionType As U)) (.ClosureV ps b e) = true) :
    HasTy O P E (.ClosureV ps b e) (.FunctionType As U) := by
  have htd : O.DetC QEquiv.SQ (.function_has_type P E (.ClosureV ps b e) As U) true :=
    hT.step fun qa hqa => by
      simp only [Oracle.rhsWith, decide_eq_true_eq]
      intro vs n r
      by_cases ha : apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r
      · have h1 : (!qa (.have_types P E vs As) || qa (.has_type P E r U)) = true := by
          cases hv : qa (.have_types P E vs As)
          · rfl
          · simp [hqa.2 _ _ (hr qa hqa n vs r ha (openAns_of hqa hv))]
        have h2 : (!qa (.have_types P (.Env [] (env_vars E)) vs
            (erase_all (O.resolve_all (env_types E) As))) ||
            qa (.has_type P (.Env [] (env_vars E)) r (erase (O.resolve (env_types E) U)))) = true := by
          cases hv : qa (.have_types P (.Env [] (env_vars E)) vs
              (erase_all (O.resolve_all (env_types E) As)))
          · rfl
          · simp [hqa.2 _ _ (h0 qa hqa n vs r ha (openAns_of hqa hv))]
        simp only [h1, h2, Bool.and_self, Bool.or_true]
      · simp [ha]
  exact hT.step fun qa hqa => by
    simp only [Oracle.rhsWith, hadm, hps, hqa.2 _ _ htd, hqa.2 _ _ hterm, hqa.2 _ _ hcg,
      decide_true, Bool.and_self]

/-- `typed_closure` for a dependent function type, whose result is typed where the parameters are
bound to the arguments. -/
theorem typed_closure_pi {E : Env} {ps qs : List Param} {b : Expr} {e : Env} {U : Ty}
    (hps : erase_all (O.resolve_all (env_types e) (param_types ps)) =
      erase_params (O.resolve_params (env_types E) qs))
    (hr : ∀ qa, O.ConsistentC qa → ∀ n vs r bs, bind_all (param_ids qs) vs = .Ok bs →
      apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r →
      openAns O (.params_have_types P E vs qs) = true →
        HasTy O P (.Env (env_types E) (append_env bs (env_vars E))) r U)
    (h0 : ∀ qa, O.ConsistentC qa → ∀ n vs r, apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r →
      openAns O (.have_types P (.Env [] (env_vars E)) vs
          (erase_params (O.resolve_params (env_types E) qs))) = true →
        HasTy O P (.Env [] (env_vars E)) r (erase (O.resolve (env_types E) U)))
    (hterm : O.DetC QEquiv.SQ (.pi_terminates P E (.ClosureV ps b e) qs) true)
    (hcg : O.DetC QEquiv.SQ (.congruent P (.ClosureV ps b e)) true)
    (hadm : admitted O P (O.resolve (env_types E) (.PiType qs U)) (.ClosureV ps b e) = true) :
    HasTy O P E (.ClosureV ps b e) (.PiType qs U) := by
  have htd : O.DetC QEquiv.SQ (.pi_has_type P E (.ClosureV ps b e) qs U) true :=
    hT.step fun qa hqa => by
      simp only [Oracle.rhsWith, decide_eq_true_eq]
      intro vs n r bs
      by_cases ha : bind_all (param_ids qs) vs = .Ok bs ∧
          apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r
      · obtain ⟨hb, ha⟩ := ha
        have h1 : (!qa (.params_have_types P E vs qs) ||
            qa (.has_type P (.Env (env_types E) (append_env bs (env_vars E))) r U)) = true := by
          cases hv : qa (.params_have_types P E vs qs)
          · rfl
          · simp [hqa.2 _ _ (hr qa hqa n vs r bs hb ha (openAns_of hqa hv))]
        have h2 : (!qa (.have_types P (.Env [] (env_vars E)) vs
            (erase_params (O.resolve_params (env_types E) qs))) ||
            qa (.has_type P (.Env [] (env_vars E)) r (erase (O.resolve (env_types E) U)))) = true := by
          cases hv : qa (.have_types P (.Env [] (env_vars E)) vs
              (erase_params (O.resolve_params (env_types E) qs)))
          · rfl
          · simp [hqa.2 _ _ (h0 qa hqa n vs r ha (openAns_of hqa hv))]
        simp only [h1, h2, Bool.and_self, Bool.or_true]
      · by_cases h1 : bind_all (param_ids qs) vs = .Ok bs
        · have h2 : ¬_ := fun h2 => ha ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
  exact hT.step fun qa hqa => by
    simp only [Oracle.rhsWith, hadm, hps, hqa.2 _ _ htd, hqa.2 _ _ hterm, hqa.2 _ _ hcg,
      decide_true, Bool.and_self]

/-- Where functions are partial, all function values terminate as their types ask. -/
theorem terminates_partial (hP : totalFns P = false) (E : Env) (f : Value) (As : List Ty)
    (ps : List Param) : O.DetC QEquiv.SQ (.function_terminates P E f As) true ∧
      O.DetC QEquiv.SQ (.pi_terminates P E f ps) true := by
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  cases ft with
  | TotalFunctions => cases hP
  | PartialFunctions =>
    exact ⟨hT.step fun _ _ => by simp only [Oracle.rhsWith],
      hT.step fun _ _ => by simp only [Oracle.rhsWith]⟩

omit hT in
/-- The results of a closure are the values of its body, where the parameters are bound. -/
theorem apply_closure {qa : Question → Bool} {n : Int} {ps : List Param} {b : Expr} {e : Env}
    {vs : List Value} {r : Value} (h : apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r) :
    ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧ eval_with O qa P true (n - 1)
      (.Env (env_types e) (append_env bs (env_vars e))) b = .Ok r := by
  obtain ⟨tys, vars⟩ := e
  rw [apply_with] at h
  split at h
  · cases h
  · split at h
    · rename_i bs hb; exact ⟨bs, hb, h⟩
    all_goals cases h

end
end Inox.Joined
