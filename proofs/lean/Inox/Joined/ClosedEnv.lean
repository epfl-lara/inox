/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Founded

/-!
# Typing at closed types, in environments of variables that they don't mention

A type whose refinements are pure predicates of their own variables and of the parameters of the
dependent types of function values that they are in (`closedIn`) types the same values whatever
the other variables of the environment are. As answers, this is a question of the oracle in an
environment `pre ++ E` that is determined where the same question in `pre` is
(`det_closed_drop`), which `Oracle.Det.map` gives from the definitions of the questions, as the
definition of the one in `pre` is that of the one in `pre ++ E` with the questions it consults
moved to `pre` too.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The predicate mentions no variable other than those of `xs`. -/
def pureIn (xs : List Id) : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | .Variable z => xs.contains z
  | .Not a => pureIn xs a
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .Equals a b | .Implies a b | .Assume a b => pureIn xs a && pureIn xs b
  | .IfExpr a b c => pureIn xs a && pureIn xs b && pureIn xs c
  | .And es | .Or es => pureIns xs es
  | .TupleSelect a _ | .ADTSelector a _ | .IsConstructor a _ => pureIn xs a
  -- a call evaluates by its arguments and the types of the environment
  | .FunctionInvocation _ _ args => pureIns xs args
  | _ => false
where
  /-- `pureIn` of each expression. -/
  pureIns (xs : List Id) : List Expr → Bool
  | [] => true
  | e :: es => pureIn xs e && pureIns xs es

theorem pureIns_mem {xs : List Id} : ∀ {es : List Expr} {a : Expr}, pureIn.pureIns xs es = true →
    a ∈ es → pureIn xs a = true
  | e :: es, a, h, ha => by
    simp only [pureIn.pureIns, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact pureIns_mem h.2 ha

theorem pureIns_of {xs : List Id} : ∀ {es : List Expr}, (∀ a ∈ es, pureIn xs a = true) →
    pureIn.pureIns xs es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [pureIn.pureIns, Bool.and_eq_true]
    exact ⟨h e (by simp), pureIns_of fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

mutual
/-- The type has no refinements, nor dependent types, so it mentions no variable. -/
def tyNoRef : Ty → Bool
  | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => false
  | .TupleType ts | .ADTType _ ts => tyNoRefs ts
  | .FunctionType ts u => tyNoRefs ts && tyNoRef u
  | .SetType a | .BagType a => tyNoRef a
  | .MapType a b => tyNoRef a && tyNoRef b
  | _ => true

/-- `tyNoRef` of each type. -/
def tyNoRefs : List Ty → Bool
  | [] => true
  | t :: ts => tyNoRef t && tyNoRefs ts
end

/-- The type arguments of the calls of a predicate of `pureIn` mention no variable. -/
def argsNoRef : Expr → Bool
  | .Not a => argsNoRef a
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .Equals a b | .Implies a b | .Assume a b => argsNoRef a && argsNoRef b
  | .IfExpr a b c => argsNoRef a && argsNoRef b && argsNoRef c
  | .And es | .Or es => argsNoRefs es
  | .TupleSelect a _ | .ADTSelector a _ | .IsConstructor a _ => argsNoRef a
  | .FunctionInvocation _ tps args => tyNoRefs tps && argsNoRefs args
  | _ => true
where
  /-- `argsNoRef` of each expression. -/
  argsNoRefs : List Expr → Bool
  | [] => true
  | e :: es => argsNoRef e && argsNoRefs es

theorem argsNoRefs_mem : ∀ {es : List Expr} {a : Expr}, argsNoRef.argsNoRefs es = true →
    a ∈ es → argsNoRef a = true
  | e :: es, a, h, ha => by
    simp only [argsNoRef.argsNoRefs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact argsNoRefs_mem h.2 ha

section Congr
variable {O : Oracle} {P : Program} {fuel : Int} {env1 env2 : Env}

theorem eval_list_congr : ∀ {es : List Expr},
    (∀ a ∈ es, eval O P true fuel env1 a = eval O P true fuel env2 a) →
    eval_list O P true fuel env1 es = eval_list O P true fuel env2 es
  | [], _ => by simp only [eval_list]
  | e :: es, h => by
    rw [eval_list, eval_list, h e (by simp), eval_list_congr fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem eval_and_congr : ∀ {es : List Expr},
    (∀ a ∈ es, eval O P true fuel env1 a = eval O P true fuel env2 a) →
    eval_and O P true fuel env1 es = eval_and O P true fuel env2 es
  | [], _ => by simp only [eval_and]
  | e :: es, h => by
    rw [eval_and, eval_and, eval_bool, eval_bool, h e (by simp),
      eval_and_congr fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem eval_or_congr : ∀ {es : List Expr},
    (∀ a ∈ es, eval O P true fuel env1 a = eval O P true fuel env2 a) →
    eval_or O P true fuel env1 es = eval_or O P true fuel env2 es
  | [], _ => by simp only [eval_or]
  | e :: es, h => by
    rw [eval_or, eval_or, eval_bool, eval_bool, h e (by simp),
      eval_or_congr fun a ha => h a (List.mem_cons_of_mem _ ha)]

variable {qa : Question → Bool}

theorem eval_list_with_congr : ∀ {es : List Expr},
    (∀ a ∈ es, eval_with O qa P true fuel env1 a = eval_with O qa P true fuel env2 a) →
    eval_list_with O qa P true fuel env1 es = eval_list_with O qa P true fuel env2 es
  | [], _ => by simp only [eval_list_with]
  | e :: es, h => by
    rw [eval_list_with, eval_list_with, h e (by simp),
      eval_list_with_congr fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem eval_and_with_congr : ∀ {es : List Expr},
    (∀ a ∈ es, eval_with O qa P true fuel env1 a = eval_with O qa P true fuel env2 a) →
    eval_and_with O qa P true fuel env1 es = eval_and_with O qa P true fuel env2 es
  | [], _ => by simp only [eval_and_with]
  | e :: es, h => by
    rw [eval_and_with, eval_and_with, eval_bool_with, eval_bool_with, h e (by simp),
      eval_and_with_congr fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem eval_or_with_congr : ∀ {es : List Expr},
    (∀ a ∈ es, eval_with O qa P true fuel env1 a = eval_with O qa P true fuel env2 a) →
    eval_or_with O qa P true fuel env1 es = eval_or_with O qa P true fuel env2 es
  | [], _ => by simp only [eval_or_with]
  | e :: es, h => by
    rw [eval_or_with, eval_or_with, eval_bool_with, eval_bool_with, h e (by simp),
      eval_or_with_congr fun a ha => h a (List.mem_cons_of_mem _ ha)]

end Congr

/-- The refinements of the type mention their own variables, those of the parameters of the
dependent types of function values they are in, and `xs` only, also through the type arguments
of their calls. -/
def closedIn : Nat → List Id → Ty → Bool
  | 0, _, _ => false
  | n + 1, xs, T => match T with
    | .RefinementType y B p => pureIn (y :: xs) p && argsNoRef p && closedIn n xs B
    | .FunctionType Ts U => Ts.all (closedIn n xs) && closedIn n xs U
    | .PiType [] U => closedIn n xs U
    | .PiType (.Param x T :: ps) U => closedIn n xs T && closedIn n (x :: xs) (.PiType ps U)
    | .TupleType Ts => Ts.all (closedIn n xs)
    | .SetType A | .BagType A => closedIn n xs A
    | .MapType K V => closedIn n xs K && closedIn n xs V
    | .ADTType _ Ts => Ts.all (closedIn n xs)
    | .SigmaType _ _ => false
    | _ => true

/-- A predicate of `pureIn` has the same value in environments that have the same values of its
variables, and the same types. -/
theorem eval_agree {O : Oracle} {P : Program} {fuel : Int} {xs : List Id} {env1 env2 : Env}
    (h : ∀ x ∈ xs, lookup_var (env_vars env1) x = lookup_var (env_vars env2) x)
    (ht : env_types env1 = env_types env2) :
    ∀ e, pureIn xs e = true → eval O P true fuel env1 e = eval O P true fuel env2 e := by
  intro e
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | _ n ih =>
  cases e with
  | IntegerLiteral _ => intro _; simp only [eval]
  | BooleanLiteral _ => intro _; simp only [eval]
  | Variable z =>
    intro hp
    simp only [pureIn, List.contains_iff_mem] at hp
    simp only [eval, h z hp]
  | Not a =>
    intro hp
    simp only [pureIn] at hp
    simp only [eval, eval_bool, ih _ (by subst hn; simp) a rfl hp]
  | Plus a b | Minus a b | Times a b | LessThan a b | GreaterThan a b | LessEquals a b
  | GreaterEquals a b | Equals a b | Implies a b | Assume a b =>
    intro hp
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [eval, eval_bool, ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl hp.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl hp.2]
  | IfExpr a b c =>
    intro hp
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [eval, eval_bool, ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl hp.1.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl hp.1.2,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) c rfl hp.2]
  | FunctionInvocation f tps args =>
    intro hp
    simp only [pureIn] at hp
    have hall := fun a (ha : a ∈ args) => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl (pureIns_mem hp ha)
    simp only [eval, eval_list_congr hall, ht]
  | And es =>
    intro hp
    simp only [pureIn] at hp
    have hall := fun a (ha : a ∈ es) => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl (pureIns_mem hp ha)
    simp only [eval, eval_and_congr hall]
  | Or es =>
    intro hp
    simp only [pureIn] at hp
    have hall := fun a (ha : a ∈ es) => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl (pureIns_mem hp ha)
    simp only [eval, eval_or_congr hall]
  | TupleSelect a _ | ADTSelector a _ | IsConstructor a _ =>
    intro hp
    simp only [pureIn] at hp
    simp only [eval, ih _ (by subst hn; simp; omega) a rfl hp]
  | _ => intro hp; simp [pureIn] at hp


/-- `eval_agree`, with answers. -/
theorem eval_with_agree {O : Oracle} {qa : Question → Bool} {P : Program} {fuel : Int} {xs : List Id} {env1 env2 : Env}
    (h : ∀ x ∈ xs, lookup_var (env_vars env1) x = lookup_var (env_vars env2) x)
    (ht : env_types env1 = env_types env2) :
    ∀ e, pureIn xs e = true → eval_with O qa P true fuel env1 e = eval_with O qa P true fuel env2 e := by
  intro e
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | _ n ih =>
  cases e with
  | IntegerLiteral _ => intro _; simp only [eval_with]
  | BooleanLiteral _ => intro _; simp only [eval_with]
  | Variable z =>
    intro hp
    simp only [pureIn, List.contains_iff_mem] at hp
    simp only [eval_with, h z hp]
  | Not a =>
    intro hp
    simp only [pureIn] at hp
    simp only [eval_with, eval_bool_with, ih _ (by subst hn; simp) a rfl hp]
  | Plus a b | Minus a b | Times a b | LessThan a b | GreaterThan a b | LessEquals a b
  | GreaterEquals a b | Equals a b | Implies a b | Assume a b =>
    intro hp
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [eval_with, eval_bool_with, ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl hp.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl hp.2]
  | IfExpr a b c =>
    intro hp
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [eval_with, eval_bool_with, ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl hp.1.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl hp.1.2,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) c rfl hp.2]
  | FunctionInvocation f tps args =>
    intro hp
    simp only [pureIn] at hp
    have hall := fun a (ha : a ∈ args) => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl (pureIns_mem hp ha)
    simp only [eval_with, eval_list_with_congr hall, ht]
  | And es =>
    intro hp
    simp only [pureIn] at hp
    have hall := fun a (ha : a ∈ es) => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl (pureIns_mem hp ha)
    simp only [eval_with, eval_and_with_congr hall]
  | Or es =>
    intro hp
    simp only [pureIn] at hp
    have hall := fun a (ha : a ∈ es) => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl (pureIns_mem hp ha)
    simp only [eval_with, eval_or_with_congr hall]
  | TupleSelect a _ | ADTSelector a _ | IsConstructor a _ =>
    intro hp
    simp only [pureIn] at hp
    simp only [eval_with, ih _ (by subst hn; simp; omega) a rfl hp]
  | _ => intro hp; simp [pureIn] at hp


/-- The types of `closedIn`, without a bound on their depth. -/
inductive Cl : List Id → Ty → Prop where
  | ref {xs : List Id} {y : Id} {B : Ty} {p : Expr} (hp : pureIn (y :: xs) p = true) (hB : Cl xs B) :
      Cl xs (.RefinementType y B p)
  | fn {xs : List Id} {Ts : List Ty} {U : Ty} (hT : ∀ T ∈ Ts, Cl xs T) (hU : Cl xs U) :
      Cl xs (.FunctionType Ts U)
  | piNil {xs : List Id} {U : Ty} (hU : Cl xs U) : Cl xs (.PiType [] U)
  | piCons {xs : List Id} {x : Id} {T : Ty} {ps : List Param} {U : Ty} (hT : Cl xs T)
      (hr : Cl (x :: xs) (.PiType ps U)) : Cl xs (.PiType (.Param x T :: ps) U)
  | tup {xs : List Id} {Ts : List Ty} (hT : ∀ T ∈ Ts, Cl xs T) : Cl xs (.TupleType Ts)
  | set {xs : List Id} {A : Ty} (hA : Cl xs A) : Cl xs (.SetType A)
  | bag {xs : List Id} {A : Ty} (hA : Cl xs A) : Cl xs (.BagType A)
  | map {xs : List Id} {K V : Ty} (hK : Cl xs K) (hV : Cl xs V) : Cl xs (.MapType K V)
  | adt {xs : List Id} {s : Id} {Ts : List Ty} (hT : ∀ T ∈ Ts, Cl xs T) : Cl xs (.ADTType s Ts)
  | int {xs : List Id} : Cl xs .IntegerType
  | bool {xs : List Id} : Cl xs .BooleanType
  | unit {xs : List Id} : Cl xs .UnitType
  | char {xs : List Id} : Cl xs .CharType
  | real {xs : List Id} : Cl xs .RealType
  | string {xs : List Id} : Cl xs .StringType
  | bv {xs : List Id} {s : Bool} {w : Int} : Cl xs (.BVType s w)
  | fp {xs : List Id} {e s : Int} : Cl xs (.FPType e s)
  | rm {xs : List Id} : Cl xs .RoundingModeType
  | tparam {xs : List Id} {a : Id} : Cl xs (.TypeParameter a)
  | prop {xs : List Id} : Cl xs .PropType

theorem cl_of_closedIn : ∀ (n : Nat) (xs : List Id) (T : Ty), closedIn n xs T = true → Cl xs T
  | 0, _, _, h => by simp [closedIn] at h
  | n + 1, xs, T, h => by
    cases T with
    | RefinementType y B p =>
      simp only [closedIn, Bool.and_eq_true] at h
      exact .ref h.1.1 (cl_of_closedIn n xs B h.2)
    | FunctionType Ts U =>
      simp only [closedIn, Bool.and_eq_true, List.all_eq_true] at h
      exact .fn (fun T hT => cl_of_closedIn n xs T (h.1 T hT)) (cl_of_closedIn n xs U h.2)
    | PiType ps U =>
      cases ps with
      | nil => simp only [closedIn] at h; exact .piNil (cl_of_closedIn n xs U h)
      | cons q ps =>
        obtain ⟨x, T⟩ := q
        simp only [closedIn, Bool.and_eq_true] at h
        exact .piCons (cl_of_closedIn n xs T h.1) (cl_of_closedIn n (x :: xs) _ h.2)
    | TupleType Ts =>
      simp only [closedIn, List.all_eq_true] at h
      exact .tup fun T hT => cl_of_closedIn n xs T (h T hT)
    | SetType A => simp only [closedIn] at h; exact .set (cl_of_closedIn n xs A h)
    | BagType A => simp only [closedIn] at h; exact .bag (cl_of_closedIn n xs A h)
    | MapType K V =>
      simp only [closedIn, Bool.and_eq_true] at h
      exact .map (cl_of_closedIn n xs K h.1) (cl_of_closedIn n xs V h.2)
    | ADTType s Ts =>
      simp only [closedIn, List.all_eq_true] at h
      exact .adt fun T hT => cl_of_closedIn n xs T (h T hT)
    | SigmaType _ _ => simp [closedIn] at h
    | IntegerType => exact .int
    | BooleanType => exact .bool
    | UnitType => exact .unit
    | CharType => exact .char
    | RealType => exact .real
    | StringType => exact .string
    | BVType _ _ => exact .bv
    | FPType _ _ => exact .fp
    | RoundingModeType => exact .rm
    | TypeParameter _ => exact .tparam
    | PropType => exact .prop

theorem pureIn_mono {xs ys : List Id} (h : ∀ x ∈ xs, x ∈ ys) :
    ∀ e, pureIn xs e = true → pureIn ys e = true := by
  intro e
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | _ n ih =>
  cases e with
  | IntegerLiteral _ => intro _; rfl
  | BooleanLiteral _ => intro _; rfl
  | Variable z =>
    intro hp
    simp only [pureIn, List.contains_iff_mem] at hp ⊢
    exact h z hp
  | Not a =>
    intro hp
    simp only [pureIn] at hp ⊢
    exact ih _ (by subst hn; simp) a rfl hp
  | Plus a b | Minus a b | Times a b | LessThan a b | GreaterThan a b | LessEquals a b
  | GreaterEquals a b | Equals a b | Implies a b | Assume a b =>
    intro hp
    simp only [pureIn, Bool.and_eq_true] at hp ⊢
    exact ⟨ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl hp.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl hp.2⟩
  | IfExpr a b c =>
    intro hp
    simp only [pureIn, Bool.and_eq_true] at hp ⊢
    exact ⟨⟨ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl hp.1.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl hp.1.2⟩,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) c rfl hp.2⟩
  | FunctionInvocation f tps args =>
    intro hp
    simp only [pureIn] at hp ⊢
    exact pureIns_of fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl (pureIns_mem hp ha)
  | And es | Or es =>
    intro hp
    simp only [pureIn] at hp ⊢
    exact pureIns_of fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl (pureIns_mem hp ha)
  | TupleSelect a _ | ADTSelector a _ | IsConstructor a _ =>
    intro hp
    simp only [pureIn] at hp ⊢
    exact ih _ (by subst hn; simp; omega) a rfl hp
  | _ => intro hp; simp [pureIn] at hp

/-- The identifiers of bindings. -/
def bIds (bs : List Binding) : List Id := bs.map fun | .Binding x _ => x

/-- The bindings without those of `E` at their end. -/
def dropE (E vs : List Binding) : List Binding := vs.take (vs.length - E.length)

theorem dropE_append (E pre : List Binding) : dropE E (pre ++ E) = pre := by
  simp [dropE]

@[simp] theorem dropE_self (E : List Binding) : dropE E E = [] := by
  simp [dropE]

/-- The environment without the bindings of `E` at the end of its variables. -/
def mvEnv (E : List Binding) : Env → Env
  | .Env t vs => .Env t (dropE E vs)

/-- The question in the environment without the bindings of `E`. -/
def mvQ (E : List Binding) : Question → Question
  | .has_type P env v T => .has_type P (mvEnv E env) v T
  | .holds P env p => .holds P (mvEnv E env) p
  | .have_types P env vs Ts => .have_types P (mvEnv E env) vs Ts
  | .params_have_types P env vs ps => .params_have_types P (mvEnv E env) vs ps
  | .function_has_type P env f Ts U => .function_has_type P (mvEnv E env) f Ts U
  | .function_terminates P env f Ts => .function_terminates P (mvEnv E env) f Ts
  | .pi_has_type P env f ps U => .pi_has_type P (mvEnv E env) f ps U
  | .pi_terminates P env f ps => .pi_terminates P (mvEnv E env) f ps
  | .all_have_type P env vs T => .all_have_type P (mvEnv E env) vs T
  | .bag_has_type P env xs T => .bag_has_type P (mvEnv E env) xs T
  | .map_has_type P env xs T U => .map_has_type P (mvEnv E env) xs T U
  | .has_shape P env v T => .has_shape P (mvEnv E env) v T
  | .function_has_shape P env f Ts U => .function_has_shape P (mvEnv E env) f Ts U
  | .have_shapes P env vs Ts => .have_shapes P (mvEnv E env) vs Ts
  | .all_have_shape P env vs T => .all_have_shape P (mvEnv E env) vs T
  | .bag_has_shape P env xs T => .bag_has_shape P (mvEnv E env) xs T
  | .map_has_shape P env xs T U => .map_has_shape P (mvEnv E env) xs T U
  | q => q

/-- The environment is that of the variables `pre ++ E`, without types, where `pre` binds `xs`. -/
def Here (E : List Binding) (env : Env) (xs : List Id) : Prop :=
  ∃ pre, env = .Env [] (pre ++ E) ∧ ∀ x ∈ xs, x ∈ bIds pre

/-- The questions at closed types, or of pure predicates, in environments `pre ++ E`. -/
def CQ (E : List Binding) : Question → Prop
  | .has_type _ env _ T => ∃ xs, Here E env xs ∧ Cl xs T
  | .holds _ env p => ∃ xs, Here E env xs ∧ pureIn xs p = true
  | .have_types _ env _ Ts => ∃ xs, Here E env xs ∧ ∀ T ∈ Ts, Cl xs T
  | .params_have_types _ env _ ps => ∃ xs U, Here E env xs ∧ Cl xs (.PiType ps U)
  | .function_has_type _ env _ Ts U => ∃ xs, Here E env xs ∧ Cl xs (.FunctionType Ts U)
  | .function_terminates _ env _ Ts => ∃ xs, Here E env xs ∧ ∀ T ∈ Ts, Cl xs T
  | .pi_has_type _ env _ ps U => ∃ xs, Here E env xs ∧ Cl xs (.PiType ps U)
  | .pi_terminates _ env _ ps => ∃ xs U, Here E env xs ∧ Cl xs (.PiType ps U)
  | .all_have_type _ env _ T => ∃ xs, Here E env xs ∧ Cl xs T
  | .bag_has_type _ env _ T => ∃ xs, Here E env xs ∧ Cl xs T
  | .map_has_type _ env _ T U => ∃ xs, Here E env xs ∧ Cl xs T ∧ Cl xs U
  | .has_shape _ env _ _ => Here E env []
  | .function_has_shape _ env _ _ _ => Here E env []
  | .have_shapes _ env _ _ => Here E env []
  | .all_have_shape _ env _ _ => Here E env []
  | .bag_has_shape _ env _ _ => Here E env []
  | .map_has_shape _ env _ _ _ => Here E env []
  | _ => False

/-- Moves the questions of `CQ` to the environments without the bindings of `E`. -/
noncomputable def fE (E : List Binding) (q : Question) : Question :=
  open Classical in if CQ E q then mvQ E q else q

theorem fE_of {E : List Binding} {q : Question} (h : CQ E q) : fE E q = mvQ E q := by
  simp [fE, h]

theorem fE_not {E : List Binding} {q : Question} (h : ¬ CQ E q) : fE E q = q := by
  simp [fE, h]

/-- `fE` leaves the questions of guarded evaluation where they are. -/
theorem agree_fE {E : List Binding} (qa : Question → Bool) : AgreeGuard (fun r => qa (fE E r)) qa :=
  ⟨fun _ _ _ => by show qa (fE E _) = _; rw [fE_not (by simp [CQ])],
    fun _ _ _ => by show qa (fE E _) = _; rw [fE_not (by simp [CQ])]⟩

theorem eval_with_fE {O : Oracle} {E : List Binding} (qa : Question → Bool) {P : Program} {g : Bool}
    (n : Int) (env : Env) (e : Expr) :
    eval_with O (fun r => qa (fE E r)) P g n env e = eval_with O qa P g n env e :=
  eval_with_congr (fun _ => agree_fE qa) n env e

theorem eval_with_fE' {O : Oracle} {E : List Binding} (qa : Question → Bool) {P : Program} {g : Bool}
    (n : Int) (env : Env) (e : Expr) :
    eval_with O (qa ∘ fE E) P g n env e = eval_with O qa P g n env e :=
  eval_with_fE qa n env e

theorem apply_with_fE {O : Oracle} {E : List Binding} (qa : Question → Bool) {P : Program} {g : Bool}
    (n : Int) (f : Value) (vs : List Value) :
    apply_with O (fun r => qa (fE E r)) P g n f vs = apply_with O qa P g n f vs :=
  apply_with_congr' (fun _ => agree_fE qa) n f vs

theorem apply_with_fE' {O : Oracle} {E : List Binding} (qa : Question → Bool) {P : Program} {g : Bool}
    (n : Int) (f : Value) (vs : List Value) :
    apply_with O (qa ∘ fE E) P g n f vs = apply_with O qa P g n f vs :=
  apply_with_fE qa n f vs

theorem apply_with_fE_eq {O : Oracle} {E : List Binding} (qa : Question → Bool) :
    apply_with O (qa ∘ fE E) = apply_with O qa := by
  funext P g n f vs; exact apply_with_fE qa n f vs

theorem lookup_pre {E : List Binding} : ∀ {pre : List Binding} {x : Id}, x ∈ bIds pre →
    lookup_var (pre ++ E) x = lookup_var pre x
  | [], _, h => by simp [bIds] at h
  | .Binding y w :: pre, x, h => by
    simp only [List.cons_append, lookup_var]
    split
    · rfl
    · next hne =>
      simp only [bIds, List.map_cons, List.mem_cons] at h
      exact lookup_pre (h.resolve_left hne)

theorem cl_mono {xs : List Id} {T : Ty} (h : Cl xs T) : ∀ {ys : List Id}, (∀ x ∈ xs, x ∈ ys) → Cl ys T := by
  induction h with
  | ref hp _ ih => intro ys hys; exact .ref (pureIn_mono (by
      intro x hx; simp only [List.mem_cons] at hx ⊢; exact hx.imp_right (hys x)) _ hp) (ih hys)
  | fn _ _ ihT ihU => intro ys hys; exact .fn (fun T hT => ihT T hT hys) (ihU hys)
  | piNil _ ih => intro ys hys; exact .piNil (ih hys)
  | piCons _ _ ihT ihr => intro ys hys; exact .piCons (ihT hys) (ihr (by
      intro x hx; simp only [List.mem_cons] at hx ⊢; exact hx.imp_right (hys x)))
  | tup _ ih => intro ys hys; exact .tup fun T hT => ih T hT hys
  | set _ ih => intro ys hys; exact .set (ih hys)
  | bag _ ih => intro ys hys; exact .bag (ih hys)
  | map _ _ ihK ihV => intro ys hys; exact .map (ihK hys) (ihV hys)
  | adt _ ih => intro ys hys; exact .adt fun T hT => ih T hT hys
  | int => intro _ _; exact .int
  | bool => intro _ _; exact .bool
  | unit => intro _ _; exact .unit
  | char => intro _ _; exact .char
  | real => intro _ _; exact .real
  | string => intro _ _; exact .string
  | bv => intro _ _; exact .bv
  | fp => intro _ _; exact .fp
  | rm => intro _ _; exact .rm
  | tparam => intro _ _; exact .tparam
  | prop => intro _ _; exact .prop

/-- The type of the result of a closed dependent type of function values is closed in the
parameters too. -/
theorem cl_pi_res : ∀ {xs : List Id} {ps : List Param} {U : Ty}, Cl xs (.PiType ps U) →
    Cl (param_ids ps ++ xs) U
  | _, [], _, h => by cases h; simpa [param_ids]
  | _, .Param x T :: ps, _, h => by
    cases h with
    | piCons _ hr =>
      refine cl_mono (cl_pi_res hr) ?_
      intro y hy
      simp only [param_ids, List.mem_append, List.mem_cons] at hy ⊢
      rcases hy with h | h | h
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h

mutual
theorem cl_erase {xs : List Id} {T : Ty} (h : Cl xs T) (ys : List Id) : Cl ys (erase T) := by
  induction h with
  | ref _ _ ih => rw [erase]; exact ih
  | fn _ _ ihT ihU =>
    rw [erase]; exact .fn (cl_erase_all_of fun T hT => ihT T hT) ihU
  | @piNil xs U _ ih => rw [erase]; exact .fn (by simp [erase_params]) ih
  | @piCons xs x T ps U hT hr ihT ihr =>
    rw [erase]
    rw [erase] at ihr
    cases ihr with
    | fn hT' hU' =>
      refine .fn ?_ hU'
      intro T' h'
      simp only [erase_params, List.mem_cons] at h'
      rcases h' with rfl | h'
      · exact ihT
      · exact hT' T' h'
  | tup _ ih => rw [erase]; exact .tup (cl_erase_all_of fun T hT => ih T hT)
  | set _ ih => rw [erase]; exact .set ih
  | bag _ ih => rw [erase]; exact .bag ih
  | map _ _ ihK ihV => rw [erase]; exact .map ihK ihV
  | adt _ ih => rw [erase]; exact .adt (cl_erase_all_of fun T hT => ih T hT)
  | int => exact .int
  | bool => exact .bool
  | unit => exact .unit
  | char => exact .char
  | real => exact .real
  | string => exact .string
  | bv => exact .bv
  | fp => exact .fp
  | rm => exact .rm
  | tparam => exact .tparam
  | prop => exact .prop
theorem cl_erase_all_of {ys : List Id} : ∀ {Ts : List Ty}, (∀ T ∈ Ts, Cl ys (erase T)) →
    ∀ T ∈ erase_all Ts, Cl ys T
  | [], _ => by simp [erase_all]
  | T :: Ts, h => by
    intro U hU
    simp only [erase_all, List.mem_cons] at hU
    rcases hU with rfl | hU
    · exact h T List.mem_cons_self
    · exact cl_erase_all_of (fun T hT => h T (List.mem_cons_of_mem _ hT)) U hU
end

theorem mem_erase_params {T : Ty} : ∀ {ps : List Param}, T ∈ erase_params ps →
    ∃ x U, Param.Param x U ∈ ps ∧ T = erase U
  | [], h => by simp [erase_params] at h
  | .Param x U :: ps, h => by
    simp only [erase_params, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, U, List.mem_cons_self, rfl⟩
    · obtain ⟨y, V, hm, rfl⟩ := mem_erase_params h
      exact ⟨y, V, List.mem_cons_of_mem _ hm, rfl⟩

theorem mem_append_types_g : ∀ {xs ys : List Ty} {t : Ty}, t ∈ append_types xs ys → t ∈ xs ∨ t ∈ ys
  | [], _, _, h => by simp only [append_types] at h; exact .inr h
  | x :: xs, ys, t, h => by
    simp only [append_types, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl List.mem_cons_self
    · rcases mem_append_types_g h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h

/-- An erased type has no refinement, so that it is closed in any variables. -/
theorem cl_erase_any_k (ys : List Id) : ∀ (n : Nat) (T : Ty), sizeOf T < n → Cl ys (erase T)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, T, h => by
    have ihL : ∀ {Ts : List Ty}, sizeOf Ts < n + 1 → ∀ T ∈ erase_all Ts, Cl ys T := fun hs =>
      cl_erase_all_of fun T hT => cl_erase_any_k ys n T (by
        have := List.sizeOf_lt_of_mem hT; omega)
    have ihP : ∀ {ps : List Param}, sizeOf ps < n + 1 → ∀ T ∈ erase_params ps, Cl ys T :=
      fun hs T hT => by
        obtain ⟨x, U, hm, rfl⟩ := mem_erase_params hT
        have := List.sizeOf_lt_of_mem hm
        simp only [Param.Param.sizeOf_spec] at this
        exact cl_erase_any_k ys n U (by omega)
    cases T with
    | RefinementType y B p =>
      simp only [Ty.RefinementType.sizeOf_spec] at h
      rw [erase]; exact cl_erase_any_k ys n B (by omega)
    | FunctionType Ts U =>
      simp only [Ty.FunctionType.sizeOf_spec] at h
      rw [erase]; exact .fn (ihL (by omega)) (cl_erase_any_k ys n U (by omega))
    | PiType ps U =>
      simp only [Ty.PiType.sizeOf_spec] at h
      rw [erase]; exact .fn (ihP (by omega)) (cl_erase_any_k ys n U (by omega))
    | SigmaType ps U =>
      simp only [Ty.SigmaType.sizeOf_spec] at h
      rw [erase]
      refine .tup fun T hT => ?_
      rcases mem_append_types_g hT with hT | hT
      · exact ihP (by omega) T hT
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        subst hT; exact cl_erase_any_k ys n U (by omega)
    | TupleType Ts =>
      simp only [Ty.TupleType.sizeOf_spec] at h
      rw [erase]; exact .tup (ihL (by omega))
    | SetType A =>
      simp only [Ty.SetType.sizeOf_spec] at h
      rw [erase]; exact .set (cl_erase_any_k ys n A (by omega))
    | BagType A =>
      simp only [Ty.BagType.sizeOf_spec] at h
      rw [erase]; exact .bag (cl_erase_any_k ys n A (by omega))
    | MapType K V =>
      simp only [Ty.MapType.sizeOf_spec] at h
      rw [erase]; exact .map (cl_erase_any_k ys n K (by omega)) (cl_erase_any_k ys n V (by omega))
    | ADTType s Ts =>
      simp only [Ty.ADTType.sizeOf_spec] at h
      rw [erase]; exact .adt (ihL (by omega))
    | IntegerType => exact .int
    | BooleanType => exact .bool
    | UnitType => exact .unit
    | CharType => exact .char
    | RealType => exact .real
    | StringType => exact .string
    | BVType => exact .bv
    | FPType => exact .fp
    | RoundingModeType => exact .rm
    | TypeParameter => exact .tparam
    | PropType => exact .prop

theorem cl_erase_any (ys : List Id) (T : Ty) : Cl ys (erase T) :=
  cl_erase_any_k ys _ T (Nat.lt_succ_self _)

theorem cl_erase_all_any (ys : List Id) (Ts : List Ty) : ∀ T ∈ erase_all Ts, Cl ys T :=
  cl_erase_all_of fun T _ => cl_erase_any ys T

theorem cl_erase_params_any (ys : List Id) (ps : List Param) : ∀ T ∈ erase_params ps, Cl ys T :=
  fun T hT => by
    obtain ⟨x, U, -, rfl⟩ := mem_erase_params hT
    exact cl_erase_any ys U

theorem bIds_bind_all : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → bIds bs = ids
  | [], [], bs, h => by simp [bind_all] at h; subst h; rfl
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, h => by
    simp only [bind_all] at h
    split at h
    · next bs' hb =>
      simp only [Result.Ok.injEq] at h
      subst h
      simp [bIds, ← bIds_bind_all hb]
    · cases h
    · cases h

theorem append_env_eq : ∀ (bs vs : List Binding), append_env bs vs = bs ++ vs
  | [], _ => rfl
  | _ :: bs, vs => by simp [append_env, append_env_eq bs vs]

/-! ## The questions consulted by the definitions of questions of `CQ` -/

section
variable {E : List Binding} {P : Program} {pre : List Binding} {xs : List Id}
  (hx : ∀ x ∈ xs, x ∈ bIds pre)
include hx

theorem here : Here E (.Env [] (pre ++ E)) xs := ⟨pre, rfl, hx⟩

theorem fE_has_type {T : Ty} (hT : Cl xs T) (v : Value) :
    fE E (.has_type P (.Env [] (pre ++ E)) v T) = .has_type P (.Env [] pre) v T := by
  rw [fE_of (show CQ E (.has_type P (.Env [] (pre ++ E)) v T) from ⟨xs, here hx, hT⟩)]; simp [mvQ, mvEnv, dropE_append]

theorem fE_have_types {Ts : List Ty} (hT : ∀ T ∈ Ts, Cl xs T) (vs : List Value) :
    fE E (.have_types P (.Env [] (pre ++ E)) vs Ts) = .have_types P (.Env [] pre) vs Ts := by
  rw [fE_of (show CQ E (.have_types P (.Env [] (pre ++ E)) vs Ts) from ⟨xs, here hx, hT⟩)]; simp [mvQ, mvEnv, dropE_append]

theorem fE_params {ps : List Param} {U : Ty} (hT : Cl xs (.PiType ps U)) (vs : List Value) :
    fE E (.params_have_types P (.Env [] (pre ++ E)) vs ps) =
      .params_have_types P (.Env [] pre) vs ps := by
  rw [fE_of (show CQ E (.params_have_types P (.Env [] (pre ++ E)) vs ps) from ⟨xs, U, here hx, hT⟩)]; simp [mvQ, mvEnv, dropE_append]

theorem fE_fht {Ts : List Ty} {U : Ty} (hT : Cl xs (.FunctionType Ts U)) (f : Value) :
    fE E (.function_has_type P (.Env [] (pre ++ E)) f Ts U) =
      .function_has_type P (.Env [] pre) f Ts U := by
  rw [fE_of (show CQ E (.function_has_type P (.Env [] (pre ++ E)) f Ts U) from ⟨xs, here hx, hT⟩)]; simp [mvQ, mvEnv, dropE_append]

theorem fE_fterm {Ts : List Ty} (hT : ∀ T ∈ Ts, Cl xs T) (f : Value) :
    fE E (.function_terminates P (.Env [] (pre ++ E)) f Ts) =
      .function_terminates P (.Env [] pre) f Ts := by
  rw [fE_of (show CQ E (.function_terminates P (.Env [] (pre ++ E)) f Ts) from ⟨xs, here hx, hT⟩)]; simp [mvQ, mvEnv, dropE_append]

theorem fE_pht {ps : List Param} {U : Ty} (hT : Cl xs (.PiType ps U)) (f : Value) :
    fE E (.pi_has_type P (.Env [] (pre ++ E)) f ps U) = .pi_has_type P (.Env [] pre) f ps U := by
  rw [fE_of (show CQ E (.pi_has_type P (.Env [] (pre ++ E)) f ps U) from ⟨xs, here hx, hT⟩)]; simp [mvQ, mvEnv, dropE_append]

theorem fE_pterm {ps : List Param} {U : Ty} (hT : Cl xs (.PiType ps U)) (f : Value) :
    fE E (.pi_terminates P (.Env [] (pre ++ E)) f ps) = .pi_terminates P (.Env [] pre) f ps := by
  rw [fE_of (show CQ E (.pi_terminates P (.Env [] (pre ++ E)) f ps) from ⟨xs, U, here hx, hT⟩)]; simp [mvQ, mvEnv, dropE_append]

theorem fE_all {T : Ty} (hT : Cl xs T) (vs : List Value) :
    fE E (.all_have_type P (.Env [] (pre ++ E)) vs T) = .all_have_type P (.Env [] pre) vs T := by
  rw [fE_of (show CQ E (.all_have_type P (.Env [] (pre ++ E)) vs T) from ⟨xs, here hx, hT⟩)]; simp [mvQ, mvEnv, dropE_append]

theorem fE_bag {T : Ty} (hT : Cl xs T) (vs : List BagEntry) :
    fE E (.bag_has_type P (.Env [] (pre ++ E)) vs T) = .bag_has_type P (.Env [] pre) vs T := by
  rw [fE_of (show CQ E (.bag_has_type P (.Env [] (pre ++ E)) vs T) from ⟨xs, here hx, hT⟩)]; simp [mvQ, mvEnv, dropE_append]

theorem fE_map {T U : Ty} (hT : Cl xs T) (hU : Cl xs U) (vs : List MapEntry) :
    fE E (.map_has_type P (.Env [] (pre ++ E)) vs T U) = .map_has_type P (.Env [] pre) vs T U := by
  rw [fE_of (show CQ E (.map_has_type P (.Env [] (pre ++ E)) vs T U) from ⟨xs, here hx, hT, hU⟩)]; simp [mvQ, mvEnv, dropE_append]

theorem fE_holds {p : Expr} (hp : pureIn xs p = true) :
    fE E (.holds P (.Env [] (pre ++ E)) p) = .holds P (.Env [] pre) p := by
  rw [fE_of (show CQ E (.holds P (.Env [] (pre ++ E)) p) from ⟨xs, here hx, hp⟩)]; simp [mvQ, mvEnv, dropE_append]

end

theorem here_nil {E pre : List Binding} : Here E (.Env [] (pre ++ E)) [] :=
  ⟨pre, rfl, fun _ h => by cases h⟩

theorem fE_hs {E pre : List Binding} {P : Program} (v : Value) (T : Ty) :
    fE E (.has_shape P (.Env [] (pre ++ E)) v T) = .has_shape P (.Env [] pre) v T := by
  rw [fE_of (show CQ E (.has_shape P (.Env [] (pre ++ E)) v T) from here_nil)]
  simp [mvQ, mvEnv, dropE_append]

theorem fE_fhs {E pre : List Binding} {P : Program} (f : Value) (Ts : List Ty) (U : Ty) :
    fE E (.function_has_shape P (.Env [] (pre ++ E)) f Ts U) =
      .function_has_shape P (.Env [] pre) f Ts U := by
  rw [fE_of (show CQ E (.function_has_shape P (.Env [] (pre ++ E)) f Ts U) from here_nil)]
  simp [mvQ, mvEnv, dropE_append]

theorem fE_hs_nil {E : List Binding} (hE : E ≠ []) {P : Program} {t : List TypeBinding}
    (v : Value) (T : Ty) : fE E (.has_shape P (.Env t []) v T) = .has_shape P (.Env t []) v T := by
  refine fE_not ?_
  rintro ⟨pre, he, _⟩
  simp only [Env.Env.injEq] at he
  exact hE (List.append_eq_nil_iff.mp he.2.symm).2

theorem fE_hss {E pre : List Binding} {P : Program} (vs : List Value) (Ts : List Ty) :
    fE E (.have_shapes P (.Env [] (pre ++ E)) vs Ts) = .have_shapes P (.Env [] pre) vs Ts := by
  rw [fE_of (show CQ E (.have_shapes P (.Env [] (pre ++ E)) vs Ts) from here_nil)]
  simp [mvQ, mvEnv, dropE_append]

theorem fE_hss_nil {E : List Binding} (hE : E ≠ []) {P : Program} {t : List TypeBinding}
    (vs : List Value) (Ts : List Ty) :
    fE E (.have_shapes P (.Env t []) vs Ts) = .have_shapes P (.Env t []) vs Ts := by
  refine fE_not ?_
  rintro ⟨pre, he, _⟩
  simp only [Env.Env.injEq] at he
  exact hE (List.append_eq_nil_iff.mp he.2.symm).2

theorem fE_ahs {E pre : List Binding} {P : Program} (vs : List Value) (T : Ty) :
    fE E (.all_have_shape P (.Env [] (pre ++ E)) vs T) = .all_have_shape P (.Env [] pre) vs T := by
  rw [fE_of (show CQ E (.all_have_shape P (.Env [] (pre ++ E)) vs T) from here_nil)]
  simp [mvQ, mvEnv, dropE_append]

theorem fE_bhs {E pre : List Binding} {P : Program} (xs : List BagEntry) (T : Ty) :
    fE E (.bag_has_shape P (.Env [] (pre ++ E)) xs T) = .bag_has_shape P (.Env [] pre) xs T := by
  rw [fE_of (show CQ E (.bag_has_shape P (.Env [] (pre ++ E)) xs T) from here_nil)]
  simp [mvQ, mvEnv, dropE_append]

theorem fE_mhs {E pre : List Binding} {P : Program} (xs : List MapEntry) (T U : Ty) :
    fE E (.map_has_shape P (.Env [] (pre ++ E)) xs T U) = .map_has_shape P (.Env [] pre) xs T U := by
  rw [fE_of (show CQ E (.map_has_shape P (.Env [] (pre ++ E)) xs T U) from here_nil)]
  simp [mvQ, mvEnv, dropE_append]


theorem fE_nil {E : List Binding} (hE : E ≠ []) {P : Program} {t : List TypeBinding}
    {vs : List Value} {ps : List Param} :
    fE E (.params_have_types P (.Env t []) vs ps) = .params_have_types P (.Env t []) vs ps := by
  refine fE_not ?_
  rintro ⟨xs, U, ⟨pre, he, _⟩, _⟩
  simp only [Env.Env.injEq] at he
  exact hE (List.append_eq_nil_iff.mp he.2.symm).2

theorem value_holds_fE {O : Oracle} {E : List Binding} {qa : Question → Bool} {P : Program}
    (v : Value) : value_holds_with O (qa ∘ fE E) P v = value_holds_with O qa P v := by
  cases v <;> simp only [value_holds_with, Function.comp]
  rw [fE_not (by simp [CQ])]

theorem fE_inv {E : List Binding} {P : Program} {f : Id} {args : List Ty} {tenv : List TypeBinding}
    {v : Value} : fE E (.invariant_holds P f args tenv v) = .invariant_holds P f args tenv v :=
  fE_not (by simp [CQ])

theorem fE_sigma {E : List Binding} {P : Program} {env : Env} {vs : List Value} {ps : List Param}
    {U : Ty} : fE E (.sigma_has_type P env vs ps U) = .sigma_has_type P env vs ps U :=
  fE_not (by simp [CQ])

/-- The definition of a question of `CQ` without the bindings of `E` is that of the question,
with the questions it consults moved likewise. -/
theorem rhs_comm {O : Oracle} {E : List Binding} (hE : E ≠ []) (qa : Question → Bool) :
    ∀ q, CQ E q → O.rhsWith qa (mvQ E q) = O.rhsWith (qa ∘ fE E) q := by
  intro q hq
  cases q with
  | has_type P env v T =>
    obtain ⟨xs, ⟨pre, rfl, hx⟩, hT⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    cases T with
    | RefinementType y B p =>
      cases hT with
      | ref hp hB =>
      have hx' : ∀ z ∈ y :: xs, z ∈ bIds (.Binding y v :: pre) := by
        intro z hz
        simp only [List.mem_cons, bIds, List.map_cons] at hz ⊢
        exact hz.imp_right (hx z)
      have h2 := fE_holds (E := E) (P := P) hx' hp
      simp only [List.cons_append] at h2
      simp only [Oracle.rhsWith, Function.comp, fE_has_type hx hB, env_bind, h2]
    | FunctionType Ts U =>
      cases hT with
      | fn hTs hU =>
      simp only [Oracle.rhsWith, Function.comp, fE_fht hx (Cl.fn hTs hU), fE_fterm hx hTs]
      rfl
    | PiType ps U =>
      simp only [Oracle.rhsWith, Function.comp, fE_pht hx hT, fE_pterm hx hT]
      rfl
    | TupleType Ts =>
      cases hT with
      | tup hTs => simp only [Oracle.rhsWith, Function.comp, fE_have_types hx hTs]
    | SetType A =>
      cases hT with
      | set hA => simp only [Oracle.rhsWith, Function.comp, env_types, fE_all hx hA]; rfl
    | BagType A =>
      cases hT with
      | bag hA => simp only [Oracle.rhsWith, Function.comp, env_types, fE_bag hx hA]; rfl
    | MapType K V =>
      cases hT with
      | map hK hV => simp only [Oracle.rhsWith, Function.comp, env_types, fE_has_type hx hV, fE_map hx hK hV]; rfl
    | ADTType s args =>
      cases v <;> simp only [Oracle.rhsWith, Function.comp, env_types, fE_nil hE, fE_inv]; rfl
    | SigmaType _ _ => cases hT
    | TypeParameter a => simp [Oracle.rhsWith, env_types, lookup_type]
    | _ => simp only [Oracle.rhsWith]
  | holds P env p =>
    obtain ⟨xs, ⟨pre, rfl, hx⟩, hp⟩ := hq
    simp only [mvQ, mvEnv, dropE_append, Oracle.rhsWith]
    have he : ∀ fuel, eval_with O qa P true fuel (.Env [] (pre ++ E)) p =
        eval_with O qa P true fuel (.Env [] pre) p :=
      fun fuel => eval_with_agree (env1 := .Env [] (pre ++ E)) (env2 := .Env [] pre)
        (fun x hx' => by simpa only [env_vars] using lookup_pre (hx x hx')) rfl p hp
    refine decide_eq_decide.mpr (exists_congr fun fuel => exists_congr fun w => ?_)
    rw [eval_with_fE', he fuel, value_holds_fE]
  | have_types P env vs Ts =>
    obtain ⟨xs, ⟨pre, rfl, hx⟩, hT⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    cases vs with
    | nil => cases Ts <;> rfl
    | cons v vs =>
      cases Ts with
      | nil => rfl
      | cons T Ts =>
        simp only [Oracle.rhsWith, Function.comp, fE_has_type hx (hT T List.mem_cons_self),
          fE_have_types hx (fun U hU => hT U (List.mem_cons_of_mem _ hU))]
  | params_have_types P env vs ps =>
    obtain ⟨xs, U, ⟨pre, rfl, hx⟩, hT⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    cases vs with
    | nil => cases ps <;> rfl
    | cons v vs =>
      cases ps with
      | nil => rfl
      | cons q ps =>
        obtain ⟨x, T⟩ := q
        cases hT with
        | piCons hT1 hr =>
        have hx' : ∀ z ∈ x :: xs, z ∈ bIds (.Binding x v :: pre) := by
          intro z hz
          simp only [List.mem_cons, bIds, List.map_cons] at hz ⊢
          exact hz.imp_right (hx z)
        have h2 := fE_params (E := E) (P := P) hx' hr vs
        simp only [List.cons_append] at h2
        simp only [Oracle.rhsWith, Function.comp, fE_has_type hx hT1, env_bind, h2]
  | function_has_type P env f Ts U =>
    obtain ⟨xs, ⟨pre, rfl, hx⟩, hT⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    cases hT with
    | fn hTs hU =>
    simp only [Oracle.rhsWith, Function.comp, env_types, env_vars]
    refine decide_eq_decide.mpr ?_
    rw [apply_with_fE_eq]
    simp only [fE_have_types hx (cl_erase_all_any _ _), fE_has_type hx (cl_erase_any _ _),
      fE_have_types hx hTs, fE_has_type hx hU, fE_hss, fE_hs]
  | function_terminates P env f Ts =>
    obtain ⟨xs, ⟨pre, rfl, hx⟩, hT⟩ := hq
    simp only [mvQ, mvEnv, dropE_append, Oracle.rhsWith, Function.comp]
    obtain ⟨_, _, _, _, _, ft⟩ := P
    cases ft
    · rfl
    · refine decide_eq_decide.mpr ?_
      rw [apply_with_fE_eq]
      simp only [fE_have_types hx hT]
  | pi_has_type P env f ps U =>
    obtain ⟨xs, ⟨pre, rfl, hx⟩, hT⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    simp only [Oracle.rhsWith, Function.comp, env_types, env_vars]
    refine decide_eq_decide.mpr ?_
    rw [apply_with_fE_eq]
    simp only [fE_have_types hx (cl_erase_params_any _ _), fE_has_type hx (cl_erase_any _ _), fE_hss, fE_hs,
      fE_params hx hT, append_env_eq]
    refine forall_congr' fun vs => forall_congr' fun fuel => forall_congr' fun r =>
      forall_congr' fun bs => ?_
    by_cases hb : bind_all (param_ids ps) vs = .Ok bs
    · have hx' : ∀ z ∈ param_ids ps ++ xs, z ∈ bIds (bs ++ pre) := by
        intro z hz
        simp only [List.mem_append, bIds, List.map_append] at hz ⊢
        rcases hz with hz | hz
        · left; have := bIds_bind_all hb; simp only [bIds] at this; rw [this]; exact hz
        · right; exact hx z hz
      have h2 := fE_has_type (E := E) (P := P) hx' (cl_pi_res hT) r
      simp only [List.append_assoc] at h2
      rw [h2]
    · simp [hb]
  | pi_terminates P env f ps =>
    obtain ⟨xs, U, ⟨pre, rfl, hx⟩, hT⟩ := hq
    simp only [mvQ, mvEnv, dropE_append, Oracle.rhsWith, Function.comp]
    obtain ⟨_, _, _, _, _, ft⟩ := P
    cases ft
    · rfl
    · refine decide_eq_decide.mpr ?_
      rw [apply_with_fE_eq]
      simp only [fE_params hx hT]
  | all_have_type P env vs T =>
    obtain ⟨xs, ⟨pre, rfl, hx⟩, hT⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    cases vs with
    | nil => rfl
    | cons v vs => simp only [Oracle.rhsWith, Function.comp, fE_has_type hx hT, fE_all hx hT]
  | bag_has_type P env xs T =>
    obtain ⟨ys, ⟨pre, rfl, hx⟩, hT⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨x, n⟩ := b
      simp only [Oracle.rhsWith, Function.comp, fE_has_type hx hT, fE_bag hx hT]
  | map_has_type P env xs T U =>
    obtain ⟨ys, ⟨pre, rfl, hx⟩, hT, hU⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨k, w⟩ := b
      simp only [Oracle.rhsWith, Function.comp, fE_has_type hx hT, fE_has_type hx hU,
        fE_map hx hT hU]
  | has_shape P env v T =>
    obtain ⟨pre, rfl, _⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    cases T with
    | TypeParameter a => simp [Oracle.rhsWith, env_types, lookup_type]
    | TupleType Ts => cases v <;> simp only [Oracle.rhsWith, Function.comp, fE_hss]
    | SetType A => cases v <;> simp only [Oracle.rhsWith, Function.comp, fE_ahs]
    | BagType A => cases v <;> simp only [Oracle.rhsWith, Function.comp, fE_bhs]
    | MapType K V => cases v <;> simp only [Oracle.rhsWith, Function.comp, fE_hs, fE_mhs]
    | FunctionType Ts U => cases v <;> simp only [Oracle.rhsWith, Function.comp, fE_fhs]; rfl
    | PiType ps U => cases v <;> simp only [Oracle.rhsWith, Function.comp, env_vars, fE_fhs]; rfl
    | SigmaType ps U => cases v <;> simp only [Oracle.rhsWith, Function.comp, env_vars, env_types, fE_hss]
    | RefinementType y B p => simp only [Oracle.rhsWith, Function.comp, fE_hs]
    | ADTType s args =>
      cases v <;> simp only [Oracle.rhsWith, Function.comp, env_types, fE_hss_nil hE]; rfl
    | _ => simp only [Oracle.rhsWith]
  | function_has_shape P env f Ts U =>
    obtain ⟨pre, rfl, _⟩ := hq
    simp only [mvQ, mvEnv, dropE_append, Oracle.rhsWith]
    refine decide_eq_decide.mpr ?_
    rw [apply_with_fE_eq]
    simp only [Function.comp, fE_hss, fE_hs]
  | have_shapes P env vs Ts =>
    obtain ⟨pre, rfl, _⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    cases vs with
    | nil => cases Ts <;> rfl
    | cons v vs => cases Ts <;> simp only [Oracle.rhsWith, Function.comp, fE_hs, fE_hss]
  | all_have_shape P env vs T =>
    obtain ⟨pre, rfl, _⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    cases vs with
    | nil => rfl
    | cons v vs => simp only [Oracle.rhsWith, Function.comp, fE_hs, fE_ahs]
  | bag_has_shape P env xs T =>
    obtain ⟨pre, rfl, _⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨x, n⟩ := b
      simp only [Oracle.rhsWith, Function.comp, fE_hs, fE_bhs]
  | map_has_shape P env xs T U =>
    obtain ⟨pre, rfl, _⟩ := hq
    simp only [mvQ, mvEnv, dropE_append]
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨k, w⟩ := b
      simp only [Oracle.rhsWith, Function.comp, fE_hs, fE_mhs]
  | _ => simp [CQ] at hq

/-- A question of `CQ` is determined as it is without the bindings of `E`. -/
theorem det_closed_drop {O : Oracle} {E : List Binding} (hE : E ≠ []) {q : Question} {β : Bool}
    (hq : CQ E q) (h : O.Det q β) : O.Det (mvQ E q) β := by
  have := Oracle.Det.map (fE E) (CQ E) (fun _ h => fE_not h)
    (fun q hq qa => by rw [fE_of hq]; exact rhs_comm hE qa q hq) h hq
  rwa [fE_of hq] at this

/-- A value of a type whose refinements mention no variable is of it without the variables,
where its typing is determined. -/
theorem det_has_type_closed {O : Oracle} {P : Program} {E : List Binding} {v : Value} {T : Ty}
    {n : Nat} (hT : closedIn n [] T = true) {β : Bool}
    (h : O.Det (.has_type P (.Env [] E) v T) β) : O.Det (.has_type P (.Env [] []) v T) β := by
  by_cases hE : E = []
  · subst hE; exact h
  have := det_closed_drop (E := E) hE (q := .has_type P (.Env [] ([] ++ E)) v T)
    ⟨[], ⟨[], rfl, fun _ h => by cases h⟩, cl_of_closedIn n [] T hT⟩ (by simpa using h)
  simpa [mvQ, mvEnv, dropE_append] using this


/-! ## Closed types mention no variable -/

theorem occurs_free_types_iff {z : Id} :
    ∀ ts : List Ty, occurs_free_types z ts = true ↔ ∃ t ∈ ts, occurs_free_type z t = true
  | [] => by simp [occurs_free_types]
  | t :: ts => by
    simp only [occurs_free_types, Bool.or_eq_true, occurs_free_types_iff ts, List.mem_cons,
      exists_eq_or_imp]

mutual
theorem fv_tyNoRef (z : Id) : ∀ t : Ty, tyNoRef t = true → occurs_free_type z t = false
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [tyNoRef] at h; simp only [occurs_free_type]; exact fv_tyNoRefs z ts h
  | .FunctionType ts u, h => by
    simp only [tyNoRef, Bool.and_eq_true] at h
    simp only [occurs_free_type, fv_tyNoRefs z ts h.1, fv_tyNoRef z u h.2, Bool.or_self]
  | .SetType a, h | .BagType a, h => by
    simp only [tyNoRef] at h; simp only [occurs_free_type]; exact fv_tyNoRef z a h
  | .MapType a b, h => by
    simp only [tyNoRef, Bool.and_eq_true] at h
    simp only [occurs_free_type, fv_tyNoRef z a h.1, fv_tyNoRef z b h.2, Bool.or_self]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [tyNoRef] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [occurs_free_type]

theorem fv_tyNoRefs (z : Id) : ∀ ts : List Ty, tyNoRefs ts = true → occurs_free_types z ts = false
  | [], _ => by simp [occurs_free_types]
  | t :: ts, h => by
    simp only [tyNoRefs, Bool.and_eq_true] at h
    simp only [occurs_free_types, fv_tyNoRef z t h.1, fv_tyNoRefs z ts h.2, Bool.or_self]
end

theorem occurs_free_exprs_mem {z : Id} : ∀ {es : List Expr}, occurs_free_exprs z es = true →
    ∃ a ∈ es, occurs_free z a = true
  | e :: es, h => by
    simp only [occurs_free_exprs, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨e, by simp, h⟩
    · obtain ⟨a, ha, hfa⟩ := occurs_free_exprs_mem h
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

/-- The variables of a predicate of `pureIn xs` whose calls' type arguments mention none are
of `xs`. -/
theorem fv_pureIn {xs : List Id} {z : Id} :
    ∀ e, pureIn xs e = true → argsNoRef e = true → occurs_free z e = true → z ∈ xs := by
  intro e
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | _ n ih =>
  cases e with
  | Variable y =>
    intro hp _ hf
    simp only [pureIn, List.contains_iff_mem] at hp
    simp only [occurs_free, decide_eq_true_eq] at hf
    exact hf ▸ hp
  | Not a =>
    intro hp ha hf
    simp only [pureIn] at hp; simp only [argsNoRef] at ha; simp only [occurs_free] at hf
    exact ih _ (by subst hn; simp) a rfl hp ha hf
  | Plus a b | Minus a b | Times a b | LessThan a b | GreaterThan a b | LessEquals a b
  | GreaterEquals a b | Equals a b | Implies a b | Assume a b =>
    intro hp ha hf
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, Bool.or_eq_true] at hf
    rcases hf with hf | hf
    · exact ih _ (by subst hn; simp; omega) a rfl hp.1 ha.1 hf
    · exact ih _ (by subst hn; simp; omega) b rfl hp.2 ha.2 hf
  | IfExpr a b c =>
    intro hp ha hf
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, Bool.or_eq_true] at hf
    rcases hf with hf | hf | hf
    · exact ih _ (by subst hn; simp; omega) a rfl hp.1.1 ha.1.1 hf
    · exact ih _ (by subst hn; simp; omega) b rfl hp.1.2 ha.1.2 hf
    · exact ih _ (by subst hn; simp; omega) c rfl hp.2 ha.2 hf
  | FunctionInvocation f tps args =>
    intro hp ha hf
    simp only [pureIn] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, fv_tyNoRefs z tps ha.1, Bool.false_or] at hf
    obtain ⟨a, hm, hfa⟩ := occurs_free_exprs_mem hf
    exact ih _ (by subst hn; have := List.sizeOf_lt_of_mem hm; simp; omega) a rfl
      (pureIns_mem hp hm) (argsNoRefs_mem ha.2 hm) hfa
  | And es | Or es =>
    intro hp ha hf
    simp only [pureIn] at hp
    simp only [argsNoRef] at ha
    simp only [occurs_free] at hf
    obtain ⟨a, hm, hfa⟩ := occurs_free_exprs_mem hf
    exact ih _ (by subst hn; have := List.sizeOf_lt_of_mem hm; simp; omega) a rfl
      (pureIns_mem hp hm) (argsNoRefs_mem ha hm) hfa
  | TupleSelect a _ | ADTSelector a _ | IsConstructor a _ =>
    intro hp ha hf
    simp only [pureIn] at hp; simp only [argsNoRef] at ha; simp only [occurs_free] at hf
    exact ih _ (by subst hn; simp; omega) a rfl hp ha hf
  | IntegerLiteral _ | BooleanLiteral _ => intro _ _ hf; simp [occurs_free] at hf
  | _ => intro hp; simp [pureIn] at hp

/-- The variables of a type of `closedIn n xs` are of `xs`. -/
theorem fv_closedIn {z : Id} : ∀ (n : Nat) (xs : List Id) (T : Ty), closedIn n xs T = true →
    occurs_free_type z T = true → z ∈ xs
  | 0, _, _, h, _ => by simp [closedIn] at h
  | n + 1, xs, T, h, hf => by
    have hl : ∀ ts : List Ty, ts.all (closedIn n xs) = true → occurs_free_types z ts = true →
        z ∈ xs := fun ts ha hf => by
      obtain ⟨t, ht, hft⟩ := (occurs_free_types_iff ts).1 hf
      exact fv_closedIn n xs t (List.all_eq_true.1 ha t ht) hft
    cases T with
    | RefinementType y B p =>
      simp only [closedIn, Bool.and_eq_true] at h
      simp only [occurs_free_type, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hf
      rcases hf with hf | ⟨hne, hf⟩
      · exact fv_closedIn n xs B h.2 hf
      · have := fv_pureIn p h.1.1 h.1.2 hf
        simpa [hne] using this
    | FunctionType Ts U =>
      simp only [closedIn, Bool.and_eq_true] at h
      simp only [occurs_free_type, Bool.or_eq_true] at hf
      rcases hf with hf | hf
      · exact hl Ts h.1 hf
      · exact fv_closedIn n xs U h.2 hf
    | PiType ps U =>
      cases ps with
      | nil =>
        simp only [closedIn] at h
        simp only [occurs_free_type, occurs_free_params, Bool.false_or, param_ids, mem_id,
          Bool.not_false, Bool.true_and] at hf
        exact fv_closedIn n xs U h hf
      | cons q ps =>
        obtain ⟨x, T⟩ := q
        simp only [closedIn, Bool.and_eq_true] at h
        have hr := fv_closedIn n (x :: xs) _ h.2 (z := z)
        simp only [occurs_free_type, occurs_free_params, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not, param_ids, mem_id] at hf hr
        rcases hf with (hf | ⟨hne, hf⟩) | ⟨hm, hf⟩
        · exact fv_closedIn n xs T h.1 hf
        · simpa [hne] using hr (.inl hf)
        · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hm
          simpa [hm.1] using hr (.inr ⟨hm.2, hf⟩)
    | TupleType Ts =>
      simp only [closedIn] at h; simp only [occurs_free_type] at hf; exact hl Ts h hf
    | ADTType s Ts =>
      simp only [closedIn] at h; simp only [occurs_free_type] at hf; exact hl Ts h hf
    | SetType A | BagType A =>
      simp only [closedIn] at h; simp only [occurs_free_type] at hf
      exact fv_closedIn n xs A h hf
    | MapType K V =>
      simp only [closedIn, Bool.and_eq_true] at h
      simp only [occurs_free_type, Bool.or_eq_true] at hf
      rcases hf with hf | hf
      · exact fv_closedIn n xs K h.1 hf
      · exact fv_closedIn n xs V h.2 hf
    | SigmaType _ _ => simp [closedIn] at h
    | _ => simp [occurs_free_type] at hf

/-- Typings at a type of `closedIn n []` are equivalent questions in all environments of the
same types. -/
theorem sq_has_type_closed {P : Program} {n : Nat} {T : Ty} (hT : closedIn n [] T = true)
    {tys : List TypeBinding} {E E' : List Binding} {v : Value} :
    QEquiv.SQ (.has_type P (.Env tys E) v T) (.has_type P (.Env tys E') v T) := by
  obtain ⟨ps, h, -⟩ := Equivalent.refl_type (Equivalent.TEq.self tys) Equivalent.Diag.nil T
  refine .inr (.step (.has_type (Equivalent.eqv_refl v) ⟨tys, tys, E, E', [], rfl, rfl, ps, h, ?_⟩))
  intro x y qs _ hm
  have hx := ((Equivalent.fr_all _).2 T (Nat.lt_succ_self _) [] T ps h x y
    (hm _ (by simp [pair_var] at *; subst_vars; simp))).2.2.1
  exact absurd (fv_closedIn n [] T hT hx) (by simp)

/-- A value of a type whose refinements mention no variable is of it without the variables,
as an oracle that answers equivalent questions alike types it. -/
theorem has_type_closedC {O : Oracle} {P' : Program} (hT : O.TypingWF P') {P : Program}
    {E : List Binding} {v : Value} {T : Ty} {n : Nat} (hc : closedIn n [] T = true)
    (ht : O.has_type P (.Env [] E) v T = true) : O.has_type P (.Env [] []) v T = true := by
  have := hT.respecting _ _ (sq_has_type_closed (P := P) (v := v) (tys := []) (E := E) (E' := []) hc)
  simp only [Oracle.answer] at this
  rw [← this]; exact ht

end Inox.Joined
