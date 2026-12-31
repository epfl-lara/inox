/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FreeVars
public import Inox.Joined.PartOf
public import Inox.Joined.Read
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
# Function values outside of their domains

Where functions are total, the solver assumes that the result of each application of a function value
is of the type of its result, refinements included, without a condition on the arguments: the
front-end checks each call of the input against the contracts of the parameters on its own.
`InputRead.CallsTyped` says this of the function values of a solution, once for the interpretations of
the uninterpreted functions and for the values of the variables, and of the function values that these
hold or give (`Reached`). It is a hypothesis of the soundness theorem of its own, which a solution of
the input (`InputSolution`) doesn't have to meet.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

/-- The type of the results of a function value of a type at the arguments `xs`, with the environment of
it: that of the type, where the parameters of a dependent type are bound to the arguments. -/
def resultTy : Env → Ty → List Value → Option (Env × Ty)
  | E, .FunctionType _ U, _ => some (E, U)
  | .Env tys vars, .PiType ps U, xs => match bind_all (param_ids ps) xs with
    | .Ok bs => some (.Env tys (append_env bs vars), U)
    | _ => none
  | _, _, _ => none

/-- The values `xs` are arguments of the function value `v`: of the types that it gives its parameters,
without their refinements. -/
def ArgsOfClo (O : Oracle) (P : Program) (v : Value) (xs : List Value) : Prop :=
  ∃ ps b e, v = .ClosureV ps b e ∧
    TCVL O P (erase_all (O.resolve_all (env_types e) (param_types ps))) xs

/-- The values at their types, each in an environment, that those of `S` hold or give: the parts of
values, and the results of function values at all arguments, whether the contracts of the parameters
hold of these or not. -/
inductive Reached (O : Oracle) (P : Program) (S : Env → Ty → Value → Prop) : Env → Ty → Value → Prop
  | base {E : Env} {T : Ty} {v : Value} (h : S E T v) : Reached O P S E T v
  | agree {tys : List TypeBinding} {vs vs' : List Binding} {T : Ty} {v : Value}
      (h : Reached O P S (.Env tys vs) T v)
      (hl : ∀ z ∈ fvT T, lookup_var vs' z = lookup_var vs z) : Reached O P S (.Env tys vs') T v
  | part {E E' : Env} {T T' : Ty} {v v' : Value} (h : Reached O P S E T v)
      (hp : Part (fun _ _ vs => vs) (pCs P) (pSs P) E T v E' T' v') : Reached O P S E' T' v'
  | result {E E' : Env} {T U : Ty} {v r : Value} {xs : List Value} {n : Int}
      (h : Reached O P S E T v) (hT : resultTy E T xs = some (E', U)) (hx : ArgsOfClo O P v xs)
      (ha : apply O P true n v xs = .Ok r) : Reached O P S E' U r

/-- The function values that those of `S` hold or give have results of the types of their results,
refinements included, at all arguments where they have results, whether the contracts of the parameters
hold of these or not. -/
def ResultsTyped (O : Oracle) (P : Program) (S : Env → Ty → Value → Prop) : Prop :=
  ∀ E T v, Reached O P S E T v → ∀ xs n r E' U, resultTy E T xs = some (E', U) →
    ArgsOfClo O P v xs → apply O P true n v xs = .Ok r → O.has_type P E' r U = true

theorem Reached.mono {O : Oracle} {P : Program} {S S' : Env → Ty → Value → Prop}
    (hS : ∀ E T v, S E T v → Reached O P S' E T v) {E : Env} {T : Ty} {v : Value} (h : Reached O P S E T v) :
    Reached O P S' E T v := by
  induction h with
  | base h => exact hS _ _ _ h
  | agree _ hl ih => exact .agree ih hl
  | part _ hp ih => exact .part ih hp
  | result _ hT hx ha ih => exact .result ih hT hx ha

theorem ResultsTyped.mono {O : Oracle} {P : Program} {S S' : Env → Ty → Value → Prop}
    (hS : ∀ E T v, S E T v → Reached O P S' E T v) (h : ResultsTyped O P S') : ResultsTyped O P S :=
  fun E T v hr => h E T v (hr.mono hS)

/-- `v` is the interpretation of an uninterpreted function of the type `T`, at the type arguments of the
interpretation. -/
def InputRead.InterpOf (R : InputRead) (T : Ty) (v : Value) : Prop :=
  ∃ f tparams T0 tps ps pts r b, (f, tparams, T0) ∈ R.unintTys ∧
    Interpretation.Interpretation f tps ps pts r b ∈ R.interps ∧ tparams.length = tps.length ∧
    T = tyAt (tparams.zip tps) T0 ∧ v = interpClosure T ps b

/-- The function values that the input `R` applies, at their types: the interpretations of its
uninterpreted functions, and the values that `bs` gives its first `n` variables, whose types mention no
others. -/
inductive InputRead.Given (R : InputRead) (n : Nat) (bs : List Binding) : Env → Ty → Value → Prop
  | code {T : Ty} {v : Value} (h : R.InterpOf T v) : R.Given n bs (.Env [] []) T v
  | var {x : Id} {T : Ty} {v : Value} (hx : (R.vars.take n).lookup x = some T)
      (hf : ∀ z ∈ fvT (R.tyOf x T), z ∈ (R.vars.take n).map Prod.fst)
      (hv : lookup_var bs x = .Ok v) : R.Given n bs (.Env [] bs) (R.tyOf x T) v

/-- Under total functions, as under `--assume-checked`, the function values of the input have results of
the types of their results, refinements included, also at arguments that the contracts of their
parameters exclude, where they have results there. These function values are the interpretations of the
uninterpreted functions, the values that `bs` gives the first `n` variables, and those that these hold,
in tuples, collections and datatypes, or give as results.

Logos assumes this of every application, whose arguments the encoding doesn't guard in that mode. What
justifies it is that the front-end has checked every call of the input against the contracts of the
parameters: no evaluation then applies a function value outside of its domain, so what it does there
changes no evaluation, and a function value that has no result there meets the condition. Nothing here
checks that the front-end did so.

The intended form is weaker: that the applications which the evaluations of the constraints make, where
the values of a solution make them hold, are at arguments that the contracts allow. It is what the
front-end checks, and says nothing of what the function values do at other arguments. To use it, the
applications of the query of Logos have to be related to those of these evaluations, which the link
doesn't do. The two differ where the input compares function values: for `g` and `h` of the type
`(x: {x > 0}) => {y | 0 <= y && y < x}`, the constraints `g != h` and `forall x: {x > 0}. g(x) == h(x)`
have a solution with `g(-1) = 5` and `h(-1) = 6`, whose applications are all inside of the domain, but
none that meets this condition, as no result at `-1` is of the type of the results. -/
def InputRead.CallsTyped (O : Oracle) (R : InputRead) (n : Nat) (bs : List Binding) : Prop :=
  R.total = true → ResultsTyped O R.program (R.Given n bs)

theorem lookup_append_left {bs cs : List Binding} {x : Id} {v : Value}
    (h : lookup_var bs x = .Ok v) : lookup_var (bs ++ cs) x = .Ok v := by
  induction bs with
  | nil => simp [lookup_var] at h
  | cons b bs ih =>
    obtain ⟨y, w⟩ := b
    rw [List.cons_append]
    rw [lookup_var] at h ⊢
    split at h
    · next hy => rw [dite_eq_left hy]; exact h
    · next hy => rw [dite_eq_right hy]; exact ih h

/-- `CallsTyped` of an input is that of the input with more variables, which `cs` gives values. -/
theorem callsTyped_vars {O : Oracle} {R R' : InputRead} {n : Nat} {vs : List Value}
    {bs cs : List Binding}
    (hP : R'.program = R.program) (ht : R'.total = R.total) (hu : R'.unintTys = R.unintTys)
    (hi : R'.interps = R.interps) (hf : R'.funTys = R.funTys)
    (hv : R'.vars.take n = R.vars.take n) (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (h : R.CallsTyped O n bs) : R'.CallsTyped O n (bs ++ cs) := by
  intro htot
  rw [hP]
  have hl : ∀ {z}, z ∈ (R.vars.take n).map Prod.fst → ∃ w, lookup_var bs z = .Ok w := fun {z} hz => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    exact bind_all_mem hbs (List.mem_map_of_mem (List.mem_of_mem_take hp))
  refine ResultsTyped.mono (fun E T v hg => ?_) (h (ht ▸ htot))
  cases hg with
  | code hg =>
    refine .base (.code ?_)
    simpa only [InputRead.InterpOf, hu, hi] using hg
  | @var x T _ hx hfv hxv =>
    have hty : R'.tyOf x T = R.tyOf x T := by simp only [InputRead.tyOf, hf]
    rw [hv] at hx hfv
    rw [hty] at hfv ⊢
    obtain ⟨w, hw⟩ := hl (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hx, rfl⟩)
    have hwv := lookup_append_left (cs := cs) hw
    rw [hxv] at hwv
    cases hwv
    refine .agree (.base (.var hx hfv hw)) fun z hz => ?_
    obtain ⟨u, hu⟩ := hl (hfv z hz)
    rw [hu, lookup_append_left hu]

/-- `InputRead.CallsTyped` of the values `vs` of all variables of the input. -/
def InputRead.CallsChecked (O : Oracle) (R : InputRead) (vs : List Value) : Prop :=
  R.CallsTyped O R.vars.length (R.bindsOf vs)

/-- The interpretations of the uninterpreted functions that the definitions call are function values of
their types, at the type arguments of the interpretation: at arguments of the types of their parameters,
refinements included, their results are of the type of the result, where they have results. Those without
type parameters have interpretations, and the contracts of the functions of the input hold
(`ContractsHold`). -/
def InputRead.InterpsOfTypes (O : Oracle) (R : InputRead) : Prop :=
  R.ContractsHold O ∧
  (∀ f T, (f, [], T) ∈ R.unintTys → ∃ ps pts r b, Interpretation.Interpretation f [] ps pts r b ∈ R.interps) ∧
  ∀ T v, R.InterpOf T v → FunTyped O R T v ∧ O.has_type R.program (.Env [] []) v T = true

/-- Arguments of the types of the parameters of a function value, whatever the refinements, are
arguments of it. -/
theorem argsOfClo_of {O : Oracle} (hO : O.Sound) {R : InputRead} {T : Ty} {v : Value}
    (h : FunTyped O R T v) {xs : List Value} (hx : List.Forall₂ (ArgOf O R) xs (paramTys T)) :
    ArgsOfClo O R.program v xs := by
  have hx := args_tcv hx
  have h := h.2
  split at h
  · obtain ⟨⟨ps, b, e, rfl, he⟩, -⟩ := h
    refine ⟨ps, b, e, rfl, ?_⟩
    rw [he, env_types, Inox.Bridge.resolve_all_empty hO]
    exact hx
  · obtain ⟨⟨ps, b, e, rfl, he⟩, -⟩ := h
    refine ⟨ps, b, e, rfl, ?_⟩
    rw [he, env_types, Inox.Bridge.resolve_params_empty hO, erase_params_types]
    exact hx
  · exact h.elim

/-- Under `CallsTyped`, the interpretations of the uninterpreted functions have results of the types of
the functions at all arguments. -/
theorem resultsRefined_of {O : Oracle} (hO : O.Sound) {R : InputRead} {n : Nat} {bs : List Binding}
    (h : R.CallsTyped O n bs) (htot : R.total = true) {T : Ty} {v : Value} (hv : R.InterpOf T v)
    (ht : FunTyped O R T v) : ResultsRefined O R T v := by
  intro xs hxs m r ha
  have hargs := argsOfClo_of hO ht hxs
  have hr := fun {E' U} (hT : resultTy (.Env [] []) T xs = some (E', U)) =>
    h htot _ _ _ (.base (.code hv)) _ _ _ _ _ hT hargs ha
  cases T <;> simp only [ResultAt]
  · exact hr rfl
  · intro cs hcs
    exact hr (by simp only [resultTy, hcs])

/-- Under `CallsTyped`, interpretations of the types of the functions are as the link reads them
(`InterpsTyped`), where the input says of no function that its results are refined at all arguments. -/
theorem interpsTyped_of {O : Oracle} (hO : O.Sound) {R : InputRead} {n : Nat} {bs : List Binding}
    (hi : R.InterpsOfTypes O) (h : R.CallsTyped O n bs) (hr0 : R.refined = []) : R.InterpsTyped O := by
  refine ⟨hi.1, hi.2.1, fun f tparams T hf tps ps pts r b hb hl => ?_⟩
  have hv : R.InterpOf (tyAt (tparams.zip tps) T) (interpClosure (tyAt (tparams.zip tps) T) ps b) :=
    ⟨f, tparams, T, tps, ps, pts, r, b, hf, hb, hl, rfl, rfl⟩
  obtain ⟨h1, h2⟩ := hi.2.2 _ _ hv
  refine ⟨h1, h2, fun hr => resultsRefined_of hO h ?_ hv h1⟩
  simpa only [InputRead.refinedAt, hr0, List.contains_nil, Bool.or_false] using hr

/-- `CallsTyped` reads the program of an input, its variables and its uninterpreted functions. -/
theorem callsTyped_congr {O : Oracle} {R R' : InputRead} {n : Nat} {bs : List Binding}
    (hP : R'.program = R.program) (ht : R'.total = R.total) (hu : R'.unintTys = R.unintTys)
    (hi : R'.interps = R.interps) (hf : R'.funTys = R.funTys) (hv : R'.vars = R.vars)
    (h : R.CallsTyped O n bs) : R'.CallsTyped O n bs := by
  intro htot
  rw [hP]
  refine ResultsTyped.mono (fun E T v hg => .base ?_) (h (ht ▸ htot))
  cases hg with
  | code hg => exact .code (by simpa only [InputRead.InterpOf, hu, hi] using hg)
  | @var x T _ hx hfv hxv =>
    have hty : R'.tyOf x T = R.tyOf x T := by simp only [InputRead.tyOf, hf]
    rw [hv] at hx hfv
    rw [hty] at hfv ⊢
    exact .var hx hfv hxv

/-- Without variables and uninterpreted functions, `CallsTyped` says nothing. -/
theorem callsTyped_zero {O : Oracle} {R : InputRead} (hu : R.unintTys = []) (bs : List Binding) :
    R.CallsTyped O 0 bs := by
  intro _ E T v h
  exfalso
  induction h with
  | base h =>
    cases h with
    | code h => obtain ⟨_, _, _, _, _, _, _, _, h, -⟩ := h; simp [hu] at h
    | var h => simp at h
  | agree _ _ ih | part _ _ ih | result _ _ _ _ ih => exact ih

end Inox.Joined
