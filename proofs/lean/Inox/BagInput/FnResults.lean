/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.InterpCalls
public import Inox.Lowered.TypingOf
public import Inox.Joined.LamHasType
public import Inox.Joined.HasTypeTcv
public import Inox.ResolvedTyping
public import Inox.CheckEquiv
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
# The calls of interpretations whose results hold functions

`InputRead.CallsTyped` asks, under total functions, that the function values that a solution holds or
gives have results of the types of their results at all arguments that their closures take, refinements
included (`ResultsTyped`). `callsTyped_of_foResults` gives it where the results of the interpretations hold
no functions. Where they hold some, these function values are typed, at their types in the environments
where `Reached` finds them, and so have results of their types where:

* the type of their results, resolved, is total and without refinements (`totalTy`): their closures, which
  `has_type` makes type-checked ones (`tcv_of_true`), have results of the erased type of the results at all
  arguments of the erased types of their parameters (`resAll_tcv`), and so of the type itself (`typed_of_tcv`);
* or the types of their parameters, resolved, are so: the arguments that the closures take are then of the
  types of the parameters, at which `has_type` gives the results the type of the results (`function_has_type_apply`).

The same is asked of all the types that the results reach, as parts of values and results of functions,
resolved in their environments (`TysClosed`): `callsTyped_of_closed`. The check decides this on a finite list
of types, at the type arguments of the interpretations (`closedTysB`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-! ## Parts of typed values are typed -/

/-- The values that the parts of typed values give are typed: of their type in their environment, or sets
whose elements are, which the subsets of typed sets are. -/
def TypedPart (O : Oracle) (P : Program) (E : Env) (T : Ty) (v : Value) : Prop :=
  O.has_type P E v T = true ∨
    ∃ U b xs, T = .SetType U ∧ v = .SetV b xs ∧ ∀ x ∈ xs, O.has_type P E x U = true

/-- The components of dependent tuples are those of the parameters of their types, and of the last type. -/
theorem paramsTyped_of_sigma {O : Oracle} {P : Program} {U : Ty} :
    ∀ {E : Env} {vs : List Value} {ps : List Param}, SigmaTyped O P E vs ps U →
      ParamsTyped O P E vs (ps ++ [.Param "" U])
  | _, [v], [], h => by simpa [ParamsTyped, SigmaTyped] using h
  | _, [], [], h => by simp [SigmaTyped] at h
  | _, _ :: _ :: _, [], h => by simp [SigmaTyped] at h
  | _, [], .Param _ _ :: _, h => by simp [SigmaTyped] at h
  | _, _ :: _, .Param _ _ :: _, h => by
    simp only [SigmaTyped] at h
    rw [List.cons_append]
    exact ⟨h.1, paramsTyped_of_sigma h.2⟩

/-- The value of a parameter that typed values of the parameters give is typed. -/
theorem paramPart_typed {O : Oracle} {P : Program} :
    ∀ {E : Env} {ps : List Param} {vs : List Value} {E' : Env} {T' : Ty} {v' : Value},
      ParamPart E ps vs E' T' v' → ParamsTyped O P E vs ps → O.has_type P E' v' T' = true
  | _, _, _, _, _, _, .head, h => h.1
  | _, _, _, _, _, _, .tail hp, h => paramPart_typed hp h.2

/-- The value of a parameter is in an environment of the same types, at the type of one of the parameters. -/
theorem paramPart_ty : ∀ {E : Env} {ps : List Param} {vs : List Value} {E' : Env} {T' : Ty} {v' : Value},
    ParamPart E ps vs E' T' v' → env_types E' = env_types E ∧ T' ∈ param_types ps
  | _, _, _, _, _, _, .head => ⟨rfl, by simp [param_types]⟩
  | .Env _ _, _, _, _, _, _, .tail hp => by
    obtain ⟨h1, h2⟩ := paramPart_ty hp
    exact ⟨by simpa [env_bind, env_types] using h1, by simp [param_types, h2]⟩

section
variable {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
include hO hTW

/-- **The parts of typed values are typed.** -/
theorem typedPart_part {P : Program} {E E' : Env} {T T' : Ty} {v v' : Value} (h : TypedPart O P E T v)
    (hp : Part (fun _ _ vs => vs) (pCs P) (pSs P) E T v E' T' v') : TypedPart O P E' T' v' := by
  obtain ⟨fs, cs, ss, is, fe, ft⟩ := P
  cases hp with
  | base =>
    rcases h with h | ⟨_, _, _, he, -⟩
    · exact .inl ((has_type_ref hO hTW).1 h).1
    · cases he
  | tuple hT hv =>
    rcases h with h | ⟨_, _, _, he, -⟩
    · obtain ⟨vs, he, hf⟩ := (has_type_tuple hO hTW).1 h
      cases he
      obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hv
      obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hT
      have := hf.get h1 h2
      simp only [List.get_eq_getElem, e1, e2] at this
      exact .inl this
    · cases he
  | sigma hs =>
    rcases h with h | ⟨_, _, _, he, -⟩
    · obtain ⟨vs, he, hf⟩ := (has_type_sigma hO hTW).1 h
      cases he
      exact .inl (paramPart_typed hs (paramsTyped_of_sigma hf))
    · cases he
  | elem hx =>
    rcases h with h | ⟨_, _, _, he, hv, hxs⟩
    · obtain ⟨b, xs, he, -, hxs, -⟩ := (has_type_set hO hTW).1 h
      cases he
      exact .inl (hxs _ hx)
    · cases he; cases hv
      exact .inl (hxs _ hx)
  | subset hs =>
    rcases h with h | ⟨_, _, _, he, hv, hxs⟩
    · obtain ⟨b, xs, he, -, hxs, -⟩ := (has_type_set hO hTW).1 h
      cases he
      exact .inr ⟨_, _, _, rfl, rfl, fun y hy => hxs _ (hs.subset hy)⟩
    · cases he; cases hv
      exact .inr ⟨_, _, _, rfl, rfl, fun y hy => hxs _ (hs.subset hy)⟩
  | bagElem hx =>
    rcases h with h | ⟨_, _, _, he, -⟩
    · obtain ⟨b, xs, he, -, hxs, -⟩ := (has_type_bag hO hTW).1 h
      cases he
      exact .inl (hxs _ _ hx).2
    · cases he
  | key hx =>
    rcases h with h | ⟨_, _, _, he, -⟩
    · obtain ⟨_, _, _, _, he, -, -, -, hxs, -⟩ := (has_type_map hO hTW).1 h
      cases he
      exact .inl (hxs _ _ hx).1
    · cases he
  | value hx =>
    rcases h with h | ⟨_, _, _, he, -⟩
    · obtain ⟨_, _, _, _, he, -, -, -, hxs, -⟩ := (has_type_map hO hTW).1 h
      cases he
      exact .inl (hxs _ _ hx).2
    · cases he
  | default =>
    rcases h with h | ⟨_, _, _, he, -⟩
    · obtain ⟨_, _, _, _, he, -, -, hd, -, -⟩ := (has_type_map hO hTW).1 h
      cases he
      exact .inl hd
    · cases he
  | field hc hs hpp =>
    rcases h with h | ⟨_, _, _, he, -⟩
    · obtain ⟨c', tps', vs', c0', fields', s0', tparams', inv', eq', he, hc', hs', -, hpt, -⟩ :=
        (has_type_adt hO hTW).1 h
      cases he
      have e1 : Result.Ok _ = Result.Ok _ := hc.symm.trans hc'
      have e2 : Result.Ok _ = Result.Ok _ := hs.symm.trans hs'
      cases e1
      cases e2
      exact .inl (paramPart_typed hpp hpt)
    · cases he
  | param hl =>
    rcases h with h | ⟨_, _, _, he, -⟩
    · exact .inl ((has_type_tparam_bound hO hTW hl).1 h)
    · cases he

omit hO in
/-- Typed values are typed in the environments that agree on the free variables of their types. -/
theorem typedPart_agree {P : Program} {tys : List TypeBinding} {vs vs' : List Binding} {T : Ty} {v : Value}
    (h : TypedPart O P (.Env tys vs) T v) (hl : ∀ z ∈ fvT T, lookup_var vs' z = lookup_var vs z) :
    TypedPart O P (.Env tys vs') T v := by
  rcases h with h | ⟨U, b, xs, rfl, rfl, hxs⟩
  · exact .inl (by rw [has_type_fvT_agree hTW hl]; exact h)
  · refine .inr ⟨U, b, xs, rfl, rfl, fun x hx => ?_⟩
    rw [has_type_fvT_agree hTW fun z hz => hl z (by simpa [fvT] using hz)]
    exact hxs x hx

end

/-! ## The resolved types of parts -/

theorem resolveA_eq_map (tys : List TypeBinding) : ∀ ts : List Ty, resolveA tys ts = ts.map (resolveT tys)
  | [] => by rw [resolveA, List.map_nil]
  | t :: ts => by rw [resolveA, resolveA_eq_map tys ts, List.map_cons]

theorem param_types_resolveP (tys : List TypeBinding) : ∀ ps : List Param,
    param_types (resolveP tys ps) = resolveA tys (param_types ps)
  | [] => by simp [param_types, resolveP, resolveA]
  | .Param x t :: ps => by
    show param_types (resolveP tys (.Param x t :: ps)) = resolveA tys (t :: param_types ps)
    rw [resolveP, resolveA]
    simp only [param_types]
    rw [param_types_resolveP tys ps]

theorem param_types_append' : ∀ ps qs : List Param, param_types (ps ++ qs) = param_types ps ++ param_types qs
  | [], _ => by simp [param_types]
  | .Param _ _ :: ps, qs => by simp [param_types, param_types_append' ps qs]

theorem lookup_bind_resolve (tys : List TypeBinding) (x : Id) : ∀ (xs : List Id) (args : List Ty),
    (lookup_type (bind_types xs args tys) x = none ∧
      lookup_type (bind_types xs (resolveA tys args) []) x = none) ∨
    ∃ y a, lookup_type (bind_types xs args tys) x = some (.TypeBinding y a tys) ∧
      lookup_type (bind_types xs (resolveA tys args) []) x = some (.TypeBinding y (resolveT tys a) [])
  | [], _ => .inl ⟨rfl, rfl⟩
  | _ :: _, [] => by rw [resolveA]; exact .inl ⟨rfl, rfl⟩
  | z :: xs, a :: args => by
    rw [resolveA]
    simp only [bind_types, lookup_type]
    by_cases h : x = z
    · exact .inr ⟨z, a, by simp [h], by simp [h]⟩
    · simp only [h, dite_false]
      exact lookup_bind_resolve tys x xs args

section Bind
variable (tys : List TypeBinding) (xs : List Id) (args : List Ty)

mutual
/-- A type with its parameters bound to types in an environment resolves as it does with them bound to
the resolved types. -/
theorem resolveT_bind_resolved : ∀ t : Ty, resolveT (bind_types xs args tys) t =
    resolveT (bind_types xs (resolveA tys args) []) t
  | .TypeParameter x => by
    rcases lookup_bind_resolve tys x xs args with ⟨h1, h2⟩ | ⟨y, a, h1, h2⟩
    · rw [Intended.resolveT_tp_none h1, Intended.resolveT_tp_none h2]
    · rw [Intended.resolveT_tp_some h1, Intended.resolveT_tp_some h2, Inox.QEquiv.resolveT_nil]
  | .TupleType ts => by rw [resolveT, resolveT, resolveA_bind_resolved ts]
  | .SetType u => by rw [resolveT, resolveT, resolveT_bind_resolved u]
  | .BagType u => by rw [resolveT, resolveT, resolveT_bind_resolved u]
  | .MapType u w => by rw [resolveT, resolveT, resolveT_bind_resolved u, resolveT_bind_resolved w]
  | .FunctionType ts u => by rw [resolveT, resolveT, resolveA_bind_resolved ts, resolveT_bind_resolved u]
  | .ADTType s ts => by rw [resolveT, resolveT, resolveA_bind_resolved ts]
  | .RefinementType _ u _ => by rw [resolveT, resolveT, resolveT_bind_resolved u]
  | .PiType ps u => by rw [resolveT, resolveT, resolveP_bind_resolved ps, resolveT_bind_resolved u]
  | .SigmaType ps u => by rw [resolveT, resolveT, resolveP_bind_resolved ps, resolveT_bind_resolved u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by unfold resolveT; rfl
theorem resolveA_bind_resolved : ∀ ts : List Ty, resolveA (bind_types xs args tys) ts =
    resolveA (bind_types xs (resolveA tys args) []) ts
  | [] => by rw [resolveA, resolveA]
  | t :: ts => by rw [resolveA, resolveA, resolveT_bind_resolved t, resolveA_bind_resolved ts]
theorem resolveP_bind_resolved : ∀ ps : List Param, resolveP (bind_types xs args tys) ps =
    resolveP (bind_types xs (resolveA tys args) []) ps
  | [] => by rw [resolveP, resolveP]
  | .Param _ t :: ps => by rw [resolveP, resolveP, resolveT_bind_resolved t, resolveP_bind_resolved ps]
end

end Bind

/-! ## Closed lists of types -/

/-- The type of the results of a type of function values. -/
def fnResTy : Ty → Option Ty
  | .FunctionType _ U | .PiType _ U => some U
  | _ => none

/-- A type that is total and has no refinements: values of type-checked closures of it are of it. -/
def totalPlain (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  tyBeq (erase T) T && totalTy cs ss T

/-- Function values of the resolved type `T` have results of the type of their results at all arguments
that their closures take, where they are of `T`: the type of the results is total and without refinements,
or so are the types of the parameters. -/
def resTyped (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => totalPlain cs ss U || Ts.all (totalPlain cs ss)
  | .PiType ps U => totalPlain cs ss U || (param_types ps).all (totalPlain cs ss)
  | _ => true

/-- The resolved types of `G` are closed under the types of the parts of their values and of the results of
their function values, and the function values of these types have results of their types (`resTyped`). -/
structure TysClosed (cs : List Constructor) (ss : List ADTSort) (G : Ty → Prop) : Prop where
  ref : ∀ {x U p}, G (.RefinementType x U p) → G U
  tuple : ∀ {Ts}, G (.TupleType Ts) → ∀ T ∈ Ts, G T
  sigma : ∀ {ps U}, G (.SigmaType ps U) → (∀ T ∈ param_types ps, G T) ∧ G U
  set : ∀ {U}, G (.SetType U) → G U
  bag : ∀ {U}, G (.BagType U) → G U
  map : ∀ {K V}, G (.MapType K V) → G K ∧ G V
  adt : ∀ {s args c c0 fields s0 tparams inv eq}, G (.ADTType s args) →
    lookup_ctor cs c = .Ok (.Constructor c0 s fields) → lookup_sort ss s = .Ok (.Sort s0 tparams inv eq) →
    ∀ F ∈ param_types fields, G (resolveT (bind_types tparams args []) F)
  fn : ∀ {Ts U}, G (.FunctionType Ts U) → G U
  pi : ∀ {ps U}, G (.PiType ps U) → G U
  res : ∀ {T}, G T → resTyped cs ss T = true

/-- The resolved types of the parts of the values of a type of `G` are of `G`. -/
theorem TysClosed.part {cs : List Constructor} {ss : List ADTSort} {G : Ty → Prop} (hG : TysClosed cs ss G)
    {E E' : Env} {T T' : Ty} {v v' : Value} (hT : G (resolveT (env_types E) T))
    (hp : Part (fun _ _ vs => vs) cs ss E T v E' T' v') : G (resolveT (env_types E') T') := by
  cases hp with
  | base => rw [resolveT] at hT; exact hG.ref hT
  | tuple hT' _ =>
    rw [resolveT, resolveA_eq_map] at hT
    exact hG.tuple hT _ (List.mem_map_of_mem (List.mem_of_getElem? hT'))
  | sigma hs =>
    rw [resolveT] at hT
    obtain ⟨he, hm⟩ := paramPart_ty hs
    rw [he]
    simp only [param_types_append', List.mem_append] at hm
    rcases hm with hm | hm
    · exact (hG.sigma hT).1 _ (by
        rw [param_types_resolveP, resolveA_eq_map]; exact List.mem_map_of_mem hm)
    · simp only [param_types, List.mem_singleton] at hm
      subst hm
      exact (hG.sigma hT).2
  | elem _ | bagElem _ => rw [resolveT] at hT; first | exact hG.set hT | exact hG.bag hT
  | subset _ => exact hT
  | key _ => rw [resolveT] at hT; exact (hG.map hT).1
  | value _ | default => rw [resolveT] at hT; exact (hG.map hT).2
  | field hc hs hpp =>
    rw [resolveT] at hT
    obtain ⟨he, hm⟩ := paramPart_ty hpp
    rw [he]
    simp only [env_types]
    rw [resolveT_bind_resolved]
    exact hG.adt hT hc hs _ hm
  | param hl =>
    rw [Intended.resolveT_tp_some hl] at hT
    exact hT

/-! ## Results of typed function values -/

/-- The types of function values. -/
def IsFnTy (T : Ty) : Prop := (∃ As B, T = .FunctionType As B) ∨ ∃ ps B, T = .PiType ps B

/-- The parts of the values of types of function values are of types of function values: there are none. -/
theorem fnTy_parts (P : Program) : PartTypes P IsFnTy where
  bv h := by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  fp h := by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  prop h := by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  tuple h := by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  set h := by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  bag h := by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  bagEq h := by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  map h := by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  adt h := by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  adtEq h := by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem resultTy_env {E E' : Env} {T U : Ty} {xs : List Value} (h : resultTy E T xs = some (E', U)) :
    env_types E' = env_types E ∧ fnResTy T = some U := by
  obtain ⟨tys, vars⟩ := E
  cases T <;> simp only [resultTy, reduceCtorEq] at h
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       exact ⟨rfl, rfl⟩)
    | (split at h
       · simp only [Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, rfl⟩ := h
         exact ⟨rfl, rfl⟩
       · cases h)

theorem fnResTy_some {T U : Ty} (h : fnResTy T = some U) :
    (∃ Ts, T = .FunctionType Ts U) ∨ ∃ ps, T = .PiType ps U := by
  cases T <;> simp only [fnResTy, reduceCtorEq, Option.some.injEq] at h
  all_goals subst h
  all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩

section
variable {O : Oracle} {P : Program} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- A value of a type-checked closure of a resolved type that is total and without refinements is of the type
in every environment that resolves to it. -/
theorem typed_of_tcv_resolved {tys : List TypeBinding} {vars : List Binding} {T : Ty} {v : Value}
    (hT : totalPlain (pCs P) (pSs P) (resolveT tys T) = true) (h : TCV O P (resolveT tys T) v) :
    O.has_type P (.Env tys vars) v T = true := by
  simp only [totalPlain, Bool.and_eq_true] at hT
  replace hT := And.intro (tyBeq_eq _ _ hT.1) hT.2
  have hR := Intended.soundRest_resolve_eq hO.toSoundRest
  rw [hTW.toAnswered.has_type_resolved hO (t := T) (by rw [hR]; exact hT.1) P vars vars v, hR]
  exact hTW.detC _ _ (typed_of_tcv hO hTW _ (.inr hT.2) hT.1 vars h)

/-- Arguments of type-checked closures of resolved types that are total and without refinements are of the
types. -/
theorem have_types_of_tcv {tys : List TypeBinding} {vars : List Binding} :
    ∀ {Ts : List Ty} {xs : List Value}, (resolveA tys Ts).all (totalPlain (pCs P) (pSs P)) = true →
      TCVL O P (erase_all (resolveA tys Ts)) xs →
      List.Forall₂ (fun x t => O.has_type P (.Env tys vars) x t = true) xs Ts
  | [], _, _, h => by rw [resolveA] at h; cases h; exact .nil
  | t :: Ts, _, hT, h => by
    rw [resolveA] at hT h
    simp only [List.all_cons, Bool.and_eq_true] at hT
    cases h with
    | cons h1 h2 =>
      have he : erase (resolveT tys t) = resolveT tys t := by
        have := hT.1; simp only [totalPlain, Bool.and_eq_true] at this; exact tyBeq_eq _ _ this.1
      rw [he] at h1
      exact .cons (typed_of_tcv_resolved hO hTW hT.1 h1) (have_types_of_tcv hT.2 h2)

/-- Arguments of type-checked closures of the resolved types of parameters that are total and without
refinements are of the types of the parameters. -/
theorem paramsTyped_of_tcvl {tys : List TypeBinding} :
    ∀ {ps : List Param} {vars : List Binding} {xs : List Value},
      (resolveA tys (param_types ps)).all (totalPlain (pCs P) (pSs P)) = true →
      TCVL O P (erase_all (resolveA tys (param_types ps))) xs →
      ParamsTyped O P (.Env tys vars) xs ps
  | [], _, _, _, h => by simp only [param_types] at h; rw [resolveA] at h; cases h; trivial
  | .Param y t :: ps, vars, _, hT, h => by
    simp only [param_types] at hT h
    rw [resolveA] at hT h
    simp only [List.all_cons, Bool.and_eq_true] at hT
    cases h with
    | cons h1 h2 =>
      have he : erase (resolveT tys t) = resolveT tys t := by
        have := hT.1; simp only [totalPlain, Bool.and_eq_true] at this; exact tyBeq_eq _ _ this.1
      rw [he] at h1
      exact ⟨typed_of_tcv_resolved hO hTW hT.1 h1, paramsTyped_of_tcvl (vars := .Binding y _ :: vars) hT.2 h2⟩

/-- **The results of typed function values of types of `resTyped` are typed**: at all arguments that their
closures take, the results of a function value of its type in an environment are of the type of the results,
where its resolved type is of `resTyped`. -/
theorem result_typed {E E' : Env} {T U : Ty} {v r : Value} {xs : List Value} {n : Int}
    (hv : O.has_type P E v T = true) (hok : resTyped (pCs P) (pSs P) (resolveT (env_types E) T) = true)
    (hT : resultTy E T xs = some (E', U)) (hx : ArgsOfClo O P v xs) (ha : apply O P true n v xs = .Ok r) :
    O.has_type P E' r U = true := by
  have hA := hTW.toAnswered
  have hRA := Intended.soundRest_resolve_all_eq hO.toSoundRest
  have hRP := Intended.soundRest_resolve_params_eq hO.toSoundRest
  obtain ⟨tys, vars⟩ := E
  simp only [env_types] at hok
  rcases fnResTy_some (resultTy_env hT).2 with ⟨Ts, rfl⟩ | ⟨qs, rfl⟩
  · have htcv : TCV O P (erase (resolveT tys (.FunctionType Ts U))) v :=
      tcv_of_true hO hA (fnTy_parts P) (by rw [resolveT]; exact .inl ⟨_, _, rfl⟩) hv
    simp only [resultTy, Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, -⟩ := hT
    obtain ⟨ps, body, cenv, rfl, hpe, hft, -⟩ := (has_type_fn hO hA).1 hv
    obtain ⟨ps', b', e', he, hxs⟩ := hx
    cases he
    rw [hpe, hRA] at hxs
    rw [resolveT] at hok htcv
    simp only [resTyped, Bool.or_eq_true] at hok
    rcases hok with hU | hTs
    · simp only [erase] at htcv
      have hr := resAll_tcv hO htcv hxs O.answer hA.consistentC n r (by rw [apply_with_answer_eq]; exact ha)
      have he : erase (resolveT tys U) = resolveT tys U := by
        have := hU; simp only [totalPlain, Bool.and_eq_true] at this; exact tyBeq_eq _ _ this.1
      rw [he] at hr
      exact typed_of_tcv_resolved hO hTW hU hr
    · exact function_has_type_apply hO hA hft ha ((have_types_iff hO hA).2 (have_types_of_tcv hO hTW hTs hxs))
  · have htcv : TCV O P (erase (resolveT tys (.PiType qs U))) v :=
      tcv_of_true hO hA (fnTy_parts P) (by rw [resolveT]; exact .inl ⟨_, _, rfl⟩) hv
    simp only [resultTy] at hT
    split at hT
    · next bs hbs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hT
      obtain ⟨rfl, -⟩ := hT
      obtain ⟨ps, body, cenv, rfl, hpe, hpt, -⟩ := (has_type_pi hO hA).1 hv
      obtain ⟨ps', b', e', he, hxs⟩ := hx
      cases he
      rw [hpe, hRP, ← Intended.erase_resolveA_param_types] at hxs
      rw [resolveT] at hok htcv
      simp only [resTyped, Bool.or_eq_true] at hok
      rcases hok with hU | hTs
      · simp only [erase] at htcv
        rw [← Intended.erase_resolveA_param_types] at htcv
        have hr := resAll_tcv hO htcv hxs O.answer hA.consistentC n r (by rw [apply_with_answer_eq]; exact ha)
        have he : erase (resolveT tys U) = resolveT tys U := by
          have := hU; simp only [totalPlain, Bool.and_eq_true] at this; exact tyBeq_eq _ _ this.1
        rw [he] at hr
        exact typed_of_tcv_resolved hO hTW hU hr
      · rw [param_types_resolveP] at hTs
        exact pi_has_type_apply hO hA hpt hbs ha (paramsTyped_of_tcvl hO hTW hTs hxs)
    · cases hT

end

/-! ## `CallsTyped` over closed lists of types -/

/-- **`CallsTyped` of no variables, where the results of the interpretations hold no functions or are of
closed types**: under total functions, each interpretation of the input is of a type of function values, and at
all arguments as closures check them, its results are of the type of its results, refinements included, and
hold no functions or are of a type of `G`, whose resolved types are closed under the types of the parts of
values and of the results of function values, at which function values have results of their types
(`TysClosed`). Then the function values that `CallsTyped` speaks of are the interpretations themselves, values
that hold no functions, and typed values of types of `G`, which `result_typed` gives typed results. -/
theorem callsTyped_of_closed {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {G : Ty → Prop} (hG : TysClosed R.ctors R.sorts G)
    (h : R.total = true → ∀ T v, R.InterpOf T v →
      ((∃ Ts U, T = .FunctionType Ts U) ∨ ∃ ps U, T = .PiType ps U) ∧
      ∀ xs n r, ArgsOfClo O R.program v xs → apply O R.program true n v xs = .Ok r →
        ResultAt O R T xs r ∧ (contains_function r = false ∨ ∃ U, fnResTy T = some U ∧ G U))
    (bs : List Binding) : R.CallsTyped O 0 bs := by
  intro htot
  have hA := hTW.toAnswered
  have key : ∀ E T v, Reached O R.program (R.Given 0 bs) E T v →
      (∃ vs, E = .Env [] vs ∧ (∀ z ∈ fvT T, lookup_var vs z = lookup_var [] z) ∧ R.InterpOf T v) ∨
        (TypedPart O R.program E T v ∧ G (resolveT (env_types E) T)) ∨ contains_function v = false := by
    intro E T v hr
    induction hr with
    | base h =>
      cases h with
      | code h => exact .inl ⟨[], rfl, fun _ _ => rfl, h⟩
      | var hx => simp at hx
    | agree _ hl ih =>
      rcases ih with ⟨vs, he, hag, hi⟩ | ⟨ht, hg⟩ | hc
      · cases he
        exact .inl ⟨_, rfl, fun z hz => (hl z hz).trans (hag z hz), hi⟩
      · exact .inr (.inl ⟨typedPart_agree hA ht hl, hg⟩)
      · exact .inr (.inr hc)
    | @part E0 E1 T1 T2 v1 v2 _ hp ih =>
      rcases ih with ⟨vs, -, -, hi⟩ | ⟨ht, hg⟩ | hc
      · exfalso
        have hs := (h htot _ _ hi).1
        obtain ⟨f, tparams, T0, tps, ps, pts, r, b, -, -, -, -, hv⟩ := hi
        obtain ⟨a, b', e, rfl⟩ : ∃ a b' e, v1 = Value.ClosureV a b' e := by
          rw [hv]; exact ⟨_, _, _, rfl⟩
        rcases hs with ⟨Ts, U, rfl⟩ | ⟨qs, U, rfl⟩ <;> cases hp
      · exact .inr (.inl ⟨typedPart_part hO hA ht hp, hG.part hg hp⟩)
      · exact .inr (.inr (part_noFun hp hc))
    | @result E0 E1 T0 U0 v0 r0 xs0 n0 _ hT hx ha ih =>
      obtain ⟨he, hU⟩ := resultTy_env hT
      rcases ih with ⟨vs, rfl, hag, hi⟩ | ⟨ht, hg⟩ | hc
      · obtain ⟨hRA, hcf | ⟨U', hU', hGU⟩⟩ := (h htot _ _ hi).2 _ _ _ hx ha
        · exact .inr (.inr hcf)
        · rw [hU] at hU'
          cases hU'
          refine .inr (.inl ⟨.inl (resultAt_agree hA hag hT hRA), ?_⟩)
          rw [he]
          simpa only [env_types, Inox.QEquiv.resolveT_nil] using hGU
      · rcases ht with ht | ⟨_, _, _, -, rfl, -⟩
        · refine .inr (.inl ⟨.inl (result_typed hO hTW ht (hG.res hg) hT hx ha), ?_⟩)
          rw [he]
          rcases fnResTy_some hU with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rw [resolveT] at hg
          · exact hG.fn hg
          · exact hG.pi hg
        · exfalso
          obtain ⟨ps, b, e, he, -⟩ := hx
          cases he
      · exfalso
        obtain ⟨ps, b, e, rfl, -⟩ := hx
        simp [contains_function] at hc
  intro E T v hr xs n r E' U hTU hx ha
  rcases key E T v hr with ⟨vs, rfl, hag, hi⟩ | ⟨ht, hg⟩ | hc
  · exact resultAt_agree hA hag hTU ((h htot _ _ hi).2 _ _ _ hx ha).1
  · rcases ht with ht | ⟨_, _, _, -, rfl, -⟩
    · exact result_typed hO hTW ht (hG.res hg) hTU hx ha
    · exfalso
      obtain ⟨ps, b, e, he, -⟩ := hx
      cases he
  · exfalso
    obtain ⟨ps, b, e, rfl, -⟩ := hx
    simp [contains_function] at hc

/-! ## Deciding closed lists of types -/

/-- The type `T` is one of `L`, as `tyBeq` compares types. -/
def memTy (T : Ty) (L : List Ty) : Bool := L.any (tyBeq T)

theorem memTy_mem {T : Ty} {L : List Ty} (h : memTy T L = true) : T ∈ L := by
  obtain ⟨U, hU, he⟩ := List.any_eq_true.mp h
  rwa [tyBeq_eq _ _ he]

/-- The resolved types of the parts of the values of the resolved type `T`, and of the results of its function
values, that `TysClosed` asks for. -/
def nextTys (cs : List Constructor) (ss : List ADTSort) : Ty → List Ty
  | .RefinementType _ U _ => [U]
  | .TupleType Ts => Ts
  | .SigmaType ps U => param_types ps ++ [U]
  | .SetType U | .BagType U => [U]
  | .MapType K V => [K, V]
  | .ADTType s args => cs.flatMap fun
    | .Constructor _ s' fields => if s' = s then
        (match lookup_sort ss s with
          | .Ok (.Sort _ tparams _ _) => (param_types fields).map (resolveT (bind_types tparams args []))
          | _ => [])
      else []
  | .FunctionType _ U | .PiType _ U => [U]
  | _ => []

/-- The types of `L` are of `resTyped`, and `L` holds the types that `nextTys` gives of them. -/
def closedTysB (cs : List Constructor) (ss : List ADTSort) (L : List Ty) : Bool :=
  L.all fun T => resTyped cs ss T && (nextTys cs ss T).all fun U => memTy U L

/-- The types that the types `w` reach by `nextTys`, added to `L`, in `k` steps. -/
def closeTys (cs : List Constructor) (ss : List ADTSort) : Nat → List Ty → List Ty → List Ty
  | 0, _, L | _ + 1, [], L => L
  | k + 1, T :: w, L => if memTy T L then closeTys cs ss k w L else closeTys cs ss k (nextTys cs ss T ++ w) (T :: L)

/-- `closedTysB` gives `TysClosed`. -/
theorem closedTysB_sound {cs : List Constructor} {ss : List ADTSort} {L : List Ty}
    (h : closedTysB cs ss L = true) : TysClosed cs ss (· ∈ L) := by
  simp only [closedTysB, List.all_eq_true, Bool.and_eq_true] at h
  have nx : ∀ {T}, T ∈ L → ∀ U ∈ nextTys cs ss T, U ∈ L := fun hT U hU => memTy_mem ((h _ hT).2 U hU)
  refine ⟨fun hT => nx hT _ (by simp [nextTys]), fun hT U hU => nx hT _ (by simpa [nextTys] using hU),
    fun hT => ⟨fun U hU => nx hT _ (by simp [nextTys, hU]), nx hT _ (by simp [nextTys])⟩,
    fun hT => nx hT _ (by simp [nextTys]), fun hT => nx hT _ (by simp [nextTys]),
    fun hT => ⟨nx hT _ (by simp [nextTys]), nx hT _ (by simp [nextTys])⟩, ?_,
    fun hT => nx hT _ (by simp [nextTys]), fun hT => nx hT _ (by simp [nextTys]), fun hT => (h _ hT).1⟩
  intro s args c c0 fields s0 tparams inv eq hT hc hs F hF
  refine nx hT _ ?_
  obtain ⟨hm, -⟩ := Inox.Simplified.lookup_ctor_mem hc
  simp only [nextTys, List.mem_flatMap]
  refine ⟨_, hm, ?_⟩
  simp only [hs, ite_true, List.mem_map]
  exact ⟨F, hF, rfl⟩

end Inox.Joined
