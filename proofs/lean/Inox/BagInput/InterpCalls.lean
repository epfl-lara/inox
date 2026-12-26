/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.MergeTyped
public import Inox.Joined.Domains
public import Inox.LocalTyping
public import Inox.ContainsFunction
public import Inox.Joined.LamTR
public import Inox.Joined.TypedOfTy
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
# The calls of interpretations whose results hold no functions

`InputRead.CallsTyped` asks, under total functions, that the function values of a solution have results
of the types of their results at all arguments, refinements included, and so the function values that
these results hold. Where the interpretations of the uninterpreted functions have results that hold no
functions, at all arguments as closures check them, only the interpretations themselves are applied:

* `callsTyped_of_interps`: `CallsTyped` of no variables, where each interpretation, of a type of function
  values, has results that hold no functions and are of the type of its results;
* `callsTyped_of_foResults`: so of interpretations typed as `InputRead.InterpsTyped` asks, where their
  results are of first-order types (`foResTy`);
* `callsTyped_merges`: so of interpretations that are merges of maps (`MergeTyped.mergesTypedCheck`),
  whose keys and values are of primitive types or type parameters, at any keys and values.

Where the results of an interpretation may hold functions, `CallsTyped` asks of these that they have
results of their types at all arguments, which nothing gives of the functions that its arguments hold, as
the keys of the maps that a merge of maps of functions takes.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

/-! ## Values without functions -/

theorem mem_id_iff' {x : Id} : ∀ {xs : List Id}, mem_id x xs = true ↔ x ∈ xs
  | [] => by simp [mem_id]
  | y :: ys => by simp [mem_id, mem_id_iff']

/-- The values of the parameters hold no functions where these values hold none. -/
theorem paramPart_noFun : ∀ {E : Env} {ps : List Param} {vs : List Value} {E' : Env} {T' : Ty} {v' : Value},
    ParamPart E ps vs E' T' v' → any_contains_function vs = false → contains_function v' = false
  | _, _, _, _, _, _, .head, h => by
    simp only [any_contains_function, Bool.or_eq_false_iff] at h
    exact h.1
  | _, _, _, _, _, _, .tail hp, h => by
    simp only [any_contains_function, Bool.or_eq_false_iff] at h
    exact paramPart_noFun hp h.2

/-- The parts of a value that holds no functions hold none. -/
theorem part_noFun {cs : List Constructor} {ss : List ADTSort} {E E' : Env} {T T' : Ty} {v v' : Value}
    (hp : Part (fun _ _ vs => vs) cs ss E T v E' T' v') (h : contains_function v = false) :
    contains_function v' = false := by
  cases hp with
  | base => exact h
  | param _ => exact h
  | tuple _ hv =>
    simp only [contains_function] at h
    exact any_no_closure_iff.mp h _ (List.mem_of_getElem? hv)
  | sigma hp =>
    simp only [contains_function] at h
    exact paramPart_noFun hp h
  | elem hx =>
    simp only [contains_function] at h
    exact any_no_closure_iff.mp h _ hx
  | subset hs =>
    simp only [contains_function] at h ⊢
    exact any_no_closure_iff.mpr fun x hx => any_no_closure_iff.mp h x (hs.subset hx)
  | bagElem hx =>
    simp only [contains_function] at h
    exact any_no_closure_bag_iff.mp h _ _ hx
  | key hx =>
    simp only [contains_function, Bool.or_eq_false_iff] at h
    exact (any_no_closure_map_iff.mp h.1 _ _ hx).1
  | value hx =>
    simp only [contains_function, Bool.or_eq_false_iff] at h
    exact (any_no_closure_map_iff.mp h.1 _ _ hx).2
  | default =>
    simp only [contains_function, Bool.or_eq_false_iff] at h
    exact h.2
  | field _ _ hp =>
    simp only [contains_function] at h
    exact paramPart_noFun hp h

/-! ## Typings in environments that agree on the free variables of the type -/

theorem lookup_append_env_agree : ∀ {ids : List Id} {vs : List Value} {bs vars vars' : List Binding} {z : Id},
    bind_all ids vs = .Ok bs → (z ∉ ids → lookup_var vars z = lookup_var vars' z) →
      lookup_var (append_env bs vars) z = lookup_var (append_env bs vars') z
  | [], [], _, _, _, _, hb, h => by
    simp only [bind_all, Result.Ok.injEq] at hb
    subst hb
    exact h List.not_mem_nil
  | [], _ :: _, _, _, _, _, hb, _ => by simp [bind_all] at hb
  | _ :: _, [], _, _, _, _, hb, _ => by simp [bind_all] at hb
  | x :: ids, v :: vs, bs, vars, vars', z, hb, h => by
    rw [bind_all] at hb
    split at hb
    · next bs0 hb0 =>
      cases hb
      by_cases hzx : z = x
      · simp only [append_env, lookup_var, hzx, dite_true]
      · simp only [append_env, lookup_var, hzx, dite_false]
        exact lookup_append_env_agree hb0 fun hz => h (by simp [hzx, hz])
    · cases hb
    · cases hb

theorem has_type_fvT_agree {O : Oracle} (hTW : O.Answered) {P : Program} {tys : List TypeBinding}
    {v1 v2 : List Binding} {v : Value} {T : Ty}
    (h : ∀ z ∈ fvT T, lookup_var v1 z = lookup_var v2 z) :
    O.has_type P (.Env tys v1) v T = O.has_type P (.Env tys v2) v T := by
  have := hTW.respecting _ _ (Inox.Local.sq_has_type_agree (P := P) (v := v) (T := T) (tys := tys)
    (v1 := v1) (v2 := v2) fun z hz => h z (fvT_sound T hz))
  simpa only [Oracle.answer] using this

/-- The result of a function value of the type `T` at the arguments `xs` is of the type of its result in
the environment that `resultTy` gives, where the variables of the environment are those of none on the
free variables of `T`. -/
theorem resultAt_agree {O : Oracle} (hTW : O.Answered) {R : InputRead} {vs : List Binding} {T U : Ty}
    {xs : List Value} {r : Value} {E' : Env} (hag : ∀ z ∈ fvT T, lookup_var vs z = lookup_var [] z)
    (hT : resultTy (.Env [] vs) T xs = some (E', U)) (h : ResultAt O R T xs r) :
    O.has_type R.program E' r U = true := by
  match T, hT with
  | .FunctionType Ts U', hT =>
    simp only [resultTy, Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    simp only [ResultAt] at h
    rw [has_type_fvT_agree hTW fun z hz => hag z (by simp [fvT, hz])]
    exact h
  | .PiType ps U', hT =>
    simp only [resultTy] at hT
    split at hT
    · next bs hbs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hT
      obtain ⟨rfl, rfl⟩ := hT
      simp only [ResultAt] at h
      rw [has_type_fvT_agree hTW fun z hz => lookup_append_env_agree hbs fun hn => hag z (by
        simp only [fvT, List.mem_append, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff]
        exact .inr ⟨hz, fun hm => hn (mem_id_iff'.mp hm)⟩)]
      exact h bs hbs
    · cases hT

/-! ## `CallsTyped` of interpretations whose results hold no functions -/

/-- **`CallsTyped` of no variables, where the interpretations have results without functions**: under
total functions, each interpretation of the input is of a type of function values, and at all arguments as
closures check them, its results hold no functions and are of the type of its results, refinements
included. Then the function values that `CallsTyped` speaks of are the interpretations themselves. -/
theorem callsTyped_of_interps {O : Oracle} (hTW : O.Answered) {R : InputRead} (bs : List Binding)
    (h : R.total = true → ∀ T v, R.InterpOf T v →
      ((∃ Ts U, T = .FunctionType Ts U) ∨ ∃ ps U, T = .PiType ps U) ∧
      ∀ xs n r, ArgsOfClo O R.program v xs → apply O R.program true n v xs = .Ok r →
        contains_function r = false ∧ ResultAt O R T xs r) :
    R.CallsTyped O 0 bs := by
  intro htot
  have key : ∀ E T v, Reached O R.program (R.Given 0 bs) E T v →
      (∃ vs, E = .Env [] vs ∧ (∀ z ∈ fvT T, lookup_var vs z = lookup_var [] z) ∧ R.InterpOf T v) ∨
        contains_function v = false := by
    intro E T v hr
    induction hr with
    | base h =>
      cases h with
      | code h => exact .inl ⟨[], rfl, fun _ _ => rfl, h⟩
      | var hx => simp at hx
    | agree _ hl ih =>
      rcases ih with ⟨vs, he, hag, hi⟩ | hc
      · cases he
        exact .inl ⟨_, rfl, fun z hz => (hl z hz).trans (hag z hz), hi⟩
      · exact .inr hc
    | @part E0 E1 T1 T2 v1 v2 _ hp ih =>
      rcases ih with ⟨vs, -, -, hi⟩ | hc
      · exfalso
        have hs := (h htot _ _ hi).1
        obtain ⟨f, tparams, T0, tps, ps, pts, r, b, -, -, -, -, hv⟩ := hi
        obtain ⟨a, b', e, rfl⟩ : ∃ a b' e, v1 = Value.ClosureV a b' e := by
          rw [hv]; exact ⟨_, _, _, rfl⟩
        rcases hs with ⟨Ts, U, rfl⟩ | ⟨qs, U, rfl⟩ <;> cases hp
      · exact .inr (part_noFun hp hc)
    | result _ _ hx ha ih =>
      rcases ih with ⟨vs, -, -, hi⟩ | hc
      · exact .inr ((h htot _ _ hi).2 _ _ _ hx ha).1
      · exfalso
        obtain ⟨ps, b, e, rfl, -⟩ := hx
        simp [contains_function] at hc
  intro E T v hr xs n r E' U hTU hx ha
  rcases key E T v hr with ⟨vs, rfl, hag, hi⟩ | hc
  · exact resultAt_agree hTW hag hTU ((h htot _ _ hi).2 _ _ _ hx ha).2
  · exfalso
    obtain ⟨ps, b, e, rfl, -⟩ := hx
    simp [contains_function] at hc

/-! ## Interpretations of first-order results -/

section FoTy
variable {ss : List ADTSort} {E : List Id}

mutual
theorem foTy_substTy {σ : List (Id × Ty)} (hσ : ∀ x u, σ.lookup x = some u → foTy ss E u = true) :
    ∀ T, foTy ss E T = true → foTy ss E (Inox.Simplified.substTy σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.Simplified.substTy]
    cases h : σ.lookup x with
    | none => rfl
    | some u => exact hσ x u h
  | .TupleType Ts, h => by
    simp only [foTy] at h; simp only [Inox.Simplified.substTy, foTy]; exact foTys_substTys hσ Ts h
  | .SetType T, h => by
    simp only [foTy] at h; simp only [Inox.Simplified.substTy, foTy]; exact foTy_substTy hσ T h
  | .MapType K W, h => by
    simp only [foTy, Bool.and_eq_true] at h
    simp only [Inox.Simplified.substTy, foTy, Bool.and_eq_true]
    exact ⟨foTy_substTy hσ K h.1, foTy_substTy hσ W h.2⟩
  | .ADTType s tps, h => by
    simp only [foTy, Bool.and_eq_true] at h
    simp only [Inox.Simplified.substTy, foTy, Bool.and_eq_true]
    exact ⟨h.1, foTys_substTys hσ tps h.2⟩
  | .RefinementType _ T _, h => by
    simp only [foTy] at h; simp only [Inox.Simplified.substTy, foTy]; exact foTy_substTy hσ T h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .BagType _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [foTy] at h

theorem foTys_substTys {σ : List (Id × Ty)} (hσ : ∀ x u, σ.lookup x = some u → foTy ss E u = true) :
    ∀ Ts, foTys ss E Ts = true → foTys ss E (Inox.Simplified.substTys σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [foTys, Bool.and_eq_true] at h
    simp only [Inox.Simplified.substTys, foTys, Bool.and_eq_true]
    exact ⟨foTy_substTy hσ T h.1, foTys_substTys hσ Ts h.2⟩
end

theorem foTys_substParams {σ : List (Id × Ty)} (hσ : ∀ x u, σ.lookup x = some u → foTy ss E u = true) :
    ∀ fs : List Param, foTys ss E (param_types fs) = true →
      foTys ss E (param_types (Inox.Simplified.substParams σ fs)) = true
  | [], _ => rfl
  | .Param _ T :: fs, h => by
    simp only [param_types, foTys, Bool.and_eq_true] at h
    simp only [Inox.Simplified.substParams, param_types, foTys, Bool.and_eq_true]
    exact ⟨foTy_substTy hσ T h.1, foTys_substParams hσ fs h.2⟩

end FoTy

mutual
/-- The values of first-order types hold no functions. -/
theorem ofTy_noFun {cs : List Constructor} {ss : List ADTSort} : ∀ {T : Ty} {v : Value},
    Inox.Simplified.OfTy cs ss T v → foTy ss (foSorts cs ss) T = true → contains_function v = false
  | _, _, .int _, _ | _, _, .bool _, _ | _, _, .real _, _ | _, _, .bv _, _ | _, _, .char _, _
  | _, _, .unit, _ | _, _, .fp _ _ _, _ | _, _, .rm _, _ | _, _, .str _, _ | _, _, .tparam _ _, _ => rfl
  | _, _, .refine h, hT => ofTy_noFun h (by simpa only [foTy] using hT)
  | _, _, .fn, hT | _, _, .pi, hT | _, _, .prop, hT | _, _, .bag _, hT | _, _, .sigma _, hT => by
    simp [foTy] at hT
  | _, _, .tuple h, hT => by
    simp only [foTy] at hT
    simp only [contains_function]
    refine ofTys_noFun h ?_
    have e : ∀ Ts : List Ty, param_types (Ts.map (Param.Param "")) = Ts := fun Ts => by
      induction Ts with
      | nil => rfl
      | cons T Ts ih => simp only [List.map_cons, param_types, ih]
    rw [e]; exact hT
  | _, _, .set h _ _, hT => by
    simp only [foTy] at hT
    simp only [contains_function]
    exact any_no_closure_iff.mpr fun x hx => ofTy_noFun (h x hx) hT
  | _, _, .map hk hw hd _ _ _, hT => by
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [contains_function, Bool.or_eq_false_iff]
    exact ⟨any_no_closure_map_iff.mpr fun k w hm => ⟨ofTy_noFun (hk k w hm) hT.1,
      ofTy_noFun (hw k w hm) hT.2⟩, ofTy_noFun hd hT.2⟩
  | _, _, .adt (tps := tps) (fs := fs) (tparams := tparams) hc _ _ hvs _, hT => by
    simp only [foTy, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨-, hs⟩, ht⟩ := hT
    have hf := List.all_eq_true.mp (foSorts_fields cs ss _ hs) _ (lookup_ctor_mem' hc)
    simp only [bne_self_eq_false, Bool.false_or] at hf
    simp only [contains_function]
    exact ofTys_noFun hvs (foTys_substParams (fun x u h => lookup_zip_foTy ht h) fs
      (foTys_all.mpr fun T hT => List.all_eq_true.mp hf T hT))

theorem ofTys_noFun {cs : List Constructor} {ss : List ADTSort} : ∀ {fs : List Param} {vs : List Value},
    Inox.Simplified.OfTys cs ss fs vs → foTys ss (foSorts cs ss) (param_types fs) = true →
      any_contains_function vs = false
  | _, _, .nil, _ => rfl
  | _, _, .cons h hr, hT => by
    simp only [param_types, foTys, Bool.and_eq_true] at hT
    simp only [any_contains_function, ofTy_noFun h hT.1, ofTys_noFun hr hT.2, Bool.or_false]
end

/-- The type of function values `T` has results of a first-order type. -/
def foResTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType _ U | .PiType _ U => foTy ss (foSorts cs ss) U
  | _ => false

mutual
/-- A first-order type that mentions no type parameters is one at any type arguments. -/
theorem foTy_dsubst (σ : Id → Option Ty) {ss : List ADTSort} {E : List Id} : ∀ {T : Ty}, foTy ss E T = true →
    Inox.TypeSubst.dsubst Inox.TypeSubst.unitS T = T → foTy ss E (Inox.TypeSubst.dsubst σ T) = true
  | .TypeParameter _, _, h => by simp [Inox.TypeSubst.dsubst, Inox.TypeSubst.unitS] at h
  | .TupleType Ts, hT, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.TupleType.injEq, foTy] at h hT ⊢
    exact foTys_dsubsts σ hT h
  | .SetType T, hT, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.SetType.injEq, foTy] at h hT ⊢
    exact foTy_dsubst σ hT h
  | .MapType K W, hT, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.MapType.injEq, foTy, Bool.and_eq_true] at h hT ⊢
    exact ⟨foTy_dsubst σ hT.1 h.1, foTy_dsubst σ hT.2 h.2⟩
  | .ADTType s Ts, hT, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.ADTType.injEq, true_and, foTy, Bool.and_eq_true] at h hT ⊢
    exact ⟨hT.1, foTys_dsubsts σ hT.2 h⟩
  | .RefinementType _ T _, hT, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.RefinementType.injEq, true_and, foTy] at h hT ⊢
    exact foTy_dsubst σ hT h.1
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ => by
    simp only [Inox.TypeSubst.dsubst, foTy]
  | .BagType _, hT, _ | .FunctionType _ _, hT, _ | .PiType _ _, hT, _ | .SigmaType _ _, hT, _
  | .PropType, hT, _ => by simp [foTy] at hT
theorem foTys_dsubsts (σ : Id → Option Ty) {ss : List ADTSort} {E : List Id} : ∀ {Ts : List Ty},
    foTys ss E Ts = true → Inox.TypeSubst.dsubsts Inox.TypeSubst.unitS Ts = Ts →
      foTys ss E (Inox.TypeSubst.dsubsts σ Ts) = true
  | [], _, _ => by simp only [Inox.TypeSubst.dsubsts, foTys]
  | T :: Ts, hT, h => by
    simp only [Inox.TypeSubst.dsubsts, List.cons.injEq, foTys, Bool.and_eq_true] at h hT ⊢
    exact ⟨foTy_dsubst σ hT.1 h.1, foTys_dsubsts σ hT.2 h.2⟩
end

/-- The type of function values `T` has results of a first-order type that mentions no type parameters. -/
def closedResTy (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  foResTy cs ss T && match T with
    | .FunctionType _ U | .PiType _ U => Inox.Input.tyEq (Inox.TypeSubst.dsubst Inox.TypeSubst.unitS U) U
    | _ => false

/-- Such a type has results of a first-order type at any type arguments. -/
theorem foResTy_tyAt {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : closedResTy cs ss T = true)
    (σ : List (Id × Ty)) : foResTy cs ss (tyAt σ T) = true := by
  simp only [closedResTy, Bool.and_eq_true] at h
  obtain ⟨h, h'⟩ := h
  cases T <;> simp only [foResTy, Bool.false_eq_true] at h <;>
    simp only [tyAt, Inox.TypeSubst.dsubst, foResTy] <;> exact foTy_dsubst _ h (Inox.Input.tyEq_eq h')

/-- Arguments of the types of the parameters of a function value as closures check them are arguments
of it as `ResultsRefined` takes them. -/
theorem argsOf_of_clo {O : Oracle} (hO : O.Sound) {R : InputRead} {T : Ty} {v : Value}
    (h : FunTyped O R T v) {xs : List Value} (hx : ArgsOfClo O R.program v xs) :
    List.Forall₂ (ArgOf O R) xs (paramTys T) := by
  have hc : TCVL O R.program (erase_all (paramTys T)) xs := by
    obtain ⟨ps, b, e, rfl, hx⟩ := hx
    have h := h.2
    split at h
    · obtain ⟨⟨ps', b', e', he, hE⟩, -⟩ := h
      cases he
      rw [hE, env_types, Inox.Bridge.resolve_all_empty hO] at hx
      exact hx
    · obtain ⟨⟨ps', b', e', he, hE⟩, -⟩ := h
      cases he
      rw [hE, env_types, Inox.Bridge.resolve_params_empty hO, erase_params_types] at hx
      exact hx
    · exact h.elim
  clear hx h
  generalize paramTys T = Ts at hc
  induction Ts generalizing xs with
  | nil => cases hc; exact .nil
  | cons T Ts ih =>
    cases hc with
    | cons h t => exact .cons ⟨ofTy_of_tcv h, h⟩ (ih t)

/-- **`CallsTyped` of no variables, where the interpretations are typed and of first-order results**:
under total functions, the interpretations that `InputRead.InterpsTyped` types have results of the types
of their results at all arguments, refinements included (`ResultsRefined`), and these hold no functions
where they are of first-order types (`foResTy`). -/
theorem callsTyped_of_foResults {O : Oracle} (hO : O.Sound) (hTA : O.Answered) {R : InputRead}
    (hit : R.InterpsTyped O) (hfo : R.total = true → ∀ T v, R.InterpOf T v → foResTy R.ctors R.sorts T = true)
    (bs : List Binding) : R.CallsTyped O 0 bs := by
  refine callsTyped_of_interps hTA bs fun htot T v hv => ?_
  have hf := hfo htot T v hv
  obtain ⟨f, tparams, T0, tps, ps, pts, r, b, hm, hb, hl, rfl, rfl⟩ := hv
  obtain ⟨hFT, -, hRR⟩ := hit.2.2 f tparams T0 hm tps ps pts r b hb hl
  refine ⟨?_, fun xs n r hx ha => ?_⟩
  · revert hf
    cases tyAt (tparams.zip tps) T0 <;> simp [foResTy]
  have hargs := argsOf_of_clo hO hFT hx
  refine ⟨?_, hRR htot xs hargs n r ha⟩
  have hFT := hFT.2
  generalize tyAt (tparams.zip tps) T0 = T at *
  cases T <;> simp only [foResTy, Bool.false_eq_true] at hf
  · exact ofTy_noFun (ofTy_of_base _ ((hFT.2 xs hargs).answer hTA n r ha).1) hf
  · exact ofTy_noFun (ofTy_of_base _ ((hFT.2 xs hargs).answer hTA n r ha).1) hf

end Inox.Joined

namespace Inox.BagInput.MergeTyped

open Inox.Semantics Inox.Joined Inox.Simplified
open Classical

theorem noFun_map {okK okV : Value → Bool} (hk : ∀ v, okK v = true → contains_function v = false)
    (hv : ∀ v, okV v = true → contains_function v = false) :
    ∀ {es : List MapEntry}, (∀ e ∈ es, okK (ekey e) = true ∧ okV (eval' e) = true) →
      any_contains_function_map es = false
  | [], _ => rfl
  | .MapEntry a b :: es, h => by
    have h0 := h _ List.mem_cons_self
    simp only [ekey, eval'] at h0
    simp only [any_contains_function_map, hk _ h0.1, hv _ h0.2, Bool.or_false, Bool.false_or]
    exact noFun_map hk hv fun e he => h e (List.mem_cons_of_mem _ he)

section
variable (hO : O.Sound) {R : InputRead}
  {K V s : Ty} {okK okV okS : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
  (hK : KeyEq O R.program R.ctors R.sorts K okK D E) (hV : ValEq O R.program V okV)
  (hs : BinderOk O R.program s okS D)
include hO hK hV hs

/-- The results of the merge, at all the arguments of the types of its parameters as closures check
them, are of the type of the result of the function, refinements included, and hold no functions, where
the values of the maps hold none and these are the arguments that the merge takes. -/
theorem results_merge
    (hst : ∀ v, TCV O R.program (.SetType K) v → setOkE K okK E v = true)
    (hmt : ∀ v, TCV O R.program (.MapType K V) v → mapOkE K V okK okV E v = true)
    (hVf : ∀ v, okV v = true → contains_function v = false)
    {x y m0 a0 b0 m a b : Id}
    (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) (hxy : x ≠ y) (hxm : x ≠ m0) (hxa : x ≠ a0)
    (hxb : x ≠ b0) (hym : y ≠ m0) (hya : y ≠ a0) (hyb : y ≠ b0) (hma0 : m0 ≠ a0) (hmb0 : m0 ≠ b0)
    (hab0 : a0 ≠ b0) {vs : List Value}
    (hargs : TCVL O R.program [.SetType K, .MapType K V, .MapType K V] vs) {n : Int} {r : Value}
    (happ : apply O R.program true n (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] [])) vs =
      .Ok r) :
    contains_function r = false ∧ ResultAt O R (mergeTy K V s x y m0 a0 b0) vs r := by
  cases hargs with | cons t1 hargs =>
  cases hargs with | cons t2 hargs =>
  cases hargs with | cons t3 hargs =>
  cases hargs
  have h0 := hst _ t1
  have h1 := hmt _ t2
  have h2 := hmt _ t3
  obtain ⟨base, ks, rfl⟩ := setOkE_shape h0
  obtain ⟨kt1, vt1, xs, d1, rfl⟩ := mapOkE_shape h1
  obtain ⟨kt2, vt2, ys, d2, rfl⟩ := mapOkE_shape h2
  obtain ⟨hks, hxs⟩ := keys_of_ok hK h0 h1
  obtain ⟨-, hys⟩ := keys_of_ok hK h0 h2
  rw [← apply_with_answer_eq, apply_merge hO hK (param_ids_mergeParams K V m a b) hma hmb hab hks
    hxs hys] at happ
  split at happ
  · cases happ
  cases happ
  refine ⟨?_, ?_⟩
  · obtain ⟨-, -, hd, he, -⟩ := mapOkE_spec (mapOkE_merge hK.equiv hK.dom_ok h0 h1 h2)
    simp only [contains_function, hVf _ hd, Bool.or_false]
    exact noFun_map (fun v hv => hK.noFun _ (hK.dom_ok _ hv)) hVf he
  intro bs hbs
  simp only [param_ids, bind_all, Result.Ok.injEq] at hbs
  subst hbs
  exact hO.det (det_refined hO hK hV hs hxy hxm hxa hxb hym hya hyb
    (by simp [append_env, lookup_var]) (by simp [append_env, lookup_var, Ne.symm hma0])
    (by simp [append_env, lookup_var, Ne.symm hmb0, Ne.symm hab0]) h0 h1 h2)
end

/-- The values of the types of keys and values of merges hold no functions. -/
theorem merge_noFun (hO : O.Sound) {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} {wide : Ty → Bool} {V : Ty}
    (hV : mergeKeyTy wide cs ss V = true) {okV : Value → Bool}
    (h : TyDet O (.Program fs cs ss is eqs ft) V okV) {v : Value} (hv : okV v = true) :
    contains_function v = false := by
  have key : ∀ {ok D E}, KeyEq O (.Program fs cs ss is eqs ft) cs ss V ok D E → contains_function v = false :=
    fun hK => hK.noFun v (hK.dom_ok v ((hO.det (hK.det [] v)).symm.trans ((hO.det (h.det [] v)).trans hv)))
  simp only [mergeKeyTy, Bool.or_eq_true, Bool.and_eq_true] at hV
  rcases hV with hV | ⟨⟨⟨⟨-, hp⟩, hfo⟩, hfk⟩, hS⟩
  · exact key (keyEq_key hO hV)
  · exact key (keyEq_plain hO hp hfo (FoKeys.of_foKeys hfk) (ValueCount.sortsInhabitedB_sound hS))

/-- The merges of `mergeTyOk`, at all the arguments of the types of their parameters as closures check them,
have results of the type of the result of the function, refinements included, that hold no functions. -/
theorem mergeInterp_results (hO : O.Sound) {R : InputRead} {T : Ty} {wide : Ty → Bool}
    (hT : mergeTyOk wide (partialFns R.program) R.ctors R.sorts T = true)
    {m a b : Id} (hn : [m, a, b].Nodup) {xs : List Value} {n : Int} {r : Value}
    (hx : ArgsOfClo O R.program (interpClosure T [m, a, b] (mergeBody m a b)) xs)
    (ha : apply O R.program true n (interpClosure T [m, a, b] (mergeBody m a b)) xs = .Ok r) :
    contains_function r = false ∧ ResultAt O R T xs r := by
  obtain ⟨K, V, s, x, y, m0, a0, b0, rfl, hK, hV, hs, hn0⟩ := mergeTyOk_spec hT
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hn hn0
  obtain ⟨⟨hma, hmb⟩, hab⟩ := hn
  obtain ⟨⟨hxy, hxm, hxa, hxb⟩, ⟨hym, hya, hyb⟩, ⟨hma0, hmb0⟩, hab0⟩ := hn0
  obtain ⟨_, _, _, _, _, hKe, hVe, hs', htK, htV⟩ := mergeTcv_of hO hK hV hs
  rw [interpClosure_merge hKe.erase hVe.erase] at hx ha
  obtain ⟨ps, b', e, he, hargs⟩ := hx
  cases he
  simp only [env_types, Inox.Bridge.resolve_all_empty hO, mergeParams, param_types, erase_all, erase,
    hKe.erase, hVe.erase] at hargs
  exact results_merge hO hKe hVe hs' (fun _ h => setOkE_of_tcv hO hKe htK h)
    (fun _ h => mapOkE_of_tcv hO hKe hVe htK htV h) (fun _ h => merge_noFun hO hV hVe.toTyDet h)
    hma hmb hab hxy hxm hxa hxb hym hya hyb hma0 hmb0 hab0 hargs ha

/-- **The merges of `mergesTypedCheck` meet `CallsTyped`**, of no variables: their results hold no
functions, and are of the type of the result of the function at all arguments as closures check them. -/
theorem callsTyped_merges (hO : O.Sound) (hTW : O.Answered) {R : InputRead} {is : List Interpretation}
    {wide : Ty → Bool} (h : mergesTypedCheck wide R is = true) (bs : List Binding) :
    InputRead.CallsTyped O { R with interps := is } 0 bs := by
  refine callsTyped_of_interps hTW bs fun htot T v hv => ?_
  obtain ⟨f, tparams, T0, tps, ps, pts, r, b, hf, hb, hl, rfl, rfl⟩ := hv
  simp only [mergesTypedCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hm, hT⟩ := h _ hb
  obtain ⟨m, a, c, rfl, rfl, hn⟩ := mergeInterpOk_spec hm
  have hT := hT _ hf
  simp only [bne_self_eq_false, hl, Bool.false_or] at hT
  have hT1 : mergeTyOk wide (partialFns ({ R with interps := is } : InputRead).program)
      ({ R with interps := is } : InputRead).ctors ({ R with interps := is } : InputRead).sorts
      (tyAt (tparams.zip tps) T0) = true := by
    rw [partialFns_program]; exact hT
  refine ⟨?_, fun xs n r hx ha => mergeInterp_results hO hT1 hn hx ha⟩
  obtain ⟨K, V, s, x, y, m0, a0, b0, he, -⟩ := mergeTyOk_spec hT1
  exact .inr ⟨_, _, he.trans (mergeTy_eq _ _ _ _ _ _ _ _)⟩

end Inox.BagInput.MergeTyped
