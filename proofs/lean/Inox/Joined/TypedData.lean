/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DeepDefs
public import Inox.Joined.LamHasType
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
# Inox types the values of datatypes with function values in their fields

The values of type-checked closures (`TCV`) of a type are of it as Inox types them (`typed_of_tcv`), also
where the type has datatypes with function values in their fields, at any type arguments
(`typed_of_tcvIn`): those of a set of instances of datatypes without refinements and invariants whose
fields are of such types, given this set (`typedDt`). By induction on the size of the values, as the
datatypes may be recursive.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered
open Inox.TypeSubst (dsubst bindS noS)

mutual
/-- A type without refinements whose values are those of type-checked closures, as Inox types them where
functions are partial (`typedPart`), with the instances of datatypes of `dt`. The elements of a set are
of `typedPart`, or not compared at all (`fnEl`), and the keys of a map of `flatTy` without function
values. -/
def typedIn (cs : List Constructor) (ss : List ADTSort) (dt : Id → List Ty → Bool) : Ty → Bool
  | .TupleType Ts => typedIns cs ss dt Ts
  | .SetType T => typedPart cs ss (.SetType T) || fnEl T && typedIn cs ss dt T
  | .MapType K V => flatTy cs ss K && noFun K && typedIn cs ss dt V
  | .ADTType s Us => typedPart cs ss (.ADTType s Us) || dt s Us
  | T => typedPart cs ss T
/-- `typedIn` of each type. -/
def typedIns (cs : List Constructor) (ss : List ADTSort) (dt : Id → List Ty → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => typedIn cs ss dt T && typedIns cs ss dt Ts
end

/-- The types of the parameters `fs` with the type arguments `Us` in place of the type parameters
`tparams`. -/
def instTys (tparams : List Id) (Us : List Ty) (fs : List Param) : List Ty :=
  (param_types fs).map (dsubst fun x => (tparams.zip Us).lookup x)

/-- The datatype `s` at the type arguments `Us` has no invariant, and the fields of its constructors have
no refinements and are of `typedIn`, given the instances of datatypes `dt`. -/
def typedDt (cs : List Constructor) (ss : List ADTSort) (dt : Id → List Ty → Bool) (s : Id)
    (Us : List Ty) : Bool :=
  tysEqB (erase_all Us) Us && match lookup_sort ss s with
  | .Ok (.Sort _ tparams none _) => cs.all fun
    | .Constructor _ s' fs => s' != s || (tysEqB (erase_all (param_types fs)) (param_types fs) &&
        tysEqB (erase_all (instTys tparams Us fs)) (instTys tparams Us fs) &&
        typedIns cs ss dt (instTys tparams Us fs))
  | _ => false

variable {O : Oracle} {P : Program}

/-- Types without refinements read no variables. -/
theorem erased_pair (tenv : List TypeBinding) {T : Ty} (h : erase T = T) :
    pair_type tenv tenv [] T T = some [] := by
  obtain ⟨ps, hps, -⟩ :=
    Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tenv) Inox.Equivalent.Diag.nil T
  rw [hps]
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨x, y⟩ := p
    have hf := ((Inox.Equivalent.fr_all (tys1 := tenv) (tys2 := tenv) (sizeOf T + 1)).2 T
      (Nat.lt_succ_self _) [] T) _ hps x y List.mem_cons_self
    exact absurd hf.2.2.1 (by rw [← h]; simp [Inox.Local.fv_erase])

/-- The values of the fields of a constructor of types without refinements are of them in the
environment that binds the type parameters exactly when they are of the types at the type arguments. -/
theorem params_erased (hTW : O.TypingWF P) {σ : Id → Option Ty} {tenv : List TypeBinding}
    (hE : Inox.TypeSubst.ERc σ tenv) : ∀ {fs : List Param} {vs : List Value} {w : List Binding},
    erase_all (param_types fs) = param_types fs →
    (ParamsTyped O P (.Env tenv w) vs fs ↔
      List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) vs
        ((param_types fs).map (dsubst σ)))
  | [], [], _, _ => by simp [ParamsTyped, param_types]
  | [], _ :: _, _, _ => by simp [ParamsTyped, param_types]
  | .Param _ _ :: _, [], _, _ => by simp [ParamsTyped, param_types]
  | .Param x F :: fs, v :: vs, w, h => by
    simp only [param_types, erase_all, List.cons.injEq] at h
    simp only [ParamsTyped, param_types, List.map_cons, List.forall₂_cons, env_bind]
    rw [params_erased hTW hE h.2]
    have := Inox.TypeSubst.has_type_dsubst_closed (P := P) hTW.toAnswered hE w [] v F (erased_pair tenv h.1)
    exact and_congr_left fun _ => by rw [show O.has_type P (.Env tenv w) v F = _ from this]; rfl

mutual
/-- The values of type-checked closures of a type of `fnEl` hold function values. -/
theorem contains_fnEl : ∀ {T : Ty} {v : Value}, fnEl T = true → TCV O P T v → contains_function v = true
  | .FunctionType _ _, _, _, h => by obtain ⟨_, _, _, rfl⟩ := tcv_closure h; rfl
  | .TupleType Ts, _, hT, h => by
    obtain ⟨xs, rfl, hs⟩ := tcv_tuple h
    simp only [contains_function]
    exact contains_fnEls (Ts := Ts) (by simpa only [fnEl] using hT) hs
  | .MapType _ V, _, hT, h => by
    obtain ⟨_, _, _, _, rfl, _, hd, _⟩ := tcv_map h
    simp only [contains_function, contains_fnEl (T := V) (by simpa only [fnEl] using hT) hd, Bool.or_true]
/-- `contains_fnEl` of one of the components of a tuple. -/
theorem contains_fnEls : ∀ {Ts : List Ty} {vs : List Value}, fnEls Ts = true → TCVL O P Ts vs →
    any_contains_function vs = true
  | T :: Ts, _, hT, .cons h hs => by
    simp only [fnEls, Bool.or_eq_true] at hT
    simp only [any_contains_function, Bool.or_eq_true]
    exact hT.imp (contains_fnEl · h) (contains_fnEls · hs)
end

/-- Values that hold function values are distinct for the semantics, which doesn't compare them. -/
theorem distinct_fnEls {n : Int} : ∀ {xs : List Value}, (∀ x ∈ xs, contains_function x = true) →
    distinct_values O P n xs = .Ok true
  | [], _ => by simp only [distinct_values]
  | x :: xs, h => by
    simp only [distinct_values, h x (.head _), dite_true]
    exact distinct_fnEls fun y hy => h y (.tail _ hy)

/-- The values of type-checked closures of a type of `typedIn` are of the type as Inox types it, in every
environment of variables, where functions are partial and the instances of `dt` are of `typedDt`. -/
theorem typed_of_tcvIn [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P) (hP : Inox.Typing.PartialFns P)
    {dt : Id → List Ty → Bool} (hdt : ∀ s Us, dt s Us = true → typedDt (pCs P) (pSs P) dt s Us = true) :
    ∀ (n : Nat) (v : Value) (T : Ty), sizeOf v < n → typedIn (pCs P) (pSs P) dt T = true → erase T = T →
      TCV O P T v → ∀ E, O.has_type P (.Env [] E) v T = true
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, T, hs, hT, hE, h, E => by
    have hl : ∀ (Ts : List Ty) (xs : List Value) (E : List Binding), (∀ x ∈ xs, sizeOf x < n) →
        typedIns (pCs P) (pSs P) dt Ts = true → erase_all Ts = Ts → TCVL O P Ts xs →
          List.Forall₂ (fun v t => O.has_type P (.Env [] E) v t = true) xs Ts := by
      intro Ts xs E hs hT hE h
      induction xs generalizing Ts with
      | nil => cases h; exact .nil
      | cons x xs ih =>
        cases h with | cons h hr =>
        simp only [typedIns, Bool.and_eq_true] at hT
        simp only [erase_all, List.cons.injEq] at hE
        exact .cons (typed_of_tcvIn hO hTW hP hdt n x _ (hs _ (.head _)) hT.1 hE.1 h E)
          (ih _ (fun y hy => hs y (.tail _ hy)) hT.2 hE.2 hr)
    have hold : typedPart (pCs P) (pSs P) T = true → O.has_type P (.Env [] E) v T = true := fun h1 =>
      typed_of_typedPart hO hTW hP h1 hE E h
    cases T with
    | TupleType Ts =>
      simp only [typedIn] at hT
      simp only [erase, Ty.TupleType.injEq] at hE
      cases h with
      | base h => simp [baseV] at h
      | @tuple _ xs h =>
      refine (has_type_tuple hO hTW).mpr ⟨xs, rfl, hl Ts xs E (fun x hx => ?_) hT hE h⟩
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hs
      omega
    | SetType T =>
      simp only [typedIn, Bool.or_eq_true] at hT
      rcases hT with hT | hT
      · exact hold hT
      simp only [Bool.and_eq_true] at hT
      simp only [erase, Ty.SetType.injEq] at hE
      cases h with
      | base h => simp [baseV] at h
      | @set _ t xs h hok =>
      simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      refine (has_type_set hO hTW).mpr ⟨t, xs, rfl, ?_, fun x hx => ?_, 0,
        distinct_fnEls fun x hx => contains_fnEl hT.1 (tcve_iff.mp h x hx)⟩
      · rw [env_types, Inox.Bridge.resolve_empty hO]; exact hok.1
      · have := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hs
        exact typed_of_tcvIn hO hTW hP hdt n x T (by omega) hT.2 hE (tcve_iff.mp h x hx) E
    | MapType K V =>
      simp only [typedIn, Bool.and_eq_true] at hT
      simp only [erase, Ty.MapType.injEq] at hE
      cases h with
      | base h => simp [baseV] at h
      | @map _ _ k t xs d h hd hok hA =>
      have hn : ∃ n, distinct_values O P n (map_keys xs) = .Ok true := hA.out
      obtain ⟨hok, ht⟩ := hok
      simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [Value.MapV.sizeOf_spec] at hs
      refine (has_type_map hO hTW).mpr ⟨k, t, xs, d, rfl, ?_, ?_,
        typed_of_tcvIn hO hTW hP hdt n d V (by omega) hT.2 hE.2 hd E, fun a b hm => ?_, hn⟩
      · rw [env_types, Inox.Bridge.resolve_empty hO]; exact hok.1
      · rw [env_types, Inox.Bridge.resolve_empty hO]; exact ht
      · obtain ⟨ha, hb⟩ := tcvm_iff.mp h a b hm
        have := Inox.Bridge.sizeOf_entries hm
        simp only [Inox.Bridge.entKey, Inox.Bridge.entVal] at this
        exact ⟨hTW.detC _ _ (typed_of_flat hO hTW K (.inl hP) hT.1.1 hE.1 E ha),
          typed_of_tcvIn hO hTW hP hdt n b V (by omega) hT.2 hE.2 hb E⟩
    | ADTType s Us =>
      simp only [typedIn, Bool.or_eq_true] at hT
      rcases hT with hT | hT
      · exact hold hT
      have hd := hdt _ _ hT
      obtain ⟨fns, cs, ss, is, fe, ft⟩ := P
      cases h with
      | base h => simp [baseV] at h
      | @adt _ _ c t xs Fs hF h _ hta =>
      subst hta
      unfold ctorTys at hF
      split at hF
      case h_2 => cases hF
      case h_1 c0 s' fs s0 tparams inv eq hc hls =>
      split at hF
      case isFalse => cases hF
      case isTrue hsl =>
      cases hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hsl
      obtain ⟨rfl, hlen⟩ := hsl
      unfold typedDt at hd
      simp only [Bool.and_eq_true] at hd
      obtain ⟨hUs, hd⟩ := hd
      split at hd
      case h_2 => cases hd
      case h_1 s1 tparams' eq' hls' =>
      rw [hls'] at hls
      cases hls
      have hf := List.all_eq_true.mp hd _ (lookup_ctor_mem' hc)
      simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hf
      obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
      replace hUs := tysEqB_eq hUs
      replace hf1 := tysEqB_eq hf1
      replace hf2 := tysEqB_eq hf2
      have hFs : erase_all ((param_types fs).map (esubst fun x => (tparams.zip t).lookup x)) =
          instTys tparams t fs := by
        rw [← hf2]
        unfold instTys
        generalize param_types fs = l
        induction l with
        | nil => rfl
        | cons F l ih =>
          simp only [List.map_cons, erase_all_cons, ih, esubst, erase_tsubst_dsubst (fun _ => rfl) F]
      rw [hFs] at h
      refine (has_type_adt hO hTW).mpr ⟨c, t, xs, c0, fs, s0, tparams, none, eq, rfl, hc, hls', ?_, ?_,
        fun _ h => by cases h⟩
      · rw [env_types, Inox.Bridge.resolve_all_empty hO, hUs]
      · have hER := Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tparams t
          fun U hU => erased_pair [] (erased_mem hUs hU)
        refine (params_erased hTW hER hf1).mpr ?_
        rw [show bindS noS (bind_types tparams t []) = fun x => (tparams.zip t).lookup x from
          funext (Inox.TypeSubst.bindS_bind_types_lookup tparams t)]
        refine hl _ xs [] (fun x hx => ?_) hf3 hf2 h
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.ADTV.sizeOf_spec] at hs
        omega
    | _ => exact hold (by simpa only [typedIn] using hT)

end Inox.Joined
