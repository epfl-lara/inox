/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ShTy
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
# First-order types with sets and maps of any elements and keys

Inox gives the types of `fcTy` exactly to the values of type-checked closures (`has_type_fc`): types
without functions, refinements and invariants, as those of `shTy`, whose sets and maps have elements
and keys of any such types, such as sets of sets. Whether a value has such a type doesn't go by its
shape alone, as its elements are distinct for the equality of the semantics.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

mutual
/-- First-order types, given the sorts `S` whose fields are of such types and the type parameters `bd`:
primitive types, tuples, sets and maps of such types, and datatypes of the sorts of `S`. -/
def fcTy (ss : List ADTSort) (S : List Id) (bd : Id → Bool) : Ty → Bool
  | .TypeParameter x => bd x
  | .TupleType Ts => fcTys ss S bd Ts
  | .SetType T => fcTy ss S bd T
  | .MapType K V => fcTy ss S bd K && fcTy ss S bd V
  | .ADTType s Ts => S.contains s && sortAr ss s Ts.length && fcTys ss S bd Ts
  | T => shPrim T
/-- `fcTy` of each type. -/
def fcTys (ss : List ADTSort) (S : List Id) (bd : Id → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => fcTy ss S bd T && fcTys ss S bd Ts
end

/-- The sort `s` has no invariant and no custom equality, and the fields of its constructors are
of `fcTy`, given the sorts `S`. -/
def sortFieldsFc (cs : List Constructor) (ss : List ADTSort) (S : List Id) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams none none) => cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all (fcTy ss S (tparams.contains ·))
  | _ => false

/-- Removes, `k` times, the sorts of `S` whose fields are not of `fcTy` given `S`. -/
def fcSortsIter (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, S => S
  | k + 1, S => fcSortsIter cs ss k (S.filter (sortFieldsFc cs ss S))

/-- `fcSortsIter`, which stops where a round removes nothing. -/
def fcSortsIterOnce (cs : List Constructor) (ss : List ADTSort) (k : Nat) (E : List Id) : List Id :=
  Inox.Joined.filterIter (sortFieldsFc cs ss) k E

@[csimp] theorem fcSortsIter_eq_once : @fcSortsIter = @fcSortsIterOnce := by
  funext cs ss k E
  exact Inox.Joined.filterIter_eq (g := fcSortsIter cs ss) (fun _ => rfl) (fun _ _ => rfl) k E

/-- First-order sorts whose fields are of `fcTy` given these sorts: the greatest such set, computed
from all first-order sorts, and checked. -/
def fcSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let S := fcSortsIter cs ss (ss.length + 1) (foSorts cs ss)
  if S.all (fun s => sortFieldsFc cs ss S s && (foSorts cs ss).contains s) then S else []

variable {O : Oracle} {P : Program}

/-- The types of `fcTy` in the program. -/
abbrev Fc (P : Program) (T : Ty) : Prop :=
  fcTy (pSs P) (fcSorts (pCs P) (pSs P)) (fun _ => true) T = true

theorem fcSorts_ok {cs : List Constructor} {ss : List ADTSort} {s : Id} (h : s ∈ fcSorts cs ss) :
    sortFieldsFc cs ss (fcSorts cs ss) s = true ∧ s ∈ foSorts cs ss := by
  unfold fcSorts at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hall
    rw [ite_eq_left hall]
    have := List.all_eq_true.mp hall s h
    simpa only [Bool.and_eq_true, List.contains_iff_mem] using this
  · simp at h

theorem fcTys_iff {ss : List ADTSort} {S : List Id} {bd : Id → Bool} : ∀ {Ts : List Ty},
    fcTys ss S bd Ts = true ↔ ∀ T ∈ Ts, fcTy ss S bd T = true
  | [] => by simp [fcTys]
  | T :: Ts => by simp [fcTys, fcTys_iff (Ts := Ts)]

/-- The induction principle of the types of `fcTy`. -/
theorem fcTy_rec {ss : List ADTSort} {S : List Id} {bd : Id → Bool} {motive : Ty → Prop}
    (prim : ∀ T, shPrim T = true → motive T)
    (tp : ∀ x, bd x = true → motive (.TypeParameter x))
    (tuple : ∀ Ts, (∀ T ∈ Ts, motive T) → motive (.TupleType Ts))
    (set : ∀ T, motive T → motive (.SetType T))
    (map : ∀ K V, motive K → motive V → motive (.MapType K V))
    (adt : ∀ s Ts, s ∈ S → sortAr ss s Ts.length = true → (∀ T ∈ Ts, motive T) →
      motive (.ADTType s Ts)) :
    ∀ (n : Nat) (T : Ty), sizeOf T < n → fcTy ss S bd T = true → motive T
  | 0, _, hn, _ => by omega
  | n + 1, T, hn, h => by
    have ih := fcTy_rec prim tp tuple set map adt n
    cases T
    case TypeParameter x => exact tp x (by simpa only [fcTy] using h)
    case TupleType Ts =>
      simp only [fcTy, fcTys_iff] at h
      simp only [Ty.TupleType.sizeOf_spec] at hn
      exact tuple Ts fun T hT => ih T (by have := List.sizeOf_lt_of_mem hT; omega) (h T hT)
    case SetType T =>
      simp only [Ty.SetType.sizeOf_spec] at hn
      exact set T (ih T (by omega) (by simpa only [fcTy] using h))
    case MapType K V =>
      simp only [fcTy, Bool.and_eq_true] at h
      simp only [Ty.MapType.sizeOf_spec] at hn
      exact map K V (ih K (by omega) h.1) (ih V (by omega) h.2)
    case ADTType s Ts =>
      simp only [fcTy, Bool.and_eq_true, fcTys_iff, List.contains_iff_mem] at h
      simp only [Ty.ADTType.sizeOf_spec] at hn
      exact adt s Ts h.1.1 h.1.2 fun T hT =>
        ih T (by have := List.sizeOf_lt_of_mem hT; omega) (h.2 T hT)
    all_goals first
      | exact prim _ (by simpa only [fcTy] using h)

section
variable {ss : List ADTSort} {S : List Id} {bd : Id → Bool}

theorem fc_fo {cs : List Constructor} {T : Ty} (h : fcTy ss (fcSorts cs ss) bd T = true) :
    foTy ss (foSorts cs ss) T = true := by
  refine fcTy_rec (motive := fun T => foTy ss (foSorts cs ss) T = true) ?_ ?_ ?_ ?_ ?_ ?_ _ T
    (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, foTy]
  · intro x _; simp [foTy]
  · intro Ts h; simp only [foTy, foTys_all]; exact h
  · intro T h; simpa only [foTy] using h
  · intro K V hK hV; simp only [foTy, hK, hV, Bool.and_true]
  · intro s Ts hs _ h
    obtain ⟨h1, h2⟩ := fcSorts_ok hs
    simp only [foTy, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, foTys_all]
    refine ⟨⟨?_, h2⟩, h⟩
    unfold sortFieldsFc at h1
    split at h1
    · next hl => simp [sortEq, hl]
    · cases h1

theorem fc_erase {T : Ty} (h : fcTy ss S bd T = true) : erase T = T := by
  refine fcTy_rec (motive := fun T => erase T = T) ?_ ?_ ?_ ?_ ?_ ?_ _ T (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, erase]
  · intro x _; simp [erase]
  · intro Ts h; simp only [erase, erase_all_id h]
  · intro T h; simp only [erase, h]
  · intro K V hK hV; simp only [erase, hK, hV]
  · intro s Ts _ _ h; simp only [erase, erase_all_id h]

/-- Types of `fcTy` keep to it where their type parameters are replaced by such types. -/
theorem fc_dsubst {bd' : Id → Bool} {σ : Id → Option Ty}
    (hσ : ∀ x, bd x = true → ∃ U, σ x = some U ∧ fcTy ss S bd' U = true) {T : Ty}
    (h : fcTy ss S bd T = true) : fcTy ss S bd' (Inox.TypeSubst.dsubst σ T) = true := by
  refine fcTy_rec (motive := fun T => fcTy ss S bd' (Inox.TypeSubst.dsubst σ T) = true)
    ?_ ?_ ?_ ?_ ?_ ?_ _ T (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, Inox.TypeSubst.dsubst, fcTy]
  · intro x hx
    obtain ⟨U, h1, h2⟩ := hσ x hx
    simpa only [Inox.TypeSubst.dsubst, h1] using h2
  · intro Ts h
    simp only [Inox.TypeSubst.dsubst, fcTy, fcTys_iff]
    intro U hU
    obtain ⟨T, hT, rfl⟩ := mem_dsubsts hU
    exact h T hT
  · intro T h; simpa only [Inox.TypeSubst.dsubst, fcTy] using h
  · intro K V hK hV; simp only [Inox.TypeSubst.dsubst, fcTy, hK, hV, Bool.and_true]
  · intro s Ts hs ha h
    simp only [Inox.TypeSubst.dsubst, fcTy, dsubsts_length, ha, Bool.and_true, Bool.and_eq_true,
      fcTys_iff, List.contains_iff_mem]
    refine ⟨hs, fun U hU => ?_⟩
    obtain ⟨T, hT, rfl⟩ := mem_dsubsts hU
    exact h T hT

/-- Types of `fcTy` read no variables. -/
theorem fc_closed (z : Id) {T : Ty} (h : fcTy ss S bd T = true) : occurs_free_type z T = false := by
  have hl : ∀ Ts : List Ty, (∀ T ∈ Ts, occurs_free_type z T = false) →
      occurs_free_types z Ts = false := by
    intro Ts
    induction Ts with
    | nil => intro _; simp [occurs_free_types]
    | cons T Ts ih =>
      intro h
      simp only [occurs_free_types, h T (.head _), ih fun U hU => h U (.tail _ hU), Bool.or_false]
  refine fcTy_rec (motive := fun T => occurs_free_type z T = false) ?_ ?_ ?_ ?_ ?_ ?_ _ T
    (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, occurs_free_type]
  · intro x _; simp [occurs_free_type]
  · intro Ts h; simp only [occurs_free_type, hl Ts h]
  · intro T h; simp only [occurs_free_type, h]
  · intro K V hK hV; simp only [occurs_free_type, hK, hV, Bool.or_false]
  · intro s Ts _ _ h; simp only [occurs_free_type, hl Ts h]

theorem fc_pair (tenv : List TypeBinding) {T : Ty} (h : fcTy ss S bd T = true) :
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
    exact absurd hf.2.2.1 (by simp [fc_closed x h])

end

/-- The fields of a constructor at type arguments of `fcTy`: the types of the fields with the type
arguments in place of the type parameters, which are of `fcTy`. -/
theorem fc_ctor {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty} {bd : Id → Bool}
    (hT : fcTy ss (fcSorts cs ss) bd (.ADTType s tps) = true) {c c0 : Id} {fs : List Param}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs)) :
    ∃ s0 tparams, lookup_sort ss s = .Ok (.Sort s0 tparams none none) ∧
      (∀ F ∈ param_types fs, fcTy ss (fcSorts cs ss) (tparams.contains ·) F = true) ∧
      ∃ Fs, ctorTys cs ss s tps c = some Fs ∧ erase_all Fs = (param_types fs).map
        (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))) ∧
      ∀ F ∈ erase_all Fs, fcTy ss (fcSorts cs ss) bd F = true := by
  simp only [fcTy, Bool.and_eq_true, List.contains_iff_mem, fcTys_iff] at hT
  obtain ⟨⟨hs, har⟩, hts⟩ := hT
  have h1 := (fcSorts_ok hs).1
  unfold sortFieldsFc at h1
  split at h1
  · next s0 tparams hl =>
    have hF := List.all_eq_true.mp h1 _ (lookup_ctor_mem' hc)
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at hF
    simp only [sortAr, hl, beq_iff_eq] at har
    have hσ : ∀ x, tparams.contains x = true → ∃ U,
        Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []) x = some U ∧
          fcTy ss (fcSorts cs ss) bd U = true := by
      intro x hx
      rw [Inox.TypeSubst.bindS_bind_types_lookup]
      have key : ∀ (ids : List Id) (Us : List Ty), ids.length = Us.length → x ∈ ids →
          ∃ U ∈ Us, (ids.zip Us).lookup x = some U := by
        intro ids
        induction ids with
        | nil => intro _ _ h; simp at h
        | cons y ids ih =>
          intro Us hlen hm
          cases Us with
          | nil => simp at hlen
          | cons U Us =>
            simp only [List.zip_cons_cons, List.lookup_cons]
            by_cases hxy : x = y
            · subst hxy; exact ⟨U, by simp, by simp⟩
            · have hb : (x == y) = false := by simp [hxy]
              obtain ⟨U', hU, he⟩ := ih Us (by simpa using hlen)
                ((List.mem_cons.mp hm).resolve_left hxy)
              exact ⟨U', by simp [hU], by rw [hb]; exact he⟩
      obtain ⟨U, hU, he⟩ := key tparams tps har (by simpa using hx)
      exact ⟨U, he, hts U hU⟩
    have hsh : ∀ F ∈ param_types fs, fcTy ss (fcSorts cs ss) bd (Inox.TypeSubst.dsubst
        (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps [])) F) = true :=
      fun F hm => fc_dsubst hσ (hF F hm)
    have hFs : erase_all ((param_types fs).map (esubst fun x => (tparams.zip tps).lookup x)) =
        (param_types fs).map (Inox.TypeSubst.dsubst
          (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))) := by
      rw [show (fun x => (tparams.zip tps).lookup x) = Inox.TypeSubst.bindS Inox.TypeSubst.noS
        (bind_types tparams tps []) from
          funext fun x => (Inox.TypeSubst.bindS_bind_types_lookup tparams tps x).symm]
      generalize param_types fs = l at hsh
      induction l with
      | nil => rfl
      | cons F l ih =>
        rw [List.map_cons, List.map_cons, erase_all_cons, ih fun F h => hsh F (.tail _ h), esubst,
          erase_tsubst_dsubst (fun _ => rfl) F, fc_erase (hsh F (.head _))]
    refine ⟨s0, tparams, hl, hF, _, by simp [ctorTys, hc, hl, har], hFs, fun F hm => ?_⟩
    rw [hFs] at hm
    obtain ⟨F0, hm0, rfl⟩ := List.mem_map.mp hm
    exact hsh F0 hm0
  · cases h1

theorem params_fc {PW : Program} (hTW : O.TypingWF PW) {σ : Id → Option Ty}
    {tenv : List TypeBinding} (hE : Inox.TypeSubst.ERc σ tenv) {S : List Id} {bd : Id → Bool}
    {ss : List ADTSort} : ∀ {fs : List Param} {vs : List Value} {w : List Binding},
    (∀ F ∈ param_types fs, fcTy ss S bd F = true) →
    (Inox.Lowered.ParamsTyped O PW (.Env tenv w) vs fs ↔
      List.Forall₂ (fun v T => O.has_type PW (.Env [] []) v T = true) vs
        ((param_types fs).map (Inox.TypeSubst.dsubst σ)))
  | [], [], _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | [], _ :: _, _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | .Param _ _ :: _, [], _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | .Param x F :: fs, v :: vs, w, h => by
    simp only [param_types, List.mem_cons, forall_eq_or_imp] at h
    simp only [Inox.Lowered.ParamsTyped, param_types, List.map_cons, List.forall₂_cons, env_bind]
    rw [params_fc hTW hE h.2]
    have := Inox.TypeSubst.has_type_dsubst_closed (P := PW) hTW.toAnswered hE w [] v F (fc_pair tenv h.1)
    exact and_congr_left fun _ => by rw [show O.has_type PW (.Env tenv w) v F = _ from this]; rfl

theorem tcvla_iff_forall₂ {A : Ask} : ∀ {Ts : List Ty} {xs : List Value},
    TCVLA A P Ts xs ↔ List.Forall₂ (fun v T => TCVA A P T v) xs Ts
  | [], [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | [], _ :: _ | _ :: _, [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | T :: Ts, x :: xs => by
    rw [List.forall₂_cons, ← tcvla_iff_forall₂]
    exact ⟨fun h => by cases h with | cons h t => exact ⟨h, t⟩, fun h => .cons h.1 h.2⟩

theorem tcvl_iff_forall₂ {Ts : List Ty} {xs : List Value} :
    TCVL O P Ts xs ↔ List.Forall₂ (fun v T => TCV O P T v) xs Ts := tcvla_iff_forall₂

/-- The semantics gives a type of `fcTy` exactly the values of type-checked closures. -/
theorem has_type_fc (hO : O.Sound) (hTW : O.TypingWF P) :
    ∀ (s : Nat) (T : Ty) (v : Value) (E : List Binding), sizeOf v < s → Fc P T →
      (O.has_type P (.Env [] E) v T = true ↔ TCV O P T v) := by
  intro s
  induction s with
  | zero => intro T v E h; omega
  | succ s ih =>
    intro T v E hs hT
    cases T
    case TupleType Ts =>
      rw [Inox.Lowered.has_type_tuple hO hTW]
      simp only [Fc, fcTy, fcTys_iff] at hT
      constructor
      · rintro ⟨vs, rfl, h⟩
        simp only [Value.TupleV.sizeOf_spec] at hs
        exact .tuple (tcvl_iff_forall₂.2 ((forall₂_congr_mem fun a ha T hm => ih T a E
          (by have := List.sizeOf_lt_of_mem ha; omega) (hT T hm)).1 h))
      · intro h
        cases h with
        | base h => simp [baseV] at h
        | @tuple _ vs h =>
          simp only [Value.TupleV.sizeOf_spec] at hs
          exact ⟨_, rfl, (forall₂_congr_mem fun a ha T hm => ih T a E
            (by have := List.sizeOf_lt_of_mem ha; omega) (hT T hm)).2 (tcvl_iff_forall₂.1 h)⟩
    case SetType U =>
      rw [Inox.Lowered.has_type_set hO hTW]
      simp only [env_types, Inox.Bridge.resolve_empty hO]
      replace hT : Fc P U := by simpa only [Fc, fcTy] using hT
      constructor
      · rintro ⟨t, xs, rfl, h1, h2, n, h3⟩
        simp only [Value.SetV.sizeOf_spec] at hs
        have : Asked (Ask.admitted O P (.SetType U) (.SetV t xs)) := ⟨n, h3⟩
        exact .set (tcve_iff.2 fun x hx => (ih U x E
          (by have := List.sizeOf_lt_of_mem hx; omega) hT).1 (h2 x hx))
          (storedOk_iff.2 ⟨h1, prims_distinct_of_values hO.toSoundRest h3⟩)
      · intro h
        cases h with
        | base h => simp [baseV] at h
        | @set _ t xs h hok hA =>
          simp only [Value.SetV.sizeOf_spec] at hs
          exact ⟨t, xs, rfl, (storedOk_iff.1 hok).1, fun x hx => (ih U x E
            (by have := List.sizeOf_lt_of_mem hx; omega) hT).2 (tcve_iff.1 h x hx), hA.out⟩
    case MapType K V =>
      rw [Inox.Lowered.has_type_map hO hTW]
      simp only [env_types, Inox.Bridge.resolve_empty hO]
      replace hT : Fc P K ∧ Fc P V := by simpa only [Fc, fcTy, Bool.and_eq_true] using hT
      constructor
      · rintro ⟨k, t, xs, d, rfl, h1, h2, h3, h4, n, h5⟩
        simp only [Value.MapV.sizeOf_spec] at hs
        have : Asked (Ask.admitted O P (.MapType K V) (.MapV k t xs d)) := ⟨n, h5⟩
        refine .map (tcvm_iff.2 fun a b hm => ?_) ((ih V d E (by omega) hT.2).1 h3)
          ⟨storedOk_iff.2 ⟨h1, prims_distinct_of_values hO.toSoundRest h5⟩, h2⟩
        have := List.sizeOf_lt_of_mem hm
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        exact ⟨(ih K a E (by omega) hT.1).1 (h4 a b hm).1, (ih V b E (by omega) hT.2).1 (h4 a b hm).2⟩
      · intro h
        cases h with
        | base h => simp [baseV] at h
        | @map _ _ k t xs d h hd hok hA =>
          simp only [Value.MapV.sizeOf_spec] at hs
          refine ⟨k, t, xs, d, rfl, (storedOk_iff.1 hok.1).1, hok.2, (ih V d E (by omega) hT.2).2 hd,
            fun a b hm => ?_, hA.out⟩
          have hab := tcvm_iff.1 h a b hm
          have := List.sizeOf_lt_of_mem hm
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          exact ⟨(ih K a E (by omega) hT.1).2 hab.1, (ih V b E (by omega) hT.2).2 hab.2⟩
    case ADTType sn tps =>
      obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
      rw [Inox.Lowered.has_type_adt hO hTW]
      have hts : ∀ T ∈ tps, Fc (.Program fns cs ss is eqs ft) T := by
        simp only [Fc, fcTy, Bool.and_eq_true, fcTys_iff] at hT; exact hT.2
      have hes : erase_all tps = tps := erase_all_id fun T h => fc_erase (hts T h)
      have hfld : ∀ {c c0 : Id} {fs : List Param} {vs : List Value} {tparams : List Id},
          (∀ v ∈ vs, sizeOf v < s) → lookup_ctor cs c = .Ok (.Constructor c0 sn fs) →
          (∀ s0, lookup_sort ss sn = .Ok (.Sort s0 tparams none none) → ∃ Fs,
            ctorTys cs ss sn tps c = some Fs ∧
            (Inox.Lowered.ParamsTyped O (.Program fns cs ss is eqs ft)
              (.Env (bind_types tparams tps []) []) vs fs ↔
              TCVL O (.Program fns cs ss is eqs ft) (erase_all Fs) vs)) := by
        intro c c0 fs vs tparams hsz hc s0 hl
        obtain ⟨s1, tparams1, hl1, hF, Fs, hFs, heq, hsh⟩ := fc_ctor hT hc
        rw [show pSs (.Program fns cs ss is eqs ft) = ss from rfl, hl] at hl1
        cases hl1
        refine ⟨Fs, hFs, ?_⟩
        rw [params_fc hTW (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tparams tps
          fun U hU => fc_pair [] (hts U hU)) hF, ← heq, tcvl_iff_forall₂]
        exact forall₂_congr_mem fun a ha T hm => ih T a [] (hsz a ha) (hsh T hm)
      constructor
      · rintro ⟨c, tps', vs, c0, fs, s0, tparams, inv, eq, rfl, hc, hl, rfl, hp, -⟩
        simp only [Value.ADTV.sizeOf_spec] at hs
        obtain ⟨s1, tparams1, hl1, -⟩ := fc_ctor hT hc
        rw [show pSs (.Program fns cs ss is eqs ft) = ss from rfl, hl] at hl1
        cases hl1
        obtain ⟨Fs, hFs, h⟩ := hfld (vs := vs) (fun v hv => by have := List.sizeOf_lt_of_mem hv; omega) hc _ hl
        refine .adt hFs (h.1 hp) (fun he => by simp [sortEq, pSs, hl] at he) ?_
        simp only [env_types, Inox.Bridge.resolve_all_empty hO, hes]
      · intro h
        cases h with
        | base h => simp [baseV] at h
        | @adt _ _ c t vs Fs hFs h heq hta =>
          subst hta
          simp only [Value.ADTV.sizeOf_spec] at hs
          simp only [pCs, pSs] at hFs
          match hk : lookup_ctor cs c, hsr : lookup_sort ss sn with
          | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
            have hF := hFs
            simp only [ctorTys, hk, hsr] at hF
            split at hF
            · rename_i hss
              simp only [Bool.and_eq_true, beq_iff_eq] at hss
              obtain ⟨rfl, -⟩ := hss
              obtain ⟨s1, tparams1, hl1, -⟩ := fc_ctor hT hk
              rw [show pSs (.Program fns cs ss is eqs ft) = ss from rfl, hsr] at hl1
              cases hl1
              obtain ⟨Fs', hFs', h'⟩ :=
                hfld (vs := vs) (fun v hv => by have := List.sizeOf_lt_of_mem hv; omega) hk _ hsr
              rw [hFs] at hFs'
              cases hFs'
              refine ⟨c, _, vs, c', fl, _, _, _, _, rfl, hk, rfl, ?_, h'.2 h, fun f hf => by cases hf⟩
              simp only [env_types, Inox.Bridge.resolve_all_empty hO, hes]
            · cases hF
          | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
          | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hFs
    case TypeParameter x => exact has_type_sh_tcv hO hTW (by simp only [Sh, shTy]) E v
    all_goals first
      | (simp [Fc, fcTy, shPrim] at hT; done)
      | exact has_type_sh_tcv hO hTW (by simpa only [Sh, Fc, shTy, fcTy] using hT) E v

end Inox.Joined
