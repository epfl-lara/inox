/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FoEq
public import Inox.Joined.SameTcv
public import Inox.Joined.Stored
public import Inox.Joined.ScopedTyping
public import Inox.Lowered.TypingOf
public import Inox.TypeSubst
public import Inox.Extensional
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
# Types whose values the semantics types by their shapes

Whether a value has a type of `shTy` goes by the shape of the value alone (`has_type_sh`): the types
hold no functions, no refinements, and no datatypes with invariants, and the elements of sets and the
keys of maps are of types that the semantics compares as values (`keyTy`). The type parameters of
the input are among these types, as nothing replaces them.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The primitive types, whose formats exist. -/
def shPrim : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType => true
  | .BVType _ w => decide (0 < w)
  | .FPType e s => fp_format e s
  | _ => false

/-- The types whose values the semantics compares as values in sets and as keys of maps. -/
def keyTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .TypeParameter _ => true
  | .BVType _ w => decide (0 < w)
  | _ => false

/-- The values of a type of `keyTy` hold no maps. -/
theorem keyTy_foKeys {P : Program} {T : Ty} (h : keyTy T = true) : FoKeys P T := by
  cases T <;> simp only [keyTy, Bool.false_eq_true] at h <;> exact FoKeys.prim trivial

/-- `keyTy`, where the type is no type parameter, or type parameters are free (`fr`), those of no
sort, which no type replaces. -/
def keyTyF (fr : Bool) (T : Ty) : Bool :=
  keyTy T && match T with
    | .TypeParameter _ => fr
    | _ => true

theorem keyTyF_key {fr : Bool} {T : Ty} (h : keyTyF fr T = true) : keyTy T = true := by
  simp only [keyTyF, Bool.and_eq_true] at h; exact h.1

/-- The sort `s` takes `n` type parameters. -/
def sortAr (ss : List ADTSort) (s : Id) (n : Nat) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => tparams.length == n
  | _ => false

mutual
/-- Types of values that the semantics types by their shapes, given the sorts `S` whose fields are
of such types and the type parameters `bd`, free or not (`fr`): primitive types, tuples, sets of
values of `keyTyF`, maps of such keys, and datatypes of the sorts of `S`. -/
def shTy (ss : List ADTSort) (S : List Id) (fr : Bool) (bd : Id → Bool) : Ty → Bool
  | .TypeParameter x => bd x
  | .TupleType Ts => shTys ss S fr bd Ts
  | .SetType T => keyTyF fr T
  | .MapType K V => keyTyF fr K && shTy ss S fr bd V
  | .ADTType s Ts => S.contains s && sortAr ss s Ts.length && shTys ss S fr bd Ts
  | T => shPrim T
/-- `shTy` of each type. -/
def shTys (ss : List ADTSort) (S : List Id) (fr : Bool) (bd : Id → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => shTy ss S fr bd T && shTys ss S fr bd Ts
end

/-- The sort `s` has no invariant and no custom equality, and the fields of its constructors are
of `shTy`, given the sorts `S`. -/
def sortFieldsSh (cs : List Constructor) (ss : List ADTSort) (S : List Id) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams none none) => cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all (shTy ss S false (tparams.contains ·))
  | _ => false

/-- Removes, `k` times, the sorts of `S` whose fields are not of `shTy` given `S`. -/
def shSortsIter (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, S => S
  | k + 1, S => shSortsIter cs ss k (S.filter (sortFieldsSh cs ss S))

/-- `shSortsIter`, which stops where a round removes nothing. -/
def shSortsIterOnce (cs : List Constructor) (ss : List ADTSort) (k : Nat) (E : List Id) : List Id :=
  Inox.Joined.filterIter (sortFieldsSh cs ss) k E

@[csimp] theorem shSortsIter_eq_once : @shSortsIter = @shSortsIterOnce := by
  funext cs ss k E
  exact Inox.Joined.filterIter_eq (g := shSortsIter cs ss) (fun _ => rfl) (fun _ _ => rfl) k E

/-- First-order sorts whose fields are of `shTy` given these sorts: the greatest such set, computed
from all first-order sorts, and checked. -/
def shSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let S := shSortsIter cs ss (ss.length + 1) (foSorts cs ss)
  if S.all (fun s => sortFieldsSh cs ss S s && (foSorts cs ss).contains s) then S else []

variable {O : Oracle} {P : Program}

/-! ## The types -/

/-- The types of `shTy` in the program. -/
abbrev Sh (P : Program) (T : Ty) : Prop :=
  shTy (pSs P) (shSorts (pCs P) (pSs P)) true (fun _ => true) T = true

theorem shSorts_ok {cs : List Constructor} {ss : List ADTSort} {s : Id} (h : s ∈ shSorts cs ss) :
    sortFieldsSh cs ss (shSorts cs ss) s = true ∧ s ∈ foSorts cs ss := by
  unfold shSorts at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hall
    rw [ite_eq_left hall]
    have := List.all_eq_true.mp hall s h
    simpa only [Bool.and_eq_true, List.contains_iff_mem] using this
  · simp at h

theorem shTys_iff {ss : List ADTSort} {S : List Id} {fr : Bool} {bd : Id → Bool} : ∀ {Ts : List Ty},
    shTys ss S fr bd Ts = true ↔ ∀ T ∈ Ts, shTy ss S fr bd T = true
  | [] => by simp [shTys]
  | T :: Ts => by simp [shTys, shTys_iff (Ts := Ts)]

/-- The induction principle of the types of `shTy`. -/
theorem shTy_rec {ss : List ADTSort} {S : List Id} {fr : Bool} {bd : Id → Bool} {motive : Ty → Prop}
    (prim : ∀ T, shPrim T = true → motive T)
    (tp : ∀ x, bd x = true → motive (.TypeParameter x))
    (tuple : ∀ Ts, (∀ T ∈ Ts, motive T) → motive (.TupleType Ts))
    (set : ∀ T, keyTyF fr T = true → motive (.SetType T))
    (map : ∀ K V, keyTyF fr K = true → motive V → motive (.MapType K V))
    (adt : ∀ s Ts, s ∈ S → sortAr ss s Ts.length = true → (∀ T ∈ Ts, motive T) →
      motive (.ADTType s Ts)) :
    ∀ (n : Nat) (T : Ty), sizeOf T < n → shTy ss S fr bd T = true → motive T
  | 0, _, hn, _ => by omega
  | n + 1, T, hn, h => by
    have ih := shTy_rec prim tp tuple set map adt n
    cases T
    case TypeParameter x => exact tp x (by simpa only [shTy] using h)
    case TupleType Ts =>
      simp only [shTy, shTys_iff] at h
      simp only [Ty.TupleType.sizeOf_spec] at hn
      exact tuple Ts fun T hT => ih T (by have := List.sizeOf_lt_of_mem hT; omega) (h T hT)
    case SetType T => exact set T (by simpa only [shTy] using h)
    case MapType K V =>
      simp only [shTy, Bool.and_eq_true] at h
      simp only [Ty.MapType.sizeOf_spec] at hn
      exact map K V h.1 (ih V (by omega) h.2)
    case ADTType s Ts =>
      simp only [shTy, Bool.and_eq_true, shTys_iff, List.contains_iff_mem] at h
      simp only [Ty.ADTType.sizeOf_spec] at hn
      exact adt s Ts h.1.1 h.1.2 fun T hT =>
        ih T (by have := List.sizeOf_lt_of_mem hT; omega) (h.2 T hT)
    all_goals first
      | exact prim _ (by simpa only [shTy] using h)

section Sh
variable {ss : List ADTSort} {S : List Id} {fr : Bool} {bd : Id → Bool}

theorem sh_fo {cs : List Constructor} : ∀ {T : Ty}, shTy ss (shSorts cs ss) fr bd T = true →
    foTy ss (foSorts cs ss) T = true := by
  intro T h
  refine shTy_rec (motive := fun T => foTy ss (foSorts cs ss) T = true) ?_ ?_ ?_ ?_ ?_ ?_ _ T
    (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, foTy]
  · intro x _; simp [foTy]
  · intro Ts h; simp only [foTy, foTys_all]; exact h
  · intro T h; replace h := keyTyF_key h; cases T <;> simp_all [keyTy, foTy]
  · intro K V hK hV; replace hK := keyTyF_key hK
    simp only [foTy, hV, Bool.and_true]; cases K <;> simp_all [keyTy, foTy]
  · intro s Ts hs _ h
    obtain ⟨h1, h2⟩ := shSorts_ok hs
    simp only [foTy, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, foTys_all]
    refine ⟨⟨?_, h2⟩, h⟩
    unfold sortFieldsSh at h1
    split at h1
    · next hl => simp [sortEq, hl]
    · cases h1

theorem erase_all_id : ∀ {Ts : List Ty}, (∀ T ∈ Ts, erase T = T) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    rw [erase_all_cons, h T (.head _), erase_all_id fun U hU => h U (.tail _ hU)]

theorem sh_erase {T : Ty} (h : shTy ss S fr bd T = true) : erase T = T := by
  refine shTy_rec (motive := fun T => erase T = T) ?_ ?_ ?_ ?_ ?_ ?_ _ T (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, erase]
  · intro x _; simp [erase]
  · intro Ts h; simp only [erase, erase_all_id h]
  · intro T h; replace h := keyTyF_key h; cases T <;> simp_all [keyTy, erase]
  · intro K V hK hV; replace hK := keyTyF_key hK; simp only [erase, hV]; cases K <;> simp_all [keyTy, erase]
  · intro s Ts _ _ h; simp only [erase, erase_all_id h]

theorem dsubsts_length (σ : Id → Option Ty) : ∀ Ts : List Ty,
    (Inox.TypeSubst.dsubsts σ Ts).length = Ts.length
  | [] => rfl
  | _ :: Ts => by simp [Inox.TypeSubst.dsubsts, dsubsts_length σ Ts]

theorem mem_dsubsts {σ : Id → Option Ty} {U : Ty} : ∀ {Ts : List Ty},
    U ∈ Inox.TypeSubst.dsubsts σ Ts → ∃ T ∈ Ts, U = Inox.TypeSubst.dsubst σ T
  | [], h => by simp [Inox.TypeSubst.dsubsts] at h
  | T :: Ts, h => by
    simp only [Inox.TypeSubst.dsubsts, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨T, .head _, rfl⟩
    · obtain ⟨T', hT, h⟩ := mem_dsubsts h; exact ⟨T', .tail _ hT, h⟩

/-- Types of `shTy` keep to it where their type parameters are replaced by such types. -/
theorem sh_dsubst {fr' : Bool} {bd' : Id → Bool} {σ : Id → Option Ty}
    (hσ : ∀ x, bd x = true → ∃ U, σ x = some U ∧ shTy ss S fr' bd' U = true) {T : Ty}
    (h : shTy ss S false bd T = true) : shTy ss S fr' bd' (Inox.TypeSubst.dsubst σ T) = true := by
  refine shTy_rec (motive := fun T => shTy ss S fr' bd' (Inox.TypeSubst.dsubst σ T) = true)
    ?_ ?_ ?_ ?_ ?_ ?_ _ T (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, Inox.TypeSubst.dsubst, shTy]
  · intro x hx
    obtain ⟨U, h1, h2⟩ := hσ x hx
    simpa only [Inox.TypeSubst.dsubst, h1] using h2
  · intro Ts h
    simp only [Inox.TypeSubst.dsubst, shTy, shTys_iff]
    intro U hU
    obtain ⟨T, hT, rfl⟩ := mem_dsubsts hU
    exact h T hT
  · intro T h; cases T <;> simp_all [keyTyF, keyTy, Inox.TypeSubst.dsubst, shTy]
  · intro K V hK hV
    simp only [Inox.TypeSubst.dsubst, shTy, hV, Bool.and_true]
    cases K <;> simp_all [keyTyF, keyTy, Inox.TypeSubst.dsubst]
  · intro s Ts hs ha h
    simp only [Inox.TypeSubst.dsubst, shTy, dsubsts_length, ha, Bool.and_true, Bool.and_eq_true,
      shTys_iff, List.contains_iff_mem]
    refine ⟨hs, fun U hU => ?_⟩
    obtain ⟨T, hT, rfl⟩ := mem_dsubsts hU
    exact h T hT

/-- Types of `shTy` read no variables. -/
theorem sh_closed (z : Id) {T : Ty} (h : shTy ss S fr bd T = true) : occurs_free_type z T = false := by
  have hl : ∀ Ts : List Ty, (∀ T ∈ Ts, occurs_free_type z T = false) →
      occurs_free_types z Ts = false := by
    intro Ts
    induction Ts with
    | nil => intro _; simp [occurs_free_types]
    | cons T Ts ih =>
      intro h
      simp only [occurs_free_types, h T (.head _), ih fun U hU => h U (.tail _ hU), Bool.or_false]
  refine shTy_rec (motive := fun T => occurs_free_type z T = false) ?_ ?_ ?_ ?_ ?_ ?_ _ T
    (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, occurs_free_type]
  · intro x _; simp [occurs_free_type]
  · intro Ts h; simp only [occurs_free_type, hl Ts h]
  · intro T h; replace h := keyTyF_key h; cases T <;> simp_all [keyTy, occurs_free_type]
  · intro K V hK hV; replace hK := keyTyF_key hK
    simp only [occurs_free_type, hV, Bool.or_false]; cases K <;> simp_all [keyTy, occurs_free_type]
  · intro s Ts _ _ h; simp only [occurs_free_type, hl Ts h]

theorem sh_pair (tenv : List TypeBinding) {T : Ty} (h : shTy ss S fr bd T = true) :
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
    exact absurd hf.2.2.1 (by simp [sh_closed x h])

end Sh

/-! ## Values of the types -/

theorem keyTy_val {T : Ty} (hT : keyTy T = true) {v : Value} {cs : List Constructor}
    {ss : List ADTSort} (h : valTy cs ss T v = true) :
    canonD v = v ∧ eq_prim v = true := by
  cases T <;> simp only [keyTy, Bool.false_eq_true] at hT <;> cases v <;>
    simp_all [valTy, baseV, canonD, eq_prim]

/-- Values that the semantics compares as values are distinct where `prims_distinct` finds them
so. -/
theorem prims_nodup_iff {xs : List Value} (h : ∀ x ∈ xs, eq_prim x = true) :
    prims_distinct xs = true ↔ xs.Nodup := by
  rw [prims_distinct_iff]
  exact ⟨fun hp => hp.imp_of_mem fun ha _ hne => hne (h _ ha), fun hp => hp.imp (S := fun a b => eq_prim a = true → a ≠ b) fun hne _ => hne⟩

theorem distinct_key (hO : O.Sound) {n : Int} {T : Ty} (hT : keyTy T = true) (hF : FoTy P T) :
    ∀ {xs : List Value}, (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) →
      (distinct_values O P n xs = .Ok true ↔ xs.Nodup)
  | [], _ => by simp [distinct_values]
  | x :: xs, h => by
    have ih := distinct_key hO (n := n) hT hF fun y hy => h y (.tail _ hy)
    classical
    have hx := h x (.head _)
    have hc : contains_function x = false := fo_no_closure hF hx
    have hs : O.set_contains P n xs x = .Ok (decide (x ∈ xs)) := by
      rw [set_contains_c hO.toSoundRest fun y hy =>
        value_eq_canonD hO.toSoundRest hF (keyTy_foKeys hT) (h y (.tail _ hy)) hx]
      congr 1
      rw [decide_eq_decide]
      constructor
      · rintro ⟨y, hy, he⟩
        rw [(keyTy_val hT (h y (.tail _ hy))).1, (keyTy_val hT hx).1] at he
        exact he ▸ hy
      · exact fun hm => ⟨x, hm, rfl⟩
    simp only [distinct_values, without_functions_eq fun y hy => fo_no_closure hF (h y (.tail _ hy)),
      hc, hs, Bool.false_eq_true, dite_false, List.nodup_cons]
    by_cases hm : x ∈ xs
    · simp [hm]
    · simp [hm, ih]

theorem map_keys_eq : ∀ es : List MapEntry, map_keys es = es.map entryKey
  | [] => rfl
  | .MapEntry k v :: es => by simp [map_keys, entryKey, map_keys_eq es]

/-- The fields of a constructor at type arguments of `shTy`: the types of the fields with the type
arguments in place of the type parameters, which are of `shTy`. -/
theorem sh_ctor {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty} {bd : Id → Bool}
    (hT : shTy ss (shSorts cs ss) fr bd (.ADTType s tps) = true) {c c0 : Id} {fs : List Param}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs)) :
    ∃ s0 tparams, lookup_sort ss s = .Ok (.Sort s0 tparams none none) ∧
      (∀ F ∈ param_types fs, shTy ss (shSorts cs ss) false (tparams.contains ·) F = true) ∧
      ∃ Fs, ctorTys cs ss s tps c = some Fs ∧ erase_all Fs = (param_types fs).map
        (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))) ∧
      ∀ F ∈ erase_all Fs, shTy ss (shSorts cs ss) fr bd F = true := by
  simp only [shTy, Bool.and_eq_true, List.contains_iff_mem, shTys_iff] at hT
  obtain ⟨⟨hs, har⟩, hts⟩ := hT
  have h1 := (shSorts_ok hs).1
  unfold sortFieldsSh at h1
  split at h1
  · next s0 tparams hl =>
    have hF := List.all_eq_true.mp h1 _ (lookup_ctor_mem' hc)
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at hF
    simp only [sortAr, hl, beq_iff_eq] at har
    have hσ : ∀ x, tparams.contains x = true → ∃ U,
        Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []) x = some U ∧
          shTy ss (shSorts cs ss) fr bd U = true := by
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
    have hsh : ∀ F ∈ param_types fs, shTy ss (shSorts cs ss) fr bd (Inox.TypeSubst.dsubst
        (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps [])) F) = true :=
      fun F hm => sh_dsubst hσ (hF F hm)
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
          erase_tsubst_dsubst (fun _ => rfl) F, sh_erase (hsh F (.head _))]
    refine ⟨s0, tparams, hl, hF, _, by simp [ctorTys, hc, hl, har], hFs, fun F hm => ?_⟩
    rw [hFs] at hm
    obtain ⟨F0, hm0, rfl⟩ := List.mem_map.mp hm
    exact hsh F0 hm0
  · cases h1

/-! ## Typing goes by the shape -/

theorem params_sh {PW : Program} (hTW : O.TypingWF PW) {σ : Id → Option Ty}
    {tenv : List TypeBinding} (hE : Inox.TypeSubst.ERc σ tenv) {S : List Id} {fr : Bool} {bd : Id → Bool}
    {ss : List ADTSort} : ∀ {fs : List Param} {vs : List Value} {w : List Binding},
    (∀ F ∈ param_types fs, shTy ss S fr bd F = true) →
    (Inox.Lowered.ParamsTyped O PW (.Env tenv w) vs fs ↔
      List.Forall₂ (fun v T => O.has_type PW (.Env [] []) v T = true) vs
        ((param_types fs).map (Inox.TypeSubst.dsubst σ)))
  | [], [], _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | [], _ :: _, _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | .Param _ _ :: _, [], _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | .Param x F :: fs, v :: vs, w, h => by
    simp only [param_types, List.mem_cons, forall_eq_or_imp] at h
    simp only [Inox.Lowered.ParamsTyped, param_types, List.map_cons, List.forall₂_cons, env_bind]
    rw [params_sh hTW hE h.2]
    have := Inox.TypeSubst.has_type_dsubst_closed (P := PW) hTW.toAnswered hE w [] v F (sh_pair tenv h.1)
    exact and_congr_left fun _ => by rw [show O.has_type PW (.Env tenv w) v F = _ from this]; rfl

theorem valTys_values_iff {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty} {xs : List Value},
    valTys cs ss Ts xs = true ↔ List.Forall₂ (fun v T => valTy cs ss T v = true) xs Ts
  | [], [] => by simp [valTys]
  | [], _ :: _ | _ :: _, [] => by simp [valTys]
  | T :: Ts, x :: xs => by simp [valTys, valTys_values_iff (Ts := Ts)]

theorem forall₂_congr_mem {α β : Type} {R R' : α → β → Prop} : ∀ {l : List α} {l' : List β},
    (∀ a ∈ l, ∀ b ∈ l', R a b ↔ R' a b) → (List.Forall₂ R l l' ↔ List.Forall₂ R' l l')
  | [], [], _ => by simp
  | [], _ :: _, _ | _ :: _, [], _ => by simp
  | a :: l, b :: l', h => by
    rw [List.forall₂_cons, List.forall₂_cons, h a (.head _) b (.head _),
      forall₂_congr_mem fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)]

theorem prim_has_type_eq {T : Ty} (hT : shPrim T = true) (v : Value) :
    prim_has_type v T = baseV T v := by
  cases T <;> simp only [shPrim, Bool.false_eq_true, decide_eq_true_eq] at hT <;> cases v <;>
    simp only [prim_has_type, baseV, value_in_range]
  · rename_i s w s' w' x
    by_cases h1 : s = s' <;> by_cases h2 : w = w' <;> simp_all
  · rename_i e m e' m' x
    by_cases h1 : e = e' <;> by_cases h2 : m = m' <;> simp only [h1, h2, decide_true, decide_false,
      beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.and_false, beq_eq_false_iff_ne.mpr,
      ne_eq, not_false_eq_true]
    subst h1 h2
    simp only [fp_bits_ok, hT, Bool.true_and, eq_comm (a := x)]

/-- The semantics gives a type of `shTy` exactly the values of its shape. -/
theorem has_type_sh (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hTP : O.TypingWF P) :
    ∀ (s : Nat) (T : Ty) (v : Value) (E : List Binding), sizeOf v < s → Sh P T →
      (O.has_type P (.Env [] E) v T = true ↔ valTy (pCs P) (pSs P) T v = true) := by
  intro s
  induction s with
  | zero => intro T v E h; omega
  | succ s ih =>
    intro T v E hs hT
    cases T
    case TupleType Ts =>
      rw [Inox.Lowered.has_type_tuple hO hTW]
      simp only [Sh, shTy, shTys_iff] at hT
      constructor
      · rintro ⟨vs, rfl, h⟩
        simp only [Value.TupleV.sizeOf_spec] at hs
        simp only [valTy, valTys_values_iff]
        exact (forall₂_congr_mem fun a ha T hm => ih T a E
          (by have := List.sizeOf_lt_of_mem ha; omega) (hT T hm)).1 h
      · intro h
        cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
        simp only [Value.TupleV.sizeOf_spec] at hs
        exact ⟨_, rfl, (forall₂_congr_mem fun a ha T hm => ih T a E
          (by have := List.sizeOf_lt_of_mem ha; omega) (hT T hm)).2 (valTys_values_iff.1 h)⟩
    case SetType U =>
      rw [Inox.Lowered.has_type_set hO hTW]
      simp only [Sh, shTy] at hT
      have hU : Sh P U := by cases U <;> simp_all [keyTyF, keyTy, Sh, shTy, shPrim]
      have key : ∀ t xs, sizeOf (Value.SetV t xs) < s + 1 →
          ((erase t = erase (O.resolve [] U) ∧ (∀ x ∈ xs, O.has_type P (.Env [] E) x U = true) ∧
            ∃ fuel, distinct_values O P fuel xs = .Ok true) ↔
          valTy (pCs P) (pSs P) (.SetType U) (.SetV t xs) = true) := by
        intro t xs hs
        simp only [Value.SetV.sizeOf_spec] at hs
        have he : ∀ x ∈ xs, (O.has_type P (.Env [] E) x U = true ↔ valTy (pCs P) (pSs P) U x = true) :=
          fun x hx => ih U x E (by have := List.sizeOf_lt_of_mem hx; omega) hU
        simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq, valAll_iff,
          Inox.Bridge.resolve_empty hO]
        rw [forall₂_congr he]
        constructor
        · rintro ⟨h1, h2, n, h3⟩
          exact ⟨h2, h1, (prims_nodup_iff fun x hx => (keyTy_val (keyTyF_key hT) (h2 x hx)).2).2
            ((distinct_key hO (keyTyF_key hT) (sh_fo hU) h2).1 h3)⟩
        · rintro ⟨h2, h1, h3⟩
          exact ⟨h1, h2, 0, (distinct_key hO (keyTyF_key hT) (sh_fo hU) h2).2
            ((prims_nodup_iff fun x hx => (keyTy_val (keyTyF_key hT) (h2 x hx)).2).1 h3)⟩
      constructor
      · rintro ⟨t, xs, rfl, h⟩; exact (key t xs hs).1 h
      · intro h
        cases v
        case SetV t xs => exact ⟨t, xs, rfl, (key t xs hs).2 h⟩
        all_goals simp [valTy, baseV] at h
    case MapType K V =>
      rw [Inox.Lowered.has_type_map hO hTW]
      simp only [Sh, shTy, Bool.and_eq_true] at hT
      have hK : Sh P K := by
        have := hT.1; cases K <;> simp_all [keyTyF, keyTy, Sh, shTy, shPrim]
      have key : ∀ k t xs d, sizeOf (Value.MapV k t xs d) < s + 1 →
          ((erase k = erase (O.resolve [] K) ∧ erase t = erase (O.resolve [] V) ∧
            O.has_type P (.Env [] E) d V = true ∧ (∀ a b, MapEntry.MapEntry a b ∈ xs →
              O.has_type P (.Env [] E) a K = true ∧ O.has_type P (.Env [] E) b V = true) ∧
            ∃ fuel, distinct_values O P fuel (map_keys xs) = .Ok true) ↔
          valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t xs d) = true) := by
        intro k t xs d hs
        simp only [Value.MapV.sizeOf_spec] at hs
        have he : (∀ a b, MapEntry.MapEntry a b ∈ xs →
            O.has_type P (.Env [] E) a K = true ∧ O.has_type P (.Env [] E) b V = true) ↔
            valMap (pCs P) (pSs P) K V xs = true := by
          rw [valMap_iff]
          constructor
          · rintro h ⟨a, b⟩ hm
            have := List.sizeOf_lt_of_mem hm
            simp only [MapEntry.MapEntry.sizeOf_spec] at this
            exact ⟨(ih K a E (by omega) hK).1 (h a b hm).1, (ih V b E (by omega) hT.2).1 (h a b hm).2⟩
          · intro h a b hm
            have := List.sizeOf_lt_of_mem hm
            simp only [MapEntry.MapEntry.sizeOf_spec] at this
            exact ⟨(ih K a E (by omega) hK).2 (h _ hm).1, (ih V b E (by omega) hT.2).2 (h _ hm).2⟩
        simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq,
          Inox.Bridge.resolve_empty hO]
        rw [he, ih V d E (by omega) hT.2]
        have hk : valMap (pCs P) (pSs P) K V xs = true →
            ∀ x ∈ map_keys xs, valTy (pCs P) (pSs P) K x = true := by
          intro h x hx
          rw [map_keys_eq] at hx
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          exact (valMap_iff.1 h e he).1
        constructor
        · rintro ⟨h1, h2, h3, h4, n, h5⟩
          exact ⟨⟨⟨h4, h3⟩, h1, (prims_nodup_iff fun x hx => (keyTy_val (keyTyF_key hT.1) (hk h4 x hx)).2).2
            ((distinct_key hO (keyTyF_key hT.1) (sh_fo hK) (hk h4)).1 h5)⟩, h2⟩
        · rintro ⟨⟨⟨h4, h3⟩, h1, h5⟩, h2⟩
          exact ⟨h1, h2, h3, h4, 0, (distinct_key hO (keyTyF_key hT.1) (sh_fo hK) (hk h4)).2
            ((prims_nodup_iff fun x hx => (keyTy_val (keyTyF_key hT.1) (hk h4 x hx)).2).1 h5)⟩
      constructor
      · rintro ⟨k, t, xs, d, rfl, h⟩; exact (key k t xs d hs).1 h
      · intro h
        cases v
        case MapV k t xs d => exact ⟨k, t, xs, d, rfl, (key k t xs d hs).2 h⟩
        all_goals simp [valTy, baseV] at h
    case ADTType sn tps =>
      obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
      rw [Inox.Lowered.has_type_adt hO hTW]
      have hts : ∀ T ∈ tps, Sh (.Program fns cs ss is eqs ft) T := by
        simp only [Sh, shTy, Bool.and_eq_true, shTys_iff] at hT; exact hT.2
      have hes : erase_all tps = tps := erase_all_id fun T h => sh_erase (hts T h)
      have hfld : ∀ {c c0 : Id} {fs : List Param} {vs : List Value} {tparams : List Id},
          (∀ v ∈ vs, sizeOf v < s) → lookup_ctor cs c = .Ok (.Constructor c0 sn fs) →
          (∀ s0, lookup_sort ss sn = .Ok (.Sort s0 tparams none none) → ∃ Fs,
            ctorTys cs ss sn tps c = some Fs ∧
            (Inox.Lowered.ParamsTyped O (.Program fns cs ss is eqs ft)
              (.Env (bind_types tparams tps []) []) vs fs ↔ valTys cs ss (erase_all Fs) vs = true)) := by
        intro c c0 fs vs tparams hsz hc s0 hl
        obtain ⟨s1, tparams1, hl1, hF, Fs, hFs, heq, hsh⟩ := sh_ctor hT hc
        rw [show pSs (.Program fns cs ss is eqs ft) = ss from rfl, hl] at hl1
        cases hl1
        refine ⟨Fs, hFs, ?_⟩
        rw [params_sh hTP (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tparams tps
          fun U hU => sh_pair [] (hts U hU)) hF, ← heq, valTys_values_iff]
        exact forall₂_congr_mem fun a ha T hm => ih T a [] (hsz a ha) (hsh T hm)
      constructor
      · rintro ⟨c, tps', vs, c0, fs, s0, tparams, inv, eq, rfl, hc, hl, rfl, hp, -⟩
        simp only [Value.ADTV.sizeOf_spec] at hs
        obtain ⟨s1, tparams1, hl1, -⟩ := sh_ctor hT hc
        rw [show pSs (.Program fns cs ss is eqs ft) = ss from rfl, hl] at hl1
        cases hl1
        obtain ⟨Fs, hFs, h⟩ := hfld (vs := vs) (fun v hv => by have := List.sizeOf_lt_of_mem hv; omega) hc _ hl
        simp only [valTy, pCs, pSs, hFs, env_types, Inox.Bridge.resolve_all_empty hO, hes,
          decide_true, Bool.true_and]
        exact h.1 hp
      · intro h
        cases v
        case ADTV c t vs =>
          simp only [Value.ADTV.sizeOf_spec] at hs
          simp only [valTy, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, h⟩ := h
          split at h
          · next Fs hFs =>
            simp only [pCs, pSs] at hFs h
            match hk : lookup_ctor cs c, hsr : lookup_sort ss sn with
            | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
              have hF := hFs
              simp only [ctorTys, hk, hsr] at hF
              split at hF
              · rename_i hss
                simp only [Bool.and_eq_true, beq_iff_eq] at hss
                obtain ⟨rfl, -⟩ := hss
                obtain ⟨s1, tparams1, hl1, -⟩ := sh_ctor hT hk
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
          · simp at h
        all_goals simp [valTy, baseV] at h
    case TypeParameter x =>
      rw [Inox.Lowered.has_type_tparam_free hO hTW (by simp [env_types, lookup_type])]
      cases v <;> simp [valTy, baseV, eq_comm]
    all_goals first
      | (simp [Sh, shTy, shPrim] at hT; done)
      | (rw [hO.has_type _ _ _ _ (by wf_leaf)]
         have hp := prim_has_type_eq (by simpa only [Sh, shTy] using hT) v
         simp only [hp]
         cases v <;> simp [valTy])

/-- The values of the shape of a type of `shTy` are those of type-checked closures of it. -/
theorem tcv_of_sh (hO : O.Sound) : ∀ (s : Nat) (T : Ty) (v : Value), sizeOf v < s → Sh P T →
    valTy (pCs P) (pSs P) T v = true → TCV O P T v := by
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs : List Value), (∀ x ∈ xs, sizeOf x < s) → (∀ T ∈ Ts, Sh P T) →
        valTys (pCs P) (pSs P) Ts xs = true → TCVL O P Ts xs := by
      intro Ts
      induction Ts with
      | nil => intro xs _ _ h; cases xs <;> simp only [valTys, Bool.false_eq_true] at h; exact .nil
      | cons U Us ihs =>
        intro xs hs hF h
        cases xs <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at h
        exact .cons (ih U _ (hs _ List.mem_cons_self) (hF _ (.head _)) h.1)
          (ihs _ (fun z hz => hs z (List.mem_cons_of_mem _ hz)) (fun T hT => hF T (.tail _ hT)) h.2)
    have key : ∀ {U : Ty}, keyTy U = true → Sh P U := fun {U} hU => by
      cases U <;> simp_all [keyTy, Sh, shTy, shPrim]
    have dist : ∀ {U : Ty} {xs : List Value}, keyTy U = true →
        (∀ x ∈ xs, valTy (pCs P) (pSs P) U x = true) → prims_distinct xs = true →
        ∃ n, distinct_values O P n xs = .Ok true := fun hU h hd =>
      ⟨0, (distinct_key hO hU (sh_fo (key hU)) h).2 ((prims_nodup_iff fun x hx => (keyTy_val hU (h x hx)).2).1 hd)⟩
    intro T v hs hT h
    cases T
    case TupleType Ts =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [Sh, shTy, shTys_iff] at hT
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact .tuple (hl Ts _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h)
    case ADTType sn tps =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [Value.ADTV.sizeOf_spec] at hs
      split at h
      · rename_i Fs hFs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hF := hFs
        unfold ctorTys at hF
        split at hF
        rotate_left
        · cases hF
        next hk _ =>
        split at hF
        rotate_left
        · cases hF
        next hss =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hss
        obtain ⟨rfl, -⟩ := hss
        obtain ⟨_, _, hsr, -, Fs', hFs', -, hsh⟩ := sh_ctor hT hk
        cases hFs.symm.trans hFs'
        exact .adt hFs (hl _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hsh h.2)
          (fun he => by simp [sortEq, hsr] at he) h.1
      · simp at h
    case SetType U =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [Sh, shTy] at hT
      simp only [Value.SetV.sizeOf_spec] at hs
      simp only [Bool.and_eq_true] at h
      have hv := valAll_iff.mp h.1
      exact .set (hA := ⟨dist (keyTyF_key hT) hv (storedOk_iff.mp h.2).2⟩) (tcve_iff.2 fun x hx =>
        ih U x (by have := List.sizeOf_lt_of_mem hx; omega) (key (keyTyF_key hT)) (hv x hx)) h.2
    case MapType K V =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [Sh, shTy, Bool.and_eq_true] at hT
      simp only [Value.MapV.sizeOf_spec] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hv := valMap_iff.mp h.1.1.1
      have hk := dist (keyTyF_key hT.1) (fun x hx => by
        rw [map_keys_eq] at hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact (hv e he).1) (storedOk_iff.mp h.1.2).2
      refine .map (hA := ⟨hk⟩) (tcvm_iff.2 ?_) (ih V _ (by omega) hT.2 h.1.1.2) ⟨h.1.2, h.2⟩
      · intro a b hm
        have := List.sizeOf_lt_of_mem hm
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        exact ⟨ih K a (by omega) (key (keyTyF_key hT.1)) (hv _ hm).1, ih V b (by omega) hT.2 (hv _ hm).2⟩
    all_goals first
      | (simp [Sh, shTy, shPrim] at hT; done)
      | exact .base (by simpa only [valTy] using h)

/-- `tcv_of_sh`, position by position, of values of type-checked closures of any kind. -/
theorem tcvl_sh (hO : O.Sound) {A : Ask} : ∀ {Ts : List Ty} {xs : List Value},
    (∀ T ∈ Ts, Sh P T) → TCVLA A P Ts xs → TCVL O P Ts xs
  | _, _, _, .nil => .nil
  | _, _, hT, .cons h t => .cons (tcv_of_sh hO _ _ _ (Nat.lt_succ_self _) (hT _ (.head _)) (tcv_valTy h))
      (tcvl_sh hO (fun T hm => hT T (.tail _ hm)) t)

/-- The semantics gives a type of `shTy` exactly the values of type-checked closures. -/
theorem has_type_sh_tcv (hO : O.Sound) (hTW : O.TypingWF P) {T : Ty} (hT : Sh P T)
    (E : List Binding) (v : Value) : O.has_type P (.Env [] E) v T = true ↔ TCV O P T v :=
  (has_type_sh hO hTW hTW _ T v E (Nat.lt_succ_self _) hT).trans
    ⟨tcv_of_sh hO _ _ _ (Nat.lt_succ_self _) hT, tcv_valTy⟩

end Inox.Joined
