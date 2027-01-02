/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CallArgs
public import Inox.Joined.Applications
public import Inox.TypedTerms.Values
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Selections from constant maps

Logos doesn't read the constant arrays of SMT-LIB: the checker makes them calls of a function that it
declares (`Inox.Opaque`), and the steps of a proof that select from one steps that it trusts. The
graph answers these calls with the constant maps (`Inox.Lowered.ConstOk`), so that the selections
from them give their values. Those from the maps that stores build from them give the value that is stored
at the key, or the one of the constant map (`readStores`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- The terms `m` and `i` are a map and a value that isn't a regular expression, which Logos compares by the
strings that they match. -/
def mapAndKey (m i : SmtTerm) : Bool :=
  (__smtx_typeof m matches .Map _ _) && !(__smtx_typeof i matches .None | .RegLan)

/-- The selections of the key `i` from the map `z`, which stores build from a map whose selections `base`
gives: each a value with conditions of which one holds unless it is that value. -/
def readStores (i : SmtTerm) (base : SmtTerm → List (List SmtTerm × SmtTerm)) :
    SmtTerm → List (List SmtTerm × SmtTerm)
  | .store m k v =>
    if mapAndKey m i then
      match readStores i base m with
      | [] => []
      | ways => ([.not (.eq i k)], v) :: ways.map fun (N, a) => (.eq i k :: N, a)
    else []
  | z => base z

/-- The key `i` of a select of a constant map of the keys `K` is of their sort where it is finite:
a table of every key of a finite sort has the constant at the keys of that sort only. -/
def constKeyOk (D : List Data) : Option (Ty × Ty) → SmtTerm → Bool
  | some (K, _), i => !finKey (trT D (erase K)) || decide (__smtx_typeof i = trT D (erase K))
  | none, _ => false

/-- The lookup of a constant map of Logos at a key of the sort of its keys, where these are finite,
or at any key otherwise, is its constant. -/
theorem mapV_const_lookup {T : SmtType} (d : SmtValue) {x : SmtValue}
    (hx : finKey T = true → x ∈ Bridge.keysOf T) : __smtx_map_lookup (mapV T d []) x = d := by
  cases hT : finKey T
  · rw [mapV_inf hT, mapOf_lookup_any]; rfl
  · rw [mapV_fin hT, tableOf, mapOf_lookup_any, lookupE_tableEs]
    simp only [hx hT, ↓reduceIte, lookupE]

/-- The value of the selections from the constant map `z` of the query, with the conditions of `V` of which one
holds unless this value is one of Inox. -/
def constValue (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (i : SmtTerm) :
    SmtTerm → List (List SmtTerm × SmtTerm)
  | .Apply (.UConst g T) a => (sigsR r).filterMap fun s =>
    match s.params.map Prod.snd with
    | [B] =>
      if (L.mapConsts R s.name).isSome && constKeyOk (dataOf r) (L.mapConsts R s.name) i &&
          !s.prop && decide (nm s.name = g) &&
          decide ((s.toDef (dataOf r)).ty = T) then (V.vals B a).map fun N => (N, a)
      else none
    | _ => none
  | _ => []

/-- The equations of the selections among the subterms of `ts` from the constant maps of the query, and from
those that stores build from these (`readStores`), with their values, each unless one of its conditions
holds. The conditions on literals that hold in no model are left out. -/
def constSelects (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (ts : List SmtTerm) :
    List SmtTerm :=
  ((ts.flatMap subterms).flatMap fun
    | .select z i => (readStores i (constValue R r L V i) z).filterMap fun (N, a) =>
      let t := orAll (N.filter (!refuted ·)) (.eq (.select z i) a)
      if __smtx_typeof t = .Bool then some t else none
    | _ => []).eraseDups

theorem constSelects_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (V : ValSig) (ts : List SmtTerm) :
    constSelects { R with interps := is } r L V ts = constSelects R r L V ts := rfl

/-- What `readStores` gives of a map holds in a model where what `base` gives of the map that it is built from
does. -/
theorem readStores_ok (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {i : SmtTerm}
    {base : SmtTerm → List (List SmtTerm × SmtTerm)}
    (hb : ∀ z, ∀ q ∈ base z, (∃ g ∈ q.1, __smtx_model_eval M g = .Boolean true) ∨
      __smtx_model_eval M (.select z i) = __smtx_model_eval M q.2) (z : SmtTerm) :
    ∀ q ∈ readStores i base z, (∃ g ∈ q.1, __smtx_model_eval M g = .Boolean true) ∨
      __smtx_model_eval M (.select z i) = __smtx_model_eval M q.2 := by
  fun_induction readStores i base z with
  | case1 m k v hm he => exact fun _ h => nomatch h
  | case2 m k v hm hw' ih =>
    simp only [mapAndKey, Bool.and_eq_true, Bool.not_eq_true'] at hm
    obtain ⟨hm, hi⟩ := hm
    obtain ⟨A, B, hT⟩ : ∃ A B, __smtx_typeof m = .Map A B := by
      split at hm
      · next A B h => exact ⟨A, B, h⟩
      · cases hm
    have hi' := eval_eq_veq (a := __smtx_model_eval M i) (fun h => by
      rw [← (hty.1 M i hw fun h => by rw [h] at hi; cases hi).1, h] at hi
      cases hi) (__smtx_model_eval M k)
    obtain ⟨ht, hc⟩ := hty.1 M m hw (by rw [hT]; exact SmtType.noConfusion)
    obtain ⟨mv, hmv⟩ : ∃ mv, __smtx_model_eval M m = .Map mv := map_value_canonical (ht.trans hT)
    rw [hmv] at hc
    simp only [__smtx_value_canonical] at hc
    have hs : __smtx_model_eval M (.select (.store m k v) i) = __smtx_map_lookup
        (__smtx_map_update_aux (__smtx_map_get_default mv) mv (__smtx_model_eval M k)
          (__smtx_model_eval M v)) (__smtx_model_eval M i) := by
      simp only [__smtx_model_eval, hmv, __smtx_model_eval_store, __smtx_map_store,
        __smtx_model_eval_select, __smtx_map_select]
    have hm' : __smtx_model_eval M (.select m i) = __smtx_map_lookup mv (__smtx_model_eval M i) := by
      simp only [__smtx_model_eval, hmv, __smtx_model_eval_select, __smtx_map_select]
    by_cases hki : __smtx_model_eval M k = __smtx_model_eval M i
    · have hq : __smtx_model_eval M (.eq i k) = .Boolean true := by
        rw [__smtx_model_eval.eq_def]
        simp only
        rw [hki]
        exact eval_eq_self _
      intro q hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · refine .inr ?_
        rw [hs, ← hki]
        exact map_lookup_update_aux_same hc
      · obtain ⟨⟨N, a⟩, -, rfl⟩ := List.mem_map.mp hq'
        exact .inl ⟨_, .head _, hq⟩
    · intro q hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · refine .inl ⟨_, .head _, ?_⟩
        simp only [__smtx_model_eval]
        rw [hi']
        simp [native_veq, Ne.symm hki, __smtx_model_eval_not, native_not]
      · obtain ⟨⟨N, a⟩, hNa, rfl⟩ := List.mem_map.mp hq'
        rcases ih _ hNa with ⟨g, hg, h⟩ | h
        · exact .inl ⟨g, .tail _ hg, h⟩
        · refine .inr ?_
          rw [hs, map_lookup_update_aux_other hc (by simp [native_veq, hki]), ← hm']
          exact h
  | case3 m k v hm => exact fun _ h => nomatch h
  | case4 z hz => exact hb z

/-- What `constValue` gives holds in the models that agree with a graph that answers the functions of
the constant maps with these. -/
theorem constValue_ok [FunTyping] {G : Graph} {O : Oracle} {P : Program} {R : InputRead}
    {r : TermSteps} {L : Link} (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    (hcalls : CallsOk G O P (dataOf r) (sigsR r) 2 M)
    (hcs : ∀ g K V, L.mapConsts R g = some (K, V) → G g = some (constG K V))
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) (i z : SmtTerm) :
    ∀ q ∈ constValue R r L V i z, (∃ g ∈ q.1, __smtx_model_eval M g = .Boolean true) ∨
      __smtx_model_eval M (.select z i) = __smtx_model_eval M q.2 := by
  intro q hc
  unfold constValue at hc
  split at hc
  swap
  · cases hc
  next g T a =>
  obtain ⟨s, hsm, hq⟩ := List.mem_filterMap.mp hc
  split at hq
  swap
  · cases hq
  next B hB =>
  split at hq
  swap
  · cases hq
  next hs =>
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨hsc, hck⟩, hsp⟩, rfl⟩, rfl⟩ := hs
  obtain ⟨N, hN, rfl⟩ := Option.map_eq_some_iff.mp hq
  refine (hvals _ _ _ hN).imp_right fun ⟨x, hvt, hvs⟩ => ?_
  obtain ⟨⟨K0, V0⟩, hKV⟩ := Option.isSome_iff_exists.mp hsc
  rw [hKV] at hck
  obtain ⟨K, V, hK, hfc⟩ := constOk_graph (hcs _ _ _ hKV) (A0 := some K0) (fun _ h => by cases h; rfl) x [] []
  obtain rfl := hK K0 rfl
  have happ := hcalls.1 s hsm hsp [] [x] _ (hB ▸ .cons hvt .nil) (hfc 2 (by decide))
  have hz : __smtx_model_eval M (.Apply (.UConst (nm s.name) (s.toDef (dataOf r)).ty) a) =
      trV (dataOf r) (.MapV K V [] x) := by
    rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef (dataOf r)).ty) a)
      = spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) [a] from rfl, eval_spine M _ _ rfl]
    simp only [List.map_cons, List.map_nil, hvs]
    simp only [List.map_cons, List.map_nil] at happ
    exact happ
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [hz, hvs]
  simp only [trV, __smtx_model_eval_select, __smtx_map_select]
  refine mapV_const_lookup _ fun hf => Inox.Bridge.mem_keysOf hf ?_
  simp only [constKeyOk, hf, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hck
  rw [(hty.1 M i hw (by rw [hck]; intro h0; rw [h0] at hf; simp [finKey] at hf)).1, hck]

/-- The equations of `constSelects` hold in the models that agree with a graph that answers the
functions of the constant maps with these. -/
theorem constSelects_hold [FunTyping] {G : Graph} {O : Oracle} {P : Program} {R : InputRead}
    {r : TermSteps} {L : Link} (hty : LogosTyping) {M : SmtModel}
    (hw : model_wf M) (hcalls : CallsOk G O P (dataOf r) (sigsR r) 2 M)
    (hcs : ∀ g K V, L.mapConsts R g = some (K, V) → G g = some (constG K V))
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) (ts : List SmtTerm) :
    ∀ c ∈ constSelects R r L V ts, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold constSelects at hc
  obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hc)
  split at hc
  swap
  · cases hc
  next z i =>
  obtain ⟨⟨N, a⟩, hq, hc⟩ := List.mem_filterMap.mp hc
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hc
  obtain ⟨htb, rfl⟩ := hc
  refine orAll_true hty hw htb ?_
  refine (readStores_ok hty hw (constValue_ok hty hw hcalls hcs hvals i) z _ hq).imp holds_not_refuted fun he => ?_
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [he]
  exact eval_eq_self _

end Inox.Joined
