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
from them give their values.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- The equations of the selections among the subterms of `ts` from the constant maps of the query with
the values of these maps, each unless a condition of `V` says that the value of the map may not be one of
Inox. -/
def constSelects (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (ts : List SmtTerm) :
    List SmtTerm :=
  ((ts.flatMap subterms).flatMap fun
    | .select (.Apply (.UConst g T) a) i => (sigsR r).filterMap fun s =>
      match s.params.map Prod.snd with
      | [B] =>
        if (L.mapConsts R s.name).isSome && !s.prop && decide (nm s.name = g) &&
            decide ((s.toDef (dataOf r)).ty = T) then (V.vals B a).bind fun N =>
          let t := orAll N (.eq (.select (.Apply (.UConst g T) a) i) a)
          if __smtx_typeof t = .Bool then some t else none
        else none
      | _ => none
    | _ => []).eraseDups

theorem constSelects_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (V : ValSig) (ts : List SmtTerm) :
    constSelects { R with interps := is } r L V ts = constSelects R r L V ts := rfl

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
  next g T a i =>
  obtain ⟨s, hsm, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  swap
  · cases hc
  next B hB =>
  split at hc
  swap
  · cases hc
  next hs =>
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hsc, hsp⟩, rfl⟩, rfl⟩ := hs
  obtain ⟨N, hN, hc⟩ := Option.bind_eq_some_iff.mp hc
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hc
  obtain ⟨htb, rfl⟩ := hc
  refine orAll_true hty hw htb ((hvals _ _ _ hN).imp_right fun ⟨x, hvt, hvs⟩ => ?_)
  obtain ⟨⟨K0, V0⟩, hKV⟩ := Option.isSome_iff_exists.mp hsc
  obtain ⟨K, V, hfc⟩ := constOk_graph (hcs _ _ _ hKV) x [] []
  have happ := hcalls.1 s hsm hsp [] [x] _ (hB ▸ .cons hvt .nil) (hfc 2 (by decide))
  have hz : __smtx_model_eval M (.Apply (.UConst (nm s.name) (s.toDef (dataOf r)).ty) a) =
      trV (dataOf r) (.MapV K V [] x) := by
    rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef (dataOf r)).ty) a)
      = spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) [a] from rfl, eval_spine M _ _ rfl]
    simp only [List.map_cons, List.map_nil, hvs]
    simp only [List.map_cons, List.map_nil] at happ
    exact happ
  have he : __smtx_model_eval M (.select (.Apply (.UConst (nm s.name) (s.toDef (dataOf r)).ty) a) i) =
      __smtx_model_eval M a := by
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [hz, hvs]
    simp only [trV, __smtx_model_eval_select, __smtx_map_select]
    rfl
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [he]
  exact eval_eq_self _

end Inox.Joined
