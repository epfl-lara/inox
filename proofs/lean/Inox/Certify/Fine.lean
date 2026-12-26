/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.OwnResults
public import Inox.Certify.SetClauses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Values that satisfy the invariants of their datatypes by their constructors

A value of the query is only what one of the input is lowered to where it satisfies the invariants of the
sorts of the input. `Fine qs V v` says that no part of `v` is of one of the constructors `V`, but those inside
of the quotients `qs`: where `V` are the constructors whose values may not satisfy an invariant, all the
parts of `v` do.

`defCases` gives the definitions of the constants of the steps under each guard that they are stated
under, for finding how the value of a constant is built.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The value isn't a construction, a tuple or a set. -/
def noPartsB : Value → Bool
  | .ADTV _ _ _ | .TupleV _ | .SetV _ _ => false
  | _ => true

/-- No part of the value is of a constructor of `V`, but those inside of the quotients `qs` and of maps. -/
inductive Fine (qs : List ClassSig) (V : List Id) : Value → Prop
  | adt {c : Id} {tps : List Ty} {vs : List Value} : ((∀ q ∈ qs, q.c ≠ c) → c ∉ V) →
      ((∀ q ∈ qs, q.c ≠ c) → ∀ v ∈ vs, Fine qs V v) → Fine qs V (.ADTV c tps vs)
  | tuple {vs : List Value} : (∀ v ∈ vs, Fine qs V v) → Fine qs V (.TupleV vs)
  | set {B : Ty} {xs : List Value} : (∀ v ∈ xs, Fine qs V v) → Fine qs V (.SetV B xs)
  | other {v : Value} : noPartsB v = true → Fine qs V v

theorem Fine.mono {qs : List ClassSig} {V V' : List Id} (hV : ∀ c ∈ V, c ∈ V') {v : Value}
    (h : Fine qs V' v) : Fine qs V v := by
  induction h with
  | adt h1 _ ih => exact .adt (fun hq hc => h1 hq (hV _ hc)) ih
  | tuple _ ih => exact .tuple ih
  | set _ ih => exact .set ih
  | other h => exact .other h

/-- The value of a quotient is fine, whatever its representation is. -/
theorem Fine.quot {qs : List ClassSig} {V : List Id} {q : ClassSig} (hq : q ∈ qs) {tps : List Ty}
    {vs : List Value} : Fine qs V (.ADTV q.c tps vs) :=
  .adt (fun h => absurd rfl (h q hq)) fun h => absurd rfl (h q hq)

/-- The datatypes `F` have no constructor of `V`. -/
def fineData (D : List Data) (V F : List Id) : Bool :=
  F.all fun s => D.all fun d => d.name != s || d.ctors.all fun c => !V.contains c.1

/-- The datatypes of `freeData` that reach no constructor of `V`. -/
def freeFineData (D : List Data) (qs : List ClassSig) (V : List Id) : List Id :=
  let step := fun (F : List Id) => F.filter fun s => D.all fun d => d.name != s || d.ctors.all fun c =>
    c.2.all fun f => tyIn F f.2
  (List.range (D.length + 1)).foldl (fun F _ => step F)
    ((freeData D qs).filter fun s => D.all fun d => d.name != s || d.ctors.all fun c => !V.contains c.1)

set_option linter.unusedTactic false in
/-- A value of a type of `tyIn F` is fine, where the datatypes of `F` hold no quotient part and have no
constructor of `V`. -/
theorem fine_of_tyIn [FunTyping] {D : List Data} {qs : List ClassSig} {V F : List Id} (hF : freeClosed D qs F = true)
    (hV : fineData D V F = true) :
    ∀ (n : Nat) (v : Value) (T : Ty), sizeOf v < n → HasV D v T → tyIn F T = true → Fine qs V v
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, T, hn, hv, hT => by
    have ih := fine_of_tyIn hF hV n
    cases v with
    | TupleV vs =>
      cases T <;> try (simp [HasV] at hv; done)
      rename_i Ts
      simp only [HasV, hasVs_iff] at hv
      simp only [tyIn, tysIn_iff] at hT
      refine .tuple fun w hw => ?_
      obtain ⟨U, hU, hwU⟩ := forall₂_left hv.2 w hw
      have := List.sizeOf_lt_of_mem hw
      exact ih w U (by simp at hn; omega) hwU (hT U hU)
    | SetV B xs =>
      cases T <;> try (simp [HasV] at hv; done)
      rename_i A
      simp only [HasV, hasVall_iff] at hv
      simp only [tyIn] at hT
      refine .set fun w hw => ?_
      have := List.sizeOf_lt_of_mem hw
      exact ih w A (by simp at hn; omega) (hv.2.2 w hw) hT
    | ADTV c tps vs =>
      cases T <;> try (simp [HasV] at hv; done)
      rename_i s targs
      cases targs with
      | cons _ _ => simp [HasV] at hv
      | nil =>
      obtain ⟨c', vs', d, i, fs, e, hc, hd, hvs⟩ := hasV_data hv
      cases e
      simp only [tyIn, List.contains_iff_mem] at hT
      have hfs := List.all_eq_true.mp hF s hT
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hfs
      obtain ⟨hdD, hi⟩ := findCtor_spec hc
      have hc' := (hfs.2 d hdD).resolve_left (by simp [hd])
      have hfv := List.all_eq_true.mp hV s hT
      simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hfv
      have hcV := (hfv d hdD).resolve_left (by simp [hd]) _ (List.mem_of_getElem? hi)
      refine .adt (fun _ h => by simp [h] at hcV) fun _ w hw => ?_
      obtain ⟨U, hU, hwU⟩ := forall₂_left hvs w hw
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hU
      have := List.sizeOf_lt_of_mem hw
      exact ih w f.2 (by simp at hn; omega) hwU (hc' (c, fs) (List.mem_of_getElem? hi) f hf)
    | _ => exact .other rfl

/-! ## The definitions of the steps under their guards -/

/-- A definition of a constant as an application, stated under a guard. -/
def guardedDef : SmtTerm → Option (SmtTerm × SmtTerm × SmtTerm)
  | .imp g (.eq (.UConst c T) (.Apply f a)) => some (g, .UConst c T, .Apply f a)
  | _ => none

/-- The definitions `(= c t)` that the steps of `r` state, with those under a guard that they state too, and,
with each other guard, these and the definitions under it. -/
def defCases (r : TermSteps) : List (SmtTerm × List (SmtTerm × SmtTerm)) :=
  let cl := (extend r.base r.fresh).map __eo_to_smt
  let gs := cl.filterMap guardedDef
  let d0 := stepDefs r ++ (gs.filter fun p => cl.contains p.1).map Prod.snd
  (.Boolean true, d0) :: ((gs.map Prod.fst).eraseDups.filter fun g => !cl.contains g).map fun g =>
    (g, d0 ++ (gs.filter fun p => decide (p.1 = g)).map Prod.snd)

/-- The guard is a Boolean, and the definitions hold where it does. -/
def CaseOk (M : SmtModel) (p : SmtTerm × List (SmtTerm × SmtTerm)) : Prop :=
  (∃ b, __smtx_model_eval M p.1 = .Boolean b) ∧ (__smtx_model_eval M p.1 = .Boolean true →
    ∀ d ∈ p.2, __smtx_model_eval M (.eq d.1 d.2) = .Boolean true)

theorem defCases_ok {r : TermSteps} {M : SmtModel} (h : Satisfies M (extend r.base r.fresh)) :
    ∀ p ∈ defCases r, CaseOk M p := by
  have hcl : ∀ t ∈ (extend r.base r.fresh).map __eo_to_smt, __smtx_model_eval M t = .Boolean true := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact h.2 u hu
  have hgs : ∀ p ∈ ((extend r.base r.fresh).map __eo_to_smt).filterMap guardedDef,
      (∃ b, __smtx_model_eval M p.1 = .Boolean b) ∧ (__smtx_model_eval M p.1 = .Boolean true →
        __smtx_model_eval M (.eq p.2.1 p.2.2) = .Boolean true) := by
    intro p hp
    obtain ⟨t, ht, he⟩ := List.mem_filterMap.mp hp
    have ht := hcl t ht
    unfold guardedDef at he
    split at he
    · cases he
      refine ⟨?_, fun hg => Inox.Rules.Coverage.eval_imp_mp ht hg⟩
      simp only [__smtx_model_eval] at ht ⊢
      revert ht
      generalize __smtx_model_eval M _ = a
      cases a <;> simp [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not]
    · cases he
  have h0 : ∀ d ∈ stepDefs r ++ ((((extend r.base r.fresh).map __eo_to_smt).filterMap guardedDef).filter
      fun p => ((extend r.base r.fresh).map __eo_to_smt).contains p.1).map Prod.snd,
      __smtx_model_eval M (.eq d.1 d.2) = .Boolean true := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact stepDefs_hold h d hd
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      obtain ⟨hp, hc⟩ := List.mem_filter.mp hp
      exact (hgs p hp).2 (hcl _ (List.contains_iff_mem.mp hc))
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨⟨true, by simp only [__smtx_model_eval]⟩, fun _ => h0⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hg, -⟩ := List.mem_filter.mp hg
    obtain ⟨p, hq, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hg)
    refine ⟨(hgs p hq).1, fun ht d hd => ?_⟩
    rcases List.mem_append.mp hd with hd | hd
    · exact h0 d hd
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hd
      obtain ⟨hp', he⟩ := List.mem_filter.mp hp'
      exact (hgs p' hp').2 (by rw [of_decide_eq_true he]; exact ht)

end Inox.Certify
