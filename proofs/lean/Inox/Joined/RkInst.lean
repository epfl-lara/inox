/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.RetypeTyped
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
# The instances of datatypes of the lowering with the datatypes of the query

`rkFix` keeps the instances of datatypes of which every constructor is one of a datatype of the query,
of fields that are lowered to values of the types of its fields (`rk`), with each other: `RkData`
holds of them (`rkFix_ok`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge

variable [FunTyping] {O : Oracle} {P : Program} {D : List Data} {K : CMap} {tg : Id → List Ty}

omit [FunTyping] in
theorem rkFix_all {cs : List Constructor} {ss : List ADTSort} : ∀ (n : Nat) (M : List (Id × Option Ty × Id)),
    (rkFix cs ss K tg D n M).all (rkEnt cs ss K tg D (rkFix cs ss K tg D n M)) = true
  | 0, _ => rfl
  | n + 1, M => by
    unfold rkFix
    split
    · assumption
    · exact rkFix_all n _

theorem ofO_nones {ks : List LK} : ∀ {vs : List Value}, vs.length = ks.length →
    List.Forall₂ (OfO O P) (ks.map fun _ => none) vs := by
  induction ks with
  | nil => intro vs h; cases vs <;> simp at h; exact .nil
  | cons k ks ih =>
    intro vs h
    cases vs with
    | nil => simp at h
    | cons v vs => exact .cons ofO_none (ih (by simpa using h))

omit [FunTyping] in
theorem ofO_somes : ∀ {Ts : List Ty} {vs : List Value}, TCVL O P Ts vs →
    List.Forall₂ (OfO O P) (Ts.map some) vs
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by
    cases h with
    | cons h hs => exact .cons (fun U e => by cases e; exact h) (ofO_somes hs)

/-- The fields of a construction are of the types of `fieldsO`. -/
theorem ofO_fields {ks : List LK} {c : Id} {T : Option Ty} {tps : List Ty} {vs : List Value}
    (hl : vs.length = ks.length) (h : OfO O P T (.ADTV c tps vs)) :
    List.Forall₂ (OfO O P) (fieldsO (pCs P) (pSs P) ks c T) vs := by
  unfold fieldsO
  split
  · obtain ⟨c', xs, Fs, e, hF, hs⟩ := tcv_adt (h _ rfl)
    cases e
    rw [hF]
    exact ofO_somes hs
  · exact ofO_nones hl

/-- **The instances of `rkFix` are as `RkData` asks.** -/
theorem rkFix_ok (hK : ∀ {c θ i ks}, K.kinds c θ = some (i, ks) →
      θ = tg i ∧ ∃ s fs, Constructor.Constructor c s fs ∈ pCs P)
    (n : Nat) (M : List (Id × Option Ty × Id)) :
    RkData O P D K (rkIn (rkFix (pCs P) (pSs P) K tg D n M)) := by
  have hall := rkFix_all (cs := pCs P) (ss := pSs P) (K := K) (tg := tg) (D := D) n M
  revert hall
  generalize rkFix (pCs P) (pSs P) K tg D n M = N
  intro hall i T s hi c θ c' ks hc hk
  obtain ⟨rfl, s0, fs0, hm⟩ := hK hk
  obtain ⟨⟨i', T', s'⟩, hmem, he⟩ := List.any_eq_true.mp hi
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨rfl, rfl⟩, hT⟩ := he
  have h := List.all_eq_true.mp (List.all_eq_true.mp hall _ hmem) _ hm
  simp only [hk, hc, bne_self_eq_false, Bool.false_or] at h
  split at h
  · next d j fs hf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨d, j, fs, _, hf, h.1, h.2, fun {tps _} hl hv => ofO_fields (tps := tps) hl ?_⟩
    split at hT
    · exact ofO_none
    · obtain rfl := tyBeq_eq _ _ hT; exact hv
    · cases hT
  · cases h

end Inox.Joined
