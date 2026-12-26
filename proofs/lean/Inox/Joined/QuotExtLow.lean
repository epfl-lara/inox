/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotFacts
public import Inox.Joined.QuotLink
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
# The extensional equalities of the quotients in the query

Two values of a quotient are extensionally equal in the input exactly where the equivalence of the
quotient holds of their representations (`rhs_ext_quot`), where the oracle determines the equality or
it is well-founded. The query compares what they are lowered to, the constructions of the lowerings
of the least members of their classes, by their normal forms, which are the same exactly there
(`quot_low`): the lowering of the quotients keeps their extensional equalities (`ClassHyps.quotExt`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (ctorSort Shape GLaws EqvH ve_adt_quot ve_adt_quot')

/-- The equality that the program gives the sort `s`. -/
def sortEquality : Program → Id → Option Id
  | .Program _ _ ss _ _ _, s =>
    match lookup_sort ss s with
    | .Ok (.Sort _ _ _ eq) => eq
    | _ => none

/-- The equality of a constructor is that of its sort. -/
theorem sort_equality_sortEq {P : Program} {c s : Id} (h : ctorSort P c = some s) :
    sort_equality P c = sortEquality P s := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [ctorSort] at h
  simp only [sort_equality, sortEquality]
  split at h
  · next s1 _ h1 => cases h; rw [h1]; rfl
  · cases h

/-- The kinds of the datatypes of `E` that are lowerings of quotients of `Ps`, through `σ`. -/
def quotXq (Ps : Program) (E : Id → Bool) (σ : Id → Id) : LK → Bool
  | .data s => E s && (sortEquality Ps (σ s)).isSome
  | _ => false

section
variable {O : Oracle} {P : Program}

open Classical in
/-- What the semantics answers of the extensional equality of two values of a quotient is whether its
equivalence holds of their representations. -/
theorem rhs_ext_quot (hO : O.Sound) {c f : Id} {tps : List Ty} {x y : Value}
    (hf : sort_equality P c = some f) :
    O.rhsWith O.answer (.ext_equal P (.ADTV c tps [x]) (.ADTV c tps [y])) = true ↔
      EqvH O P f tps x y := by
  change (match sort_equality P c with
    | some f => (decide (∃ fuel, decide (O.value_eq P fuel (.ADTV c tps [x]) (.ADTV c tps [y]) = .Ok true) = true) ||
      decide (∃ fuel t cenv, (decide (call O P false fuel f tps [] [x, y] = .Ok (.PropV t cenv)) &&
        O.answer (.prop_holds P cenv t)) = true))
    | none => _) = true ↔ _
  rw [hf]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, t, env, hn, ht⟩)
    · exact .inl ⟨n, ve_adt_quot' hO.toSoundRest hf hn⟩
    · exact .inr ⟨n, t, env, hn, ht⟩
  · rintro (⟨n, hn⟩ | ⟨n, t, env, hn, ht⟩)
    · exact .inl ⟨n, ve_adt_quot hO.toSoundRest hf hn⟩
    · exact .inr ⟨n, t, env, hn, ht⟩

/-- The oracle answers what the semantics does of a question that it determines or that is
well-founded. -/
theorem answer_rhs (hO : O.Sound) (hT : O.Answered) {q : Question}
    (h : O.Det q (O.answer q) ∨ O.WFC q) : O.answer q = O.rhsWith O.answer q := by
  rcases h with h | h
  · exact (h.rhs hO.consistent).symm
  · exact hT.answer h

end

section
open Inox.Quotient (BoolOn BoolRep HasS Veq)
variable [FunTyping] {O : Oracle} {Ps P : Program} {Cd : Vals} {L0 : LSig} {C : Codes} {CT : DCodes}
  {E E' E'' : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {D : List Data} {S : List Id}

omit [FunTyping] in
/-- **The lowering of the quotients keeps their extensional equalities**: the query finds the
lowerings of two values of a quotient equal, whatever the fuel, exactly where the input finds the
values extensionally equal, where the oracle determines that equality or it is well-founded. -/
theorem ClassHyps.quotExt (H : ClassHyps O Ps P Cd L0.cmap C CT E E' E'' T σ nm F Rep D S)
    (hT : O.Answered) : QuotExt O Ps P L0 C Cd CT (quotXq Ps E σ) := by
  intro k v w v' w' m hk hv hw hv' hw' hd
  cases k <;> simp only [quotXq, Bool.false_eq_true] at hk
  rename_i s
  simp only [Bool.and_eq_true] at hk
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hk.2
  have hv0 := hv
  have hw0 := hw
  cases hv with
  | @data _ c tps ks vs hc hvs hdv =>
  cases hw with
  | @data _ d tps2 ks' ws hc' hws hdw =>
  have hcf : sort_equality Ps c = some f := (sort_equality_sortEq (H.kinds.sort hc)).trans hf
  have hdf : sort_equality Ps d = some f := (sort_equality_sortEq (H.kinds.sort hc')).trans hf
  obtain rfl := H.kinds.inj hcf hdf
  have hs := H.kinds.quot hcf hc
  obtain rfl : tps = tps2 :=
    (H.kinds.eqOk _ _ _ _ hc hs).2.symm.trans (H.kinds.eqOk _ _ _ _ hc' hs).2
  rw [hc] at hc'; cases hc'
  obtain ⟨k0, rfl⟩ : ∃ k0, ks = [k0] := by
    have h1 := H.kinds.one hcf hc
    match ks, h1 with
    | [k0], _ => exact ⟨k0, rfl⟩
  cases hvs with
  | @tupleCons _ _ x _ hx hr =>
  cases hr
  cases hws with
  | @tupleCons _ _ y _ hy hr =>
  cases hr
  -- the lowerings are constructions of the lowerings of the least members of the classes
  have hlow : ∀ {z u'}, Has L0.kinds Cd (.data s) (.ADTV c tps [z]) →
      VK L0.cmap C (.data s) (.ADTV c tps [z]) u' CT → ∃ c' tps' z0 z', u' = .ADTV c' tps' [z'] ∧
        VH L0.kinds Cd L0.cmap C k0 z0 z' CT := by
    intro z u' hz h
    obtain ⟨z0, -, e2, e3, -⟩ := chosen_spec H.sound H.kinds H.reps H.laws hs hcf hz
    obtain ⟨c', tps1, tps0, ks, vs', rfl, -, k2, k3⟩ := vk_adt_iff.mp h
    obtain rfl : tps = tps0 := (H.kinds.eqOk _ _ _ _ hc hs).2.symm.trans (H.kinds.eqOk _ _ _ _ k2 hs).2
    have k2 : L0.kinds c tps = some (s, ks) := k2
    rw [hc] at k2; cases k2
    rw [H.rep, e2] at k3
    have hz0 : Has L0.kinds Cd k0 z0 := by
      cases e3 with
      | data h1 h2 _ =>
        have h1 : L0.kinds c tps = _ := h1
        rw [hc] at h1; cases h1; cases h2 with | tupleCons h _ => exact h
    match vs', k3 with
    | [z'], k3 => exact ⟨c', tps1, z0, z', rfl, hz0, k3.1⟩
  have hiff := quot_low H.sound H.kinds H.reps H.laws H.rep H.keeps H.congr hcf hc (H.clk hcf hc)
    hv0 hw0 hv' hw'
  obtain ⟨c1, t1, x0, x', rfl, hx0⟩ := hlow hv0 hv'
  obtain ⟨c2, t2, y0, y', rfl, hy0⟩ := hlow hw0 hw'
  have hel := H.keeps.el (H.clk hcf hc)
  have hEq : EqC O P (.ADTV c1 t1 [x']) (.ADTV c2 t2 [y']) :=
    eqC_adt H.sound (H.keeps.noEq c1) fun _ =>
      eqC_tuple_cons H.sound (hel.low hx0 hy0) (eqC2_tuple_nil H.sound).1
  rw [hEq m]
  congr 1
  have hr := answer_rhs H.sound hT hd
  change _ = O.answer (.ext_equal Ps _ _)
  rw [hr]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq]
  rw [rhs_ext_quot H.sound hcf, hiff]

end

end Inox.Joined
