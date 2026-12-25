/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotClasses
public import Inox.Quotient.BagQuotient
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
# The invariants of the representations in the query

The query states the invariant of a sort of each part of its variables that is of the datatype of an instance of
the sort. The parts of what the values of the input are lowered to are lowerings of values of the
instance, which have a type and so satisfy the invariant (`inv_of_typed`), and a call of it in the query has the
value that it has in the input: `invPartsCheck` checks this of the functions `Quots.invs`
(`invsHold_of_check`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (ctors sorts ctorSort simpleA inList)

/-- A value with a type of an instance of `W` satisfies the invariant of its sort, at the type arguments of the
value. -/
theorem inv_of_typed {O : Oracle} {P P0 : Program} {W : List (Id × List Ty)} (hW : flatAll P W = true)
    (hT : O.TypingWF P0) (hO : O.Sound) {env : Env} {c s n i : Id} {θ args : List Ty} {xs : List Value}
    {ys : List Id} {eq : Option Id} (h : O.has_type P env (.ADTV c θ xs) (.ADTType s args) = true)
    (hc : ctorSort P c = some s) (hs : lookup_sort (sorts P) s = .Ok (.Sort n ys (some i) eq))
    (hi : inList W s θ = true) (hθ : simpleA θ = true) :
    ∃ m, Semantics.call O P true m i θ [] [.ADTV c θ xs] = .Ok (.BoolV true) := by
  obtain ⟨k, fs, hk⟩ := Inox.Quotient.ctorSort_ok hc
  obtain ⟨m, r, h1, h2⟩ := Inox.Quotient.Bag.call_inv_of_type hT hO h hk hs
  have hE := Inox.Quotient.hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) h
  have ht : erase_all (O.resolve_all (env_types env) args) = θ := by
    rw [Intended.soundRest_resolve_all_eq hO.toSoundRest]
    simp only [Intended.resolveT, erase] at hE
    cases hE with
    | prim h => simp [Semantics.prim_has_type] at h
    | adt => rfl
  have hv : Inox.Quotient.NoFn (.ADTV c θ xs) := by
    refine Inox.Quotient.noFn_typed hT hO.toSoundRest (detFields_flat hW O) h ?_
    rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at ht
    simp only [Intended.resolveT, erase, ht, Inox.Quotient.detB, hθ, hi, Bool.and_self]
  obtain ⟨b, m', rfl, h3⟩ := callsAlike_flat hO.toSoundRest (Bool.and_eq_true_iff.mp hW).2 hi hs hv
    (qa' := O.answer) (tps' := θ) (tys' := []) ht
    (by rw [Inox.Quotient.resolveAll_nil hO.toSoundRest, Inox.Quotient.erase_simpleA _ hθ]) h1
  simp only [Value.BoolV.injEq, reduceCtorEq, exists_false, or_false] at h2
  subst h2
  exact ⟨m', by rw [← call_with_answer_eq]; exact h3⟩

/-- The entries `Q.invs` are of invariants: the function `g` of the query is one that the link lowers the
invariant of the sort to of each kept instance whose datatype is `d`, which is of no quotient, and the variable
is lowered along kinds of kept instances. -/
def invPartsCheck (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : Bool :=
  Q.invs.all fun (g, y, d) =>
    (R.vars.all fun (x, _) => match L.ctx R x with
      | some (.Variable y', k) => y' != y || partKind R L es k && match k with
        | .tupd c _ => (findCtor (dataOf r) c).all (·.1.name != d)
        | _ => true
      | _ => true) &&
    ((quotTab R L).all fun (c, θ, s, _) => !es.contains s || quotData (dataOf r) L s != d ||
      (typedInsts R L es).contains s && (sort_equality R.program c).isNone &&
      match ctorSort R.program c with
      | some s0 => match lookup_sort R.sorts s0 with
        | .Ok (.Sort _ _ (some i) _) => (heldSet R.funs R.ctors R.sorts).contains i && closedTys θ &&
          tysEqB (erase_all θ) θ && match (L.sig R).funs i (funTargs R L i θ) with
            | some (g', [.data s'], kr) => g' == g && s' == s && (kr.eqB .bool || kr.eqB .prim)
            | _ => false
        | _ => false
      | none => false) &&
    L.τ.all fun (_, c) => quotData (dataOf r) L c != d

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

/-- **The invariants that the query states of the parts of its variables hold** of the values of the input. -/
theorem invsHold_of_check (hO : O.Sound) (hTW : O.TypingWF R.program) (hQL : L.quots = some Q)
    (hty : quotTypesCheck R L es = true) (hh : heldOk R.funs R.ctors R.sorts = true)
    (hchk : invPartsCheck R r L Q es = true) (H : QuotBase (cmpSorts R.program) O R r L Q es F) :
    InvsHold (cmpSorts R.program) O R r L es F := by
  intro G _ _ hL hsrc hAp g x y k v v' T0 w T hq hx hctx hv hvk hT hw
  simp only [quotInv, hQL, Option.any_some, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hq
  obtain ⟨⟨g', y', d⟩, hm, ⟨rfl, rfl⟩, hTd⟩ := hq
  have hTd := tysEqB_eq hTd
  simp only [List.cons.injEq, and_true] at hTd
  subst hTd
  have hc := List.all_eq_true.mp hchk _ hm
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
  -- the part is the lowering of a value of a kept instance
  have hlow : LowInst O R L es F w ∧ HasV (dataOf r) w (.ADTType d []) := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have h1 := hc1 p hp
    simp only [hctx, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at h1
    obtain ⟨h1, h2⟩ := h1
    by_cases hk : ∃ c ks, k = .tupd c ks
    · obtain ⟨c, ks, rfl⟩ := hk
      simp only [partKind, Bool.and_eq_true] at h1
      rcases lowOf_tupdPart H h1.1 hv hvk hT hw with ⟨rfl, rfl⟩ | h
      · obtain ⟨tps, us, rfl⟩ := vk_tupd_adt hvk
        obtain ⟨c', vs, d', i', fs', e, hc', hd', -⟩ := hasV_data hT
        cases e
        simp [hc', hd'] at h2
      · exact h
    · have h1' : repKind es.contains k = true ∧ (wrapsIn k).all (tauWrap L) = true := by
        unfold partKind at h1
        split at h1
        · exact absurd ⟨_, _, rfl⟩ hk
        · simpa only [Bool.and_eq_true] using h1
      exact lowOf_part H ⟨k, v, h1'.1, hv, hvk, h1'.2⟩ hT hw
  obtain ⟨hl, hTw⟩ := hlow
  obtain ⟨c', us, d', i', fs', rfl, hc', hd', -⟩ := hasV_data hTw
  rcases lowOf_data hl with ⟨s, u, hs, hu, huw⟩ | ⟨hτ, -⟩
  swap
  · -- the datatype of the invariant is that of no wrapper of a type parameter
    obtain ⟨⟨a, c0⟩, hm', e⟩ := List.any_eq_true.mp hτ
    simp only [beq_iff_eq] at e
    subst e
    obtain ⟨⟨dw, iw, fw, hfw, hdw⟩, -⟩ := H.wraps.data _ hτ
    rw [hc'] at hfw
    cases hfw
    have := hc3 _ hm'
    simp only [bne_iff_ne, ne_eq] at this
    exact absurd (hdw.symm.trans hd') this
  obtain ⟨c, θ, vs, c1, tps', tps0, ks, vs', rfl, e, k1, k2, -⟩ := vk_data_inv huw
  cases e
  cases hu with
  | data hk hvs hd =>
  obtain ⟨-, rfl⟩ := H.hyps.kinds.eqOk _ _ _ _ k2 hs
  obtain ⟨-, rfl⟩ := H.hyps.kinds.eqOk _ _ _ _ hk hs
  have hdn : quotData (dataOf r) L s = d := by
    obtain ⟨-, ⟨d1, i1, fs1, h1, h2, -⟩, -⟩ := H.hyps.data _ _ _ _ _ k2 hs k1
    cases hc'.symm.trans h1
    exact h2.symm.trans hd'
  have hin := quotTab_in R L _ _ _ _ hk
  have h2 := hc2 _ hin
  simp only [hs, Bool.not_true, Bool.false_or, hdn, bne_self_eq_false, Bool.and_eq_true] at h2
  obtain ⟨⟨ht, -⟩, h2⟩ := h2
  split at h2
  · next s0 hs0 =>
    split at h2
    · next n ys i eq hsort =>
      simp only [Bool.and_eq_true] at h2
      obtain ⟨⟨⟨h3, h4⟩, h5⟩, h2⟩ := h2
      split at h2
      · next g1 s1 kr hf =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h2
        obtain ⟨⟨rfl, rfl⟩, hkr⟩ := h2
        simp only [quotTypesCheck, Bool.and_eq_true, List.all_eq_true] at hty
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1, -⟩, -⟩, -⟩, -⟩, t6⟩, -⟩, -⟩, -⟩ := hty
        have h6 := t6 _ hin
        simp only [ht, Bool.not_true, Bool.false_or, hs0, Bool.and_eq_true] at h6
        obtain ⟨s2, env, args, hs2, htyp⟩ := hd _ _ _ _ _ rfl hk ht
        cases hs0.symm.trans hs2
        obtain ⟨m, hcall⟩ := inv_of_typed t1 hTW hO htyp hs0 hsort h6.1 h6.2.1
        have hcall := call_heldOn hh H.held h3 hcall
        have := H.applies
        have := H.selects
        obtain ⟨v1, M, hv1, h7⟩ := call_lowered1 hO hTW hL.first hL.lam hL.constOk hL.merges hAp hL.funs hL.ctors hL.none hsrc hL.inl
          hf (fun θ' h => by unfold funTargs at h; split at h <;> cases h; rfl) (boundTys_of_closedTys _ h4)
          (.data hk hvs hd) huw hcall
        refine ⟨M, fun m hm => ?_⟩
        rw [h7 m hm]
        rcases hkr with h | h <;> cases LK.eqB_eq _ _ h <;> obtain ⟨-, rfl⟩ := hv1 <;> rfl
      · cases h2
    · cases h2
  · cases h2

end

end Inox.Joined
