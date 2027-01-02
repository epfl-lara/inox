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

/-- The function `g` of the query is one that the link lowers the invariant of the sort to of each kept instance
whose datatype is `d`. -/
def invInstOk (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (g d : Id) : Bool :=
  ((quotTab R L).all fun (c, θ, s, _) => !es.contains s || quotData (dataOf r) L s != d ||
    (typedInsts R L es).contains s &&
    match ctorSort R.program c with
    | some s0 => match lookup_sort R.sorts s0 with
      | .Ok (.Sort _ _ (some i) _) => closedTys θ &&
        tysEqB (erase_all θ) θ && match (L.sig R).funs i (funTargs R L i θ) with
          | some (g', [.data s'], kr) => g' == g && s' == s && (kr.eqB .bool || kr.eqB .prim)
          | _ => false
      | _ => false
    | none => false) &&
  L.τ.all fun (_, c) => quotData (dataOf r) L c != d

/-- The entries `Q.invs` are of invariants (`invInstOk`), and the variable is lowered along kinds of kept
instances. -/
def invPartsCheck (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : Bool :=
  Q.invs.all fun (g, y, d) =>
    (R.vars.all fun (x, _) => match L.ctx R x with
      | some (.Variable y', k) => y' != y || partKind R L es k && match k with
        | .tupd c _ => (findCtor (dataOf r) c).all (·.1.name != d)
        | _ => true
      | _ => true) && invInstOk R r L es g d

/-- The functions of the query that the link lowers invariants of kept instances to (`invInstOk`), with the
datatypes of these. -/
def instInvs (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : List (Id × Id) :=
  ((quotTab R L).filterMap fun (c, θ, s, _) => if !es.contains s then none else
    match (ctorSort R.program c).map (lookup_sort R.sorts) with
    | some (.Ok (.Sort _ _ (some i) _)) => match (L.sig R).funs i (funTargs R L i θ) with
      | some (g, _, _) => some (g, quotData (dataOf r) L s)
      | none => none
    | _ => none).eraseDups.filter fun (g, d) => invInstOk R r L es g d

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

/-- The invariant of a typed value without functions holds on the graph that the constraints are read with. -/
theorem inv_onSrc (hO : O.Sound) (hh : heldOk R.funs R.ctors R.sorts = true)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) {c s0 n i : Id} {ys : List Id} {eq : Option Id}
    (hsort : lookup_sort R.sorts s0 = .Ok (.Sort n ys (some i) eq)) (hs0 : ctorSort R.program c = some s0)
    {θ args : List Ty} {xs : List Value} {env : Env}
    (htyp : O.has_type R.program env (.ADTV c θ xs) (.ADTType s0 args) = true)
    (hnf : Inox.Quotient.NoFn (.ADTV c θ xs)) (hθ : erase_all θ = θ)
    (hcall : ∀ tps tys, Inox.Quotient.tag O tys tps = θ → ∃ m,
      Semantics.call O R.program true m i tps tys [.ADTV c θ xs] = .Ok (.BoolV true)) :
    ∃ m, fcall (linkSrc (cmpSorts R.program) O R F) O R.program m i θ [] [.ADTV c θ xs] = .Ok (.BoolV true) := by
  have htag : Inox.Quotient.tag O [] θ = θ := by
    rw [Inox.Quotient.tag, Inox.Quotient.resolveAll_nil hO.toSoundRest, hθ]
  obtain ⟨m, hcall⟩ := hcall θ [] htag
  exact inv_onGraph (P := R.program) hh H.held H.readInvs H.invs hsort hs0 htyp hnf htag hcall

/-- **The invariant of a sort holds in the query** of what the values of a kept instance of the sort are lowered to. -/
theorem inv_of_lowInst (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : quotTypesCheck R L es = true)
    (hh : heldOk R.funs R.ctors R.sorts = true) (H : QuotBase (cmpSorts R.program) O R r L Q es F)
    {G : Graph} [G.Reads] [G.Unfolds]
    (hL : LinkLowers (linkSrc (cmpSorts R.program) O R F) G O R.program (linkProgram R r L) (L.sig R)
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (quotVals (cmpSorts R.program) O R L es F)
      (linkCT O (linkCd O R.program) R L))
    (hsrc : Source (linkSrc (cmpSorts R.program) O R F) G O R.program (linkProgram R r L) (L.sig R)
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (quotVals (cmpSorts R.program) O R L es F)
      (linkCT O (linkCd O R.program) R L))
    (hAp : AppsOk (linkSrc (cmpSorts R.program) O R F) G O R.program (L.sig R)
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (quotVals (cmpSorts R.program) O R L es F)
      (linkCT O (linkCd O R.program) R L))
    {g d : Id} (hchk : invInstOk R r L es g d = true) {w : Value} (hl : LowInst O R L es F w)
    (hTw : HasV (dataOf r) w (.ADTType d [])) :
    ∃ M : Int, ∀ m, M ≤ m → fcall G O (linkProgram R r L) m g [] [] [w] = .Ok (.BoolV true) := by
  simp only [invInstOk, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨hc2, hc3⟩ := hchk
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
  obtain ⟨ht, h2⟩ := h2
  split at h2
  · next s0 hs0 =>
    split at h2
    · next n ys i eq hsort =>
      simp only [Bool.and_eq_true] at h2
      obtain ⟨⟨h4, h5⟩, h2⟩ := h2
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
        obtain ⟨hnf, hcall⟩ := inv_of_typed t1 hTW hO htyp hs0 hsort h6.1 h6.2.1
        obtain ⟨m, hcall⟩ := inv_onSrc hO hh H hsort hs0 htyp hnf (tysEqB_eq h5) hcall
        have := H.applies
        have := H.selects
        obtain ⟨v1, M, hv1, h7⟩ := call_lowered1 hO hTW hL.first hL.lam hL.unint (hL.refs hO hTW hsrc hAp) hL.constOk hL.merges hAp hL.funs hL.ctors hL.none hsrc hL.inl
          hf (fun θ' h => by unfold funTargs at h; split at h <;> cases h; rfl) (boundTys_of_closedTys _ h4)
          (.data hk hvs hd) huw hcall
        refine ⟨M, fun m hm => ?_⟩
        rw [h7 m hm]
        rcases hkr with h | h <;> cases LK.eqB_eq _ _ h <;> obtain ⟨-, rfl⟩ := hv1 <;> rfl
      · cases h2
    · cases h2
  · cases h2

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
  obtain ⟨hc1, hc2⟩ := hc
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
  exact inv_of_lowInst hO hTW hty hh H hL hsrc hAp hc2 hlow.1 hlow.2

end

end Inox.Joined
