/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NestFacts
public import Inox.Joined.QuotClasses
public import Inox.Certify.NestClauses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The quotients whose representations hold quotients

A construction of a quotient whose representation holds values of other quotients of the query has a
class where these are their own classes (`NestOk` of `Inox/Certify/NestClauses.lean`). `nestClasses` gives the quotients of a link that this
holds of (`nestClasses_ok`): those whose representation is made of instances without quotients, and of
instances that `nestInsts` gives, of quotients of the query or of datatypes whose fields are of such
kinds again. The datatypes of `nestInsts` may have invariants: those of the constructions satisfy them, as they
have no constructor whose values may not (`badCtors`).
-/

namespace Inox.Certify
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.QEquiv Inox.Joined
open Inox.Quotient (HasE ctorSort Stored)

/-- The instance `s` is that of the quotient `q` of the query. -/
def classInst (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es W : List Id) (q : ClassSig) (s : Id) : Bool :=
  Q.abs.any fun e => decide (classAt R r L Q es W e = some q) && (L.ctorKinds R e.1 e.2.1).any (·.1 == s)

/-- The constructors of the instance `s` are of no quotient, declare fields without refinements, with fields of kinds of `W` and `U`, and those of its datatype in the query are ones that they are lowered to. -/
def nestInstB (R : InputRead) (r : TermSteps) (L : Link) (W U : List Id) (s : Id) : Bool :=
  let tab := quotTab R L
  tab.all (fun (c, _, s', ks) => s' != s || (sort_equality R.program c).isNone &&
      ks.all (nestKind W.contains U.contains) && Joined.ctorSimple R.program c) &&
    (dataOf r).all fun d => d.name != quotData (dataOf r) L s || d.ctors.all fun k =>
      tab.any fun (c, θ, s', _) => s' == s && tysEqB θ (L.instTargs R s) && L.ctorAt R c θ == some k.1

/-- The instance `s` is of a quotient of `qs`, or its fields are of `W` and `U`, and the lowering keeps the
equality of its values. -/
def nestOkB (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es W : List Id) (qs : List ClassSig)
    (U : List Id) (s : Id) : Bool :=
  (typedInsts R L es).contains s && (L.sig R).clSorts s &&
    (qs.any (fun q => classInst R r L Q es W q s) || nestInstB R r L W U s)

/-- The instances of `U` that `nestOkB` holds of, by at most `n` rounds of leaving out others. -/
def nestInsts (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es W : List Id) (qs : List ClassSig) :
    Nat → List Id → List Id
  | 0, _ => []
  | n + 1, U =>
    let U' := U.filter (nestOkB R r L Q es W qs U)
    if U'.length == U.length then U else nestInsts R r L Q es W qs n U'

/-- The quotients of the query of the link `L` whose representations are of kinds that may hold
quotients of the query, and whose sorts have no invariant. -/
def nestClasses (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : List ClassSig :=
  let W := flatInsts R r L (es.length + 1) (typedInsts R L es)
  let qs := quotClasses R r L Q es
  if qs.all (·.full) || !instsApart R L es then [] else
  let U := nestInsts R r L Q es W qs (es.length + 1) (typedInsts R L es)
  if U.all (nestOkB R r L Q es W qs U) then
    qs.filter fun q => Q.abs.any fun e => decide (classAt R r L Q es W e = some q) &&
      match L.ctorKinds R e.1 e.2.1 with
      | some (_, [k]) => nestKind W.contains U.contains k && (ctorSort R.program e.1).all (noInvB R.program)
      | _ => false
  else []

variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

omit [FunTyping] [ByResults] in
/-- The quotients of `nestClasses` are ones of `quotClasses`. -/
theorem nestClasses_sub {q : ClassSig} (h : q ∈ nestClasses R r L Q es) : q ∈ quotClasses R r L Q es := by
  unfold nestClasses at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · exact List.mem_of_mem_filter h
    · cases h

/-- The classes of a quotient of `nestClasses`, and their fields, are their own classes. -/
theorem nestClasses_parts (H : QuotBase (cmpSorts R.program) O R r L Q es F) {q : ClassSig}
    (h : q ∈ nestClasses R r L Q es) :
    PartsOwn (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r)
      (quotClasses R r L Q es) q := by
  have hq := nestClasses_sub h
  have hap : instsApart R L es = true := by
    unfold nestClasses at h
    dsimp only at h
    split at h
    · cases h
    · next hn =>
      cases ha : instsApart R L es with
      | true => rfl
      | false => simp [ha] at hn
  intro n v w hn hw
  obtain ⟨W, hW, e, he⟩ := quotClasses_mem hq
  obtain ⟨c, θ, s, k, f, kr, rfl, h1, h2, h3, -, -, h5, h6, h7, -⟩ := classAt_spec he
  have h1' : (L.sig R).cmap.kinds c θ = some (s, [k]) := h1
  have h0 : ¬ n ≤ 0 := fun h0 => by rw [fcall_zero h0] at hn; cases hn
  rw [fcall_graph (linkGraph_abs H.base h6 h1) h0] at hn
  obtain ⟨-, _, _, x, _, -, -, hx, hdx, -, hvw⟩ := absBy_some hn
  have hl : LowInst O R L es F w := ⟨.data s, _, h7, .data h1' (.tupleCons hx .tupleNil) hdx, hvw, by simp [wrapsIn]⟩
  refine ⟨lowInst_own H hq hap hl hw, fun q' hq' w' hp => ?_⟩
  obtain ⟨a1, a2⟩ := lowOf_part H hl hw hp
  exact lowInst_own H hq' hap a1 a2

omit [FunTyping] [ByResults] in
/-- The instances `W` of a member of `quotClasses` are without quotients. -/
theorem quotClasses_flat {q : ClassSig} (h : q ∈ quotClasses R r L Q es) :
    ∀ s ∈ flatInsts R r L (es.length + 1) (typedInsts R L es), (typedInsts R L es).contains s = true ∧
      flatInstB R r L (flatInsts R r L (es.length + 1) (typedInsts R L es)) s = true := by
  unfold quotClasses at h
  dsimp only at h
  split at h
  · next hW => exact fun s hs => by simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp hW).1 s hs
  · cases h

/-- **A value of the query of a kind of the instances `U`, whose quotients are their own classes, is what a value of the
input is lowered to**, where the constructions of the sorts with invariants that the value could fail are none
of its parts (`Fine`). -/
theorem nest_up (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : quotTypesCheck R L es = true)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) {W U : List Id}
    (hW : ∀ s ∈ W, (typedInsts R L es).contains s = true ∧ flatInstB R r L W s = true)
    (hU : U.all (nestOkB R r L Q es W (quotClasses R r L Q es) U) = true) {k : LK} {v' : Value}
    (hk : nestKind W.contains U.contains k = true) (hg : setTags L.srt (L.instTargs R) k = true)
    (hwk : (wrapsIn k).all (tauWrap L) = true)
    (hv : HasV (dataOf r) v' (kindLowTy (quotData (dataOf r) L) k))
    (hown : Own (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r)
      (quotClasses R r L Q es) v') (hfn : Fine (quotClasses R r L Q es) (badCtors R L) v') :
    ∃ v, Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) k v ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) k v v'
        (linkCT O (linkCd O R.program) R L) ∧
      Stored O R.program (Inox.Lowered.kindTy L.srt (L.instTargs R) k) v := by
  have hty0 := hty
  simp only [quotTypesCheck, Bool.and_eq_true, List.all_eq_true] at hty0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1, -⟩, -⟩, -⟩, -⟩, t6⟩, -⟩, -⟩, -⟩ := hty0
  have hTab := quotTab_in R L
  have hE : ∀ {ks : List LK} {vs : List Value}, ks.all (repKind (typedInsts R L es).contains) = true →
      ks.all (setTags L.srt (L.instTargs R)) = true →
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tuple ks) (.TupleV vs) →
      vs.length = (ks.map (Inox.Lowered.kindTy L.srt (L.instTargs R))).length ∧
        ∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy L.srt (L.instTargs R))), HasE O R.program p.2 p.1 := by
    intro ks vs hk hg hv
    have := hasE_of_has (k := .tuple ks) H.typedKinds H.typedTys (fun _ h => h) (repKind_tuple.trans hk)
      ((setTagss_all _).trans hg) hv
    simp only [Inox.Lowered.kindTy, kindTys_map] at this
    cases this with
    | prim h => cases h
    | tuple a b => exact ⟨a, b⟩
  have hUp : ∀ (s c' : Id) (vs' : List Value), U.contains s = true →
      HasV (dataOf r) (.ADTV c' [] vs') (.ADTType (quotData (dataOf r) L s) []) →
      (Own (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r)
        (quotClasses R r L Q es) (.ADTV c' [] vs') ∧ Fine (quotClasses R r L Q es) (badCtors R L) (.ADTV c' [] vs')) →
      (∃ v, Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data s) v ∧
        VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data s) v
          (.ADTV c' [] vs') (linkCT O (linkCd O R.program) R L)) ∨
        ∃ c ks, (L.sig R).cmap.kinds c (L.instTargs R s) = some (s, ks) ∧
          (L.sig R).cmap c (L.instTargs R s) = some c' ∧ ks.all (nestKind W.contains U.contains) = true ∧
          ks.all (setTags L.srt (L.instTargs R)) = true ∧
          (∀ k ∈ ks, (wrapsIn k).all (tauWrap L) = true) ∧
          HasVs (dataOf r) vs' (ks.map (kindLowTy (quotData (dataOf r) L))) ∧
          (∀ v ∈ vs', Own (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r)
            (quotClasses R r L Q es) v ∧ Fine (quotClasses R r L Q es) (badCtors R L) v) ∧
          (∀ vs, (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)).rep c (L.instTargs R s) vs = vs) ∧
          ∀ vs, Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tuple ks) (.TupleV vs) →
            (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy L.srt (L.instTargs R))), Stored O R.program p.2 p.1) →
            (quotVals (cmpSorts R.program) O R L es F).data (.ADTV c (L.instTargs R s) vs) := by
    intro s c' vs' hs hv ⟨hown, hfn⟩
    have hs' := List.all_eq_true.mp hU s (List.contains_iff_mem.mp hs)
    simp only [nestOkB, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hs'
    obtain ⟨⟨hes, -⟩, ⟨q', hq', hin⟩ | hin⟩ := hs'
    · -- the instance is of a quotient, whose value is its own class
      obtain ⟨e', -, hin⟩ := List.any_eq_true.mp hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      obtain ⟨c0, θ0, s0, k0, f0, kr0, rfl, g1, g2, g3, -, -, g5, g6, g7, g8, -, -, -, -, g13, -⟩ := classAt_spec hin.1
      have hss := hin.2
      simp only [g1, Option.any_some, beq_iff_eq] at hss
      subst hss
      obtain ⟨c1, us, d, i, fs, e, hc, hd, hus⟩ := hasV_data hv
      cases e
      obtain ⟨hdm, p, hp, rfl⟩ := findCtor_mem hc
      have hcq := g13 d hdm (hd.trans g5.symm) p hp
      cases hown with
      | adt ho _ =>
      have ho := ho q' hq' hcq.symm
      have g1' : (L.sig R).cmap.kinds c0 θ0 = some (s0, [k0]) := g1
      obtain ⟨-, ⟨d2, i2, fs2, a1, -, a3⟩, -⟩ := H.hyps.data _ _ _ _ _ g1' g7 g2
      rw [← hcq, hc] at a1
      cases a1
      rw [a3] at hus
      cases hus with
      | cons _ hus =>
      cases hus
      rw [hcq] at hv ho ⊢
      exact .inl (H.hyps.up_class g3 g1' g2 (g5 ▸ g8) (linkGraph_abs H.base g6 g1) hv ho)
    · -- the instance is of a datatype with fields of such kinds
      simp only [nestInstB, Bool.and_eq_true] at hin
      obtain ⟨n1, n2⟩ := hin
      obtain ⟨c1, us, d, i, fs, e, hc, hd, hus⟩ := hasV_data hv
      cases e
      obtain ⟨hdm, p, hp, rfl⟩ := findCtor_mem hc
      have n2 := List.all_eq_true.mp n2 d hdm
      simp only [hd, bne_self_eq_false, Bool.false_or, List.all_eq_true, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq] at n2
      obtain ⟨⟨c0, θ0, s0, ks⟩, hm, ⟨rfl, h3'⟩, h4⟩ := n2 p hp
      have h3' : θ0 = L.instTargs R s0 := tysEqB_eq h3'
      subst h3'
      have hks := quotTab_kinds hm
      have n1 := List.all_eq_true.mp n1 _ hm
      simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at n1
      obtain ⟨⟨hnq, hnk⟩, hsc⟩ := n1
      have hks' : (L.sig R).cmap.kinds c0 (L.instTargs R s0) = some (s0, ks) := hks
      have hso := H.hyps.kinds.sort hks'
      have hg := H.typedTys.tags hks hes
      have hno : ∀ q' ∈ quotClasses R r L Q es, q'.c ≠ p.1 := fun q' hq' e => by
        obtain ⟨W', -, e', he'⟩ := quotClasses_mem hq'
        obtain ⟨c2, θ2, s2, k2, f2, kr2, rfl, -, g2, g3, -⟩ := classAt_spec he'
        cases H.hyps.inj _ _ _ _ _ g2 (h4.trans (by rw [e]))
        rw [hnq] at g3; cases g3
      have hcV : p.1 ∉ (badCtors R L) := by
        cases hfn with
        | adt hf _ => exact hf hno
        | other h => cases h
      refine .inr ⟨c0, ks, hks, h4, hnk, hg, H.wraps.tab _ _ _ _ hks' (typedInsts_sub hes), ?_, ?_,
        fun vs => H.hyps.ok.own hnq _ vs, fun vs hvs hst => ?_⟩
      · obtain ⟨-, ⟨d2, i2, fs2, a1, -, a3⟩, -⟩ := H.hyps.data _ _ _ _ _ hks' (typedInsts_sub hes) h4
        rw [hc] at a1
        cases a1
        rw [a3] at hus
        exact hasVs_iff.mpr hus
      · cases hown with
        | adt _ ho =>
        cases hfn with
        | adt _ hf => exact fun v hv => ⟨ho hno v hv, hf hno v hv⟩
        | other h => cases h
      · obtain ⟨b0, b1⟩ := hE (H.typedKinds.eqOk _ _ _ _ hks hes).1 hg hvs
        have h6 := t6 _ (hTab _ _ _ _ hks)
        simp only [hes, Bool.not_true, Bool.false_or, hso, Bool.and_eq_true] at h6
        rintro c3 tps3 vs3 s3 ks3 e hc3 -
        cases e
        exact ⟨_, _, _, hso, flat_adt t1 hTW hO hso h6.1 h6.2.1 (H.typedTys.fields hks hes) b0 b1 hst
          (.inr (headInv_holds hO (headInv_of_bad hm h4 (hcV))
            (Inox.Quotient.erase_simpleA _ h6.2.1) _)) hsc⟩
  -- the lowering keeps the equality of the values of these kinds
  have hCk : ∀ e, nestKind W.contains U.contains e = true →
      repKind (comparedSorts es.contains (L.sig R).clSorts) e = true := fun e h => nestKind_repKind
    (fun s hs => by
      have h1 := hW s (List.contains_iff_mem.mp hs)
      simp only [flatInstB, Bool.and_eq_true] at h1
      simp only [comparedSorts, typedInsts_sub h1.1, h1.2.2, Bool.and_self])
    (fun s hs => by
      have h1 := List.all_eq_true.mp hU s (List.contains_iff_mem.mp hs)
      simp only [nestOkB, Bool.and_eq_true] at h1
      simp only [comparedSorts, typedInsts_sub h1.1.1, h1.1.2, Bool.and_self]) h
  have hEk : ∀ e, nestKind W.contains U.contains e = true → repKind es.contains e = true := fun e h =>
    repKind_mono (fun s hs => by simp only [comparedSorts, Bool.and_eq_true] at hs; exact hs.1) (hCk e h)
  exact (up_own (P := linkProgram R r L) (Wk := fun k => (wrapsIn k).all (tauWrap L) = true)
    hO (fun _ h => h) (fun _ h => tauWraps_tuple h) (fun _ _ h => tauWraps_set h) (Q := fun v => Own (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L)
      (dataOf r) (quotClasses R r L Q es) v ∧ Fine (quotClasses R r L Q es) (badCtors R L) v) (T := L.instTargs R) (σ := L.srt)
    (fun k v' hk hg hwk h => by
      obtain ⟨v, -, b1, b2, b3⟩ := flat_up hO hTW hty H hW hk hg hwk h
      exact ⟨v, b1, b2, b3⟩)
    (fun vs ⟨h, h'⟩ => by
      cases h with | tuple h => ?_
      cases h' with
      | tuple h' => exact fun v hv => ⟨h v hv, h' v hv⟩
      | other h' => cases h')
    (fun B xs ⟨h, h'⟩ => by
      cases h with | set h => ?_
      cases h' with
      | set h' => exact fun v hv => ⟨h v hv, h' v hv⟩
      | other h' => cases h')
    (fun e h => H.hyps.storedEl (hCk e h)) (fun e _ _ h => H.hyps.storedVeq (hCk e h))
    (fun e _ h => H.hyps.storedNoFn (hEk e h)) hUp
    (sizeOf v' + 1)).1 k v' (Nat.lt_succ_self _) hk hg hwk hv ⟨hown, hfn⟩

/-- **The quotients of `nestClasses` have classes for the constructions of representations that are own.** -/
theorem nestClasses_ok (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : quotTypesCheck R L es = true)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) {q : ClassSig} (h : q ∈ nestClasses R r L Q es) :
    NestOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r)
      (quotClasses R r L Q es) q := by
  have hq := nestClasses_sub h
  have hW := quotClasses_flat hq
  unfold nestClasses at h
  dsimp only at h
  generalize flatInsts R r L (es.length + 1) (typedInsts R L es) = W at h hW
  split at h
  · cases h
  split at h
  swap
  · cases h
  next hU =>
  generalize nestInsts R r L Q es W (quotClasses R r L Q es) (es.length + 1) (typedInsts R L es) = U at h hU
  obtain ⟨-, h⟩ := List.mem_filter.mp h
  obtain ⟨e, -, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨he, hk⟩ := h
  obtain ⟨c, θ, s, k, f, kr, rfl, h1, h2, h3, -, -, h5, h6, h7, h8, -, -, -, -, h13, -⟩ := classAt_spec he
  simp only [h1, Bool.and_eq_true] at hk
  obtain ⟨hk, hni⟩ := hk
  have hty0 := hty
  simp only [quotTypesCheck, Bool.and_eq_true, List.all_eq_true] at hty0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1, -⟩, -⟩, -⟩, -⟩, t6⟩, -⟩, -⟩, -⟩ := hty0
  have hTab := quotTab_in R L
  have hE : ∀ {ks : List LK} {vs : List Value}, ks.all (repKind (typedInsts R L es).contains) = true →
      ks.all (setTags L.srt (L.instTargs R)) = true →
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tuple ks) (.TupleV vs) →
      vs.length = (ks.map (Inox.Lowered.kindTy L.srt (L.instTargs R))).length ∧
        ∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy L.srt (L.instTargs R))), HasE O R.program p.2 p.1 := by
    intro ks vs hk hg hv
    have := hasE_of_has (k := .tuple ks) H.typedKinds H.typedTys (fun _ h => h) (repKind_tuple.trans hk)
      ((setTagss_all _).trans hg) hv
    simp only [Inox.Lowered.kindTy, kindTys_map] at this
    cases this with
    | prim h => cases h
    | tuple a b => exact ⟨a, b⟩
  intro x' hx hown hfn
  have h1' : (L.sig R).cmap.kinds c θ = some (s, [k]) := h1
  have hs := H.typedKinds.quot h3 h1'
  have hg : setTags L.srt (L.instTargs R) k = true := by simpa using H.tys.tags h1 h7
  have hx' : HasV (dataOf r) x' (kindLowTy (quotData (dataOf r) L) k) := by
    obtain ⟨-, ⟨d2, i2, fs2, a1, -, a3⟩, -⟩ := H.hyps.data _ _ _ _ _ h1' h7 h2
    obtain ⟨c1, us, d, i, fs, e, hc, hd, hus⟩ := hasV_data hx
    cases e
    rw [hc] at a1
    cases a1
    rw [a3] at hus
    cases hus with | cons h _ => exact h
  obtain ⟨x, a1, a2, a3⟩ := nest_up hO hTW hty H hW hU hk hg (H.wraps.tab _ _ _ _ h1' h7 k (.head _)) hx' hown
    (classAt_bad he ▸ hfn)
  refine H.hyps.class_of_up h3 h1' h2 (h5 ▸ h8) h5 (linkGraph_abs H.base h6 h1) a1 ?_ a2
  obtain ⟨b0, b1⟩ := hE (ks := [k]) (vs := [x]) (H.typedKinds.eqOk _ _ _ _ h1' hs).1 (by simpa using hg)
    (.tupleCons a1 .tupleNil)
  have h6' := t6 _ (hTab _ _ _ _ h1)
  simp only [hs, Bool.not_true, Bool.false_or, H.hyps.kinds.sort h1', h3, Option.isNone_some,
    Bool.and_eq_true] at h6'
  rintro c1 tps1 vs1 s1 ks1 e hc1 -
  cases e
  exact ⟨_, _, _, H.hyps.kinds.sort h1', flat_adt t1 hTW hO (H.hyps.kinds.sort h1') h6'.1 h6'.2.1
    (H.tys.fields h1 h7) b0 b1 (by simpa using a3) (.inl (by simpa [H.hyps.kinds.sort h1'] using hni)) h6'.2.2⟩

end Inox.Certify
