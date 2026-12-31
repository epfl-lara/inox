/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Check
public import Inox.Certify.BagEqual
public import Inox.Certify.CallLink
public import Inox.Certify.NestLink
public import Inox.Joined.QuotCall
public import Inox.Joined.StoredClasses
public import Inox.Quotient.BagScalars
public import Inox.Quotient.BagShape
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
# The bags of the encoder in the query

The encoder of bags makes a bag a value of a quotient, whose representations are trees. `bagSigs` finds the
quotients of a link that are such bags, with the function of the query that gives the multiplicity of an
element, and `bagSigs_ok` proves that two trees of the query of equal multiplicities at every own element are
equivalent (`ExtOk`): the trees are what ones of the input are lowered to, whose keys are lowered to own
elements, and the calls of the query have the values of those of the input.
-/

namespace Inox.Certify
open Eo SmtEval Smtm Inox.Semantics Inox.Bridge Inox.Joined Inox.Lowered
open Inox.BagInput (BagLink linkOf)
open Inox.Bags (bagsCheck bagsCheck_sound)
open Inox.Quotient (ctorId Ev HasS HasE BoolRep GLaws fieldShapes ctors ctorSort ctorSort_ok shapeT argTy cmpSorts eqB cmp_shape)
open Inox.Quotient.Bag (Tree Trees Theory keys mul keys_of)

/-- The functions, the sorts and the constructors of the program are those of the encoder of bags, whose
equality `l.eq` is of its bags only. -/
def theoryB (l : BagLink) (P : Program) : Bool :=
  bagsCheck l.N l.inv l.bi l.eq l.b1 l.b2 P && (ctors P).all fun k => match sort_equality P (ctorId k) with
    | some f => f != l.eq || ctorId k == l.N.wrap
    | none => true

theorem theoryB_sound {l : BagLink} {P : Program} (h : theoryB l P = true) :
    Theory l.N l.eq l.b1 l.b2 l.inv l.bi P := by
  simp only [theoryB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hb, hall⟩ := h
  obtain ⟨hN, hP, hS, hE, -, -, h12, hW, hoT, -⟩ := bagsCheck_sound hb
  exact {
    names := hN, bags := hP, sort := hS, wrap := hW, equals := hE, params := h12
    trees := fun {c} hc => by
      obtain ⟨k, fs, h1⟩ := ctorSort_ok hc
      cases P with
      | Program fs' cs ss is eqm ft => exact hoT c k fs h1
    unique := fun {c} hc => by
      obtain ⟨k1, h1⟩ := Inox.Quotient.lookup_of_sort_equality hc
      obtain ⟨hm1, hid⟩ := Inox.Quotient.lookup_ctor_spec h1
      have := hall k1 hm1
      rw [hid, hc] at this
      simpa using this }

/-- The entry of the quotient of the entry `e` of `Quots.abs`, where its representations are the trees of the
encoder `l`, of elements of a kind that the query compares. -/
def bagSig (l : BagLink) (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es W : List Id)
    (e : Id × List Ty × Id) : Option ExtSig :=
  match classAt R r L Q es W e, L.ctorKinds R e.1 e.2.1, sort_equality R.program e.1 with
  | some q, some (_, [.data sT]), some f =>
    let T := L.instTargs R sT
    match L.ctorKinds R l.N.node T, L.ctorKinds R l.N.elem T, (L.sig R).funs l.N.get (funTargs R L l.N.get T) with
    | some (s1, [_, .data l1, .data l2]), some (s2, [k, _]), some (g, [k1, k2], kr) =>
      if q.hasF && !q.prop && f == l.eq && s1 == sT && l1 == sT && l2 == sT &&
          s2 == sT && L.srt sT == l.N.bag && k1.eqB k && k2.eqB (.data sT) && (kr.eqB .int || kr.eqB .prim) &&
          boundTys (L.sig R).tenv T && (heldSet R.funs R.ctors R.sorts).contains l.N.get &&
          es.contains sT then
        some ⟨q, g, kindLowTy (quotData (dataOf r) L) k⟩
      else none
    | _, _, _ => none
  | _, _, _ => none

/-- The quotients of the query that are bags of the encoder. -/
def bagSigs (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : List ExtSig :=
  match linkOf (R.funs.map fun | .FunDef f _ _ _ _ _ => f) R with
  | none => []
  | some l =>
    let W := flatInsts R r L (es.length + 1) (typedInsts R L es)
    let qs := quotClasses R r L Q es
    if theoryB l R.program && instsApart R L es &&
        qs.all fun q => (findCtor (dataOf r) q.c).all (·.1.name == q.d) then
      (Q.abs.filterMap (bagSig l R r L Q es W)).filter fun e => qs.contains e.q
    else []

section Keys
variable {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {N : Inox.Bags.Names} {K : Value → Prop}

/-- The keys of a tree of a kind of trees are of the kind of elements. -/
theorem keys_has {sT : Id} {θ : List Ty} (hθ : ∀ c tps ks, T c tps = some (sT, ks) → tps = θ)
    {k1 k2 k3 : LK} (hn : T N.node θ = some (sT, [k1, .data sT, .data sT]))
    (he : T N.elem θ = some (sT, [k2, k3])) {t : Value} (ht : Tree N K t) :
    Has T Cd (.data sT) t → ∀ k ∈ keys N t, Has T Cd k2 k := by
  induction ht with
  | leaf => simp
  | elem tps _ _ =>
    intro h k hk
    rw [Inox.Quotient.Bag.keys_elem, List.mem_singleton] at hk
    subst hk
    cases h with
    | data hc h _ =>
      cases hθ _ _ _ hc
      cases he.symm.trans hc
      cases h with | tupleCons h _ => exact h
  | node tps op _ _ ihl ihr =>
    intro h k hk
    rw [Inox.Quotient.Bag.keys_node, List.mem_append] at hk
    cases h with
    | data hc h _ =>
      cases hθ _ _ _ hc
      cases hn.symm.trans hc
      cases h with | tupleCons _ h =>
      cases h with | tupleCons hl h =>
      cases h with | tupleCons hr _ =>
      exact hk.elim (ihl hl k) (ihr hr k)

end Keys

variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

/-- The representation of a construction that has a class is the lowering of a value of the input. -/
theorem class_up (H : QuotBase (cmpSorts R.program) O R r L Q es F)
    {q : ClassSig} {W : List Id} {c s g : Id} {θ : List Ty} {k : LK}
    (he : classAt R r L Q es W (c, θ, g) = some q) (h1 : L.ctorKinds R c θ = some (s, [k])) {x' w : Value}
    (h : ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q
      (.ADTV q.c [] [x']) w) :
    ∃ x, Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) k x ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) k x x'
        (linkCT O (linkCd O R.program) R L) ∧
      HasE O R.program (Inox.Lowered.kindTy L.srt (L.instTargs R) k) x := by
  obtain ⟨c0, θ0, s0, k0, f, kr, e0, h1'', h2, h3, -, -, h5, h6, h7, h8, -⟩ := classAt_spec he
  cases e0
  cases h1.symm.trans h1''
  have h1' : (L.sig R).cmap.kinds c θ = some (s, [k]) := h1
  have hs := H.typedKinds.quot h3 h1'
  have hg : setTags L.srt (L.instTargs R) k = true := by simpa using H.tys.tags h1 h7
  obtain ⟨n, w', hn, -⟩ := h
  have h0 : ¬ n ≤ 0 := fun h0 => by rw [fcall_zero h0] at hn; cases hn
  rw [fcall_graph (linkGraph_abs H.base h6 h1) h0] at hn
  obtain ⟨-, _, _, x, _, e, -, hx, -, hvx, -⟩ := absBy_some hn
  cases e
  have := hasE_of_has (k := .tuple [k]) H.typedKinds H.typedTys (fun _ h => h)
    (repKind_tuple.trans (H.typedKinds.eqOk _ _ _ _ h1' hs).1) ((setTagss_all _).trans (by simpa using hg))
    (.tupleCons hx .tupleNil)
  simp only [Inox.Lowered.kindTy, kindTys_map] at this
  cases this with
  | prim h => cases h
  | tuple a b => exact ⟨x, hx, hvx, by simpa using b (x, Inox.Lowered.kindTy L.srt (L.instTargs R) k) (by simp)⟩

/-- **The trees of the query that agree at every own element are equivalent**, for the quotients of `bagSigs`. -/
theorem bagSigs_ok (hO : O.Sound) (hTW : O.TypingWF R.program)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) (hh : heldOk R.funs R.ctors R.sorts = true) {e : ExtSig}
    (h : e ∈ bagSigs R r L Q es) :
    ExtOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (quotClasses R r L Q es) e := by
  unfold bagSigs at h
  split at h
  · cases h
  next l _ =>
  dsimp only at h
  split at h
  swap
  · cases h
  next hc =>
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hTh, hap⟩, hqd⟩ := hc
  have Th := theoryB_sound hTh
  obtain ⟨h, hq⟩ := List.mem_filter.mp h
  have hq := List.contains_iff_mem.mp hq
  generalize flatInsts R r L (es.length + 1) (typedInsts R L es) = W at h
  obtain ⟨⟨c, θ, g0⟩, -, h⟩ := List.mem_filterMap.mp h
  unfold bagSig at h
  dsimp only at h
  split at h
  swap
  · cases h
  next q s sT f hcl hk hf =>
  split at h
  swap
  · cases h
  next s1 kn l1 l2 s2 k kv g k1 k2 kr hn he hg =>
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hqf, hqp⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hbag⟩, a1⟩, a2⟩, hkr⟩, hbd⟩, hhg⟩, hes⟩ := hc
  cases LK.eqB_eq _ _ a1
  cases LK.eqB_eq _ _ a2
  have hqc := classAt_spec hcl
  obtain ⟨c', θ', s', k', f', kr', e', h1, h2, h3, h3b, h4, h5, h6, h7, h8, h9, h10, h11, -, h13, -⟩ := hqc
  cases e'
  cases hk.symm.trans h1
  cases hf.symm.trans h3
  have h1' : (L.sig R).cmap.kinds c θ = some (s, [.data s2]) := h1
  have hrk : repKind es.contains (.data s2) = true := by simpa [repKind] using hes
  have hn' : (L.sig R).cmap.kinds l.N.node (L.instTargs R s2) = some (s2, [kn, .data s2, .data s2]) := hn
  have he' : (L.sig R).cmap.kinds l.N.elem (L.instTargs R s2) = some (s2, [k, kv]) := he
  have hθ : ∀ c tps ks, (L.sig R).kinds c tps = some (s2, ks) → tps = L.instTargs R s2 := fun c tps ks h =>
    (H.hyps.kinds.eqOk _ _ _ _ h hes).2.symm
  -- the constructor of the elements in the query
  obtain ⟨ce, hce⟩ := H.hyps.ctors _ _ _ _ he' hes
  obtain ⟨hke, ⟨d, i, fs, hfd, hdn, hfs⟩, hwr⟩ := H.hyps.data _ _ _ _ _ he' hes hce
  have hkr' : repKind es.contains k = true := by simpa using (List.all_eq_true.mp hke k (.head _))
  have hpk : PartsOk (dataOf r) (quotData (dataOf r) L) k := by
    refine partsOk_of_frag ?_ (hwr k (.head _))
    obtain ⟨hdm, hi⟩ := findCtor_spec hfd
    cases fs with
    | nil => cases hfs
    | cons y _ =>
      rw [← (List.cons.inj hfs).1]
      exact H.hyps.dataOk.fields d hdm _ (List.mem_of_getElem? hi) y (.head _)
  have hB : ∀ {x : Value}, Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data s2) x →
      HasE O R.program (Inox.Lowered.kindTy L.srt (L.instTargs R) (.data s2)) x →
      Trees O R.program l.N (BoolRep O R.program (LinkRep (cmpSorts R.program) O R.program)) (L.instTargs R s2) x := by
    intro x hx hxE
    refine Inox.Quotient.Bag.tree_of_shape Th hO hTW hxE (by simp [Inox.Lowered.kindTy, hbag]) ?_
    have := H.hyps.bools (H.hyps.repb _ _ _ _ _ h3 h1' h7) hx
    simpa [kShape, hbag] using this
  have hL := H.hyps.laws.bool
  intro a b wa wb hoa hob hagree
  obtain ⟨a0, ha, hva, hEa⟩ := class_up H hcl hk hoa
  obtain ⟨b0, hb, hvb, hEb⟩ := class_up H hcl hk hob
  have hTa := hB ha hEa
  have hTb := hB hb hEb
  obtain ⟨n, hn1⟩ := Inox.Quotient.Bag.equals_of_keys Th hO hL hTa hTb θ fun w hw => by
    have hwK : HasS O R.program (fieldShapes R.program) (BoolRep O R.program (LinkRep (cmpSorts R.program) O R.program))
        (shapeT (argTy l.N.T (L.instTargs R s2))) w :=
      (List.mem_append.mp hw).elim (keys_of hTa w) (keys_of hTb w)
    have hwk := (List.mem_append.mp hw).elim (keys_has hθ hn he hTa ha w) (keys_has hθ hn he hTb hb w)
    obtain ⟨w', hw1, hw2⟩ := lowering_to H.hyps.sound H.hyps.kinds H.hyps.reps H.hyps.laws H.hyps.low H.hyps.rep H.hyps.ok
      hpk hkr' hwk
    have hown := own_of_lowInst H hap (fun _ h => h) (List.all_eq_true.mp hqd) _ w' _ (Nat.lt_succ_self _)
      ⟨k, w, hkr', hwk, hw2, H.wraps.tab _ _ _ _ he' hes k (.head _)⟩ hw1
    have hcall : ∀ {t t' : Value}, Trees O R.program l.N (BoolRep O R.program (LinkRep (cmpSorts R.program) O R.program))
          (L.instTargs R s2) t → Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data s2) t →
        VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data s2) t t'
          (linkCT O (linkCd O R.program) R L) →
        ∃ m, fcall (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) m g [] [] [w', t'] =
          .Ok (.IntV (mul l.N (eqB O R.program) w t)) := by
      intro t t' ht hth hvt
      obtain ⟨m, hm⟩ := (Inox.Quotient.Bag.get_ev hO Th.names Th.bags (cmp_shape hO hL _) ht hwK
        (L.instTargs R s2) []).at
      have hm := FMono.fcall_sound hm
      have := H.applies
      have := H.selects
      have h0 : fcall (linkSrc (cmpSorts R.program) O R F) O R.program m l.N.get (L.instTargs R s2) [] [w, t] = _ :=
        call_heldOn hh H.held hhg hm
      obtain ⟨v', m', hv1, hv2⟩ := call_lowered hO hTW H.lowers.first H.lowers.lam H.lowers.unint (H.lowers.refs hO hTW H.source H.apps) H.lowers.constOk H.lowers.merges H.apps
        H.lowers.funs H.lowers.ctors H.lowers.none H.source H.lowers.inl hg
        (fun θ' h => by unfold funTargs at h; split at h <;> cases h; rfl) hbd hwk hth hw2.vk hvt h0
      rcases hkr with h | h <;> cases LK.eqB_eq _ _ h
      · obtain ⟨-, rfl⟩ := hv1
        exact ⟨m', hv2⟩
      · obtain ⟨-, rfl⟩ := hv1
        exact ⟨m', hv2⟩
    obtain ⟨m1, c1⟩ := hcall hTa ha hva
    obtain ⟨m2, c2⟩ := hcall hTb hb hvb
    have := hagree w' hw1 hown m1 m2 _ _ c1 c2
    simpa [trV] using this
  have := H.applies
  have := H.selects
  exact eqv_lowered hO hTW H.lowers.first H.lowers.lam H.lowers.unint (H.lowers.refs hO hTW H.source H.apps) H.lowers.constOk H.lowers.merges H.apps H.lowers.funs H.lowers.ctors H.lowers.none H.source
    H.lowers.inl (fun _ _ _ _ _ _ hP => by cases hP; exact ⟨hh, H.held⟩) (h4 hqf) (h3b hqf hqp)
    (fun θ' h => by unfold funTargs at h; split at h <;> cases h; rfl)
    (fun _ _ _ _ _ _ hP => by cases hP; exact h11) h9 ha hb hva hvb hn1

end Inox.Certify
