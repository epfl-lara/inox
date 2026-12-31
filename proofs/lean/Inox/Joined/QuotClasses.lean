/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotParts
public import Inox.Joined.QuotPred
public import Inox.Joined.StoredClasses
public import Inox.Joined.ElemGuard
public import Inox.Joined.Inhabited
public import Inox.Joined.HeadInv
public import Inox.Joined.ParamTyping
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
# The quotients of the query of a link

`quotClasses` gives the quotients of the query whose class functions and equivalences the checks of a
link show to be those of quotients of the input: the graph of the query then has what the clauses of
the solver say of them (`quotClasses_ok`), and the values of the variables of the query of the
datatypes of these quotients are their own classes (`quotClasses_vars`). The representations of these
quotients hold no quotient.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.QEquiv
open Inox.Quotient (HasE ctorSort fieldTys fieldTysB simpleA inList Stored detB detB_simple sq_closed)

/-! ## The instances without quotients -/

/-- The constructors of the instance `s` are of no quotient and of a sort without an invariant, declare fields
without refinements, with fields of kinds of `W`, and those of its datatype in the query are ones that they are lowered to. The lowering keeps the
equality of the values of `s`, so that sets of them hold different ones where these are lowered to different
values. -/
def flatInstB (R : InputRead) (r : TermSteps) (L : Link) (W : List Id) (s : Id) : Bool :=
  let tab := quotTab R L
  tab.all (fun (c, _, s', ks) => s' != s || (sort_equality R.program c).isNone && ks.all (repKind W.contains) &&
      (ctorSort R.program c).all (noInvB R.program) && ctorSimple R.program c) &&
    ((dataOf r).all fun d => d.name != quotData (dataOf r) L s || d.ctors.all fun k =>
      tab.any fun (c, θ, s', _) => s' == s && tysEqB θ (L.instTargs R s) && L.ctorAt R c θ == some k.1) &&
    (L.sig R).clSorts s

/-- The instances of `es` without quotients, by at most `n` rounds of leaving out others. -/
def flatInsts (R : InputRead) (r : TermSteps) (L : Link) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, es =>
    let es' := es.filter (flatInstB R r L es)
    if es'.length == es.length then es else flatInsts R r L n es'

/-- The type arguments that the link lowers the function `f` at `θ` with: these, or none, where it lowers
`f` whatever its type arguments. -/
def funTargs (R : InputRead) (L : Link) (f : Id) (θ : List Ty) : Option (List Ty) :=
  if ((L.sig R).funs f (some θ)).isSome then some θ else none

/-- The kind is one of sets of values of the instance `s`. -/
def isSetOf (s : Id) : LK → Bool
  | .mset _ (.data s') => s' == s
  | _ => false

/-- The typings that the query unfolds of sets of the type `T` that are parts of variables, and not
variables, are ones of the values of the input, which are lowered along the kinds of `es`. -/
def partSetsOk (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (T : Ty) : Bool :=
  (setPartsR r).all fun (p, _) => (match p with | .Variable _ => true | _ => false) ||
    !(varPart (dataOf r) (queryVars r) [] p).any (fun T' => tysEqB [T'] [T]) ||
    instsApart R L es && R.vars.all fun (x, _) => match L.ctx R x with
      | some (.Variable y, k) => partRoot p != some y || partKind R L es k
      | _ => true

/-- The body of the function `f` of the input is held (`heldTP`). -/
def bodyHeldB (R : InputRead) (f : Id) : Bool :=
  match lookup_fun R.funs f with
  | .Ok (.FunDef _ _ _ _ _ b) => heldTP (heldIds R.funs R.ctors R.sorts) (heldSet R.funs R.ctors R.sorts) b
  | _ => false

/-- An equivalence that the reader reads as a predicate is lowered to a predicate of the query that
no answer defines (`predFormsB`), and its body is held. -/
def predOkB (R : InputRead) (r : TermSteps) (Q : Quots) (L : Link) (f : Id) (o : Option (List Ty)) (g : Id)
    (ks : List LK) : Bool :=
  predFormsB (L.sig R) R.funs (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f o g ks &&
    bodyHeldB R f && !Q.ans.contains g

/-- The constructors of the query that constructors of the input are lowered to whose values may not satisfy the
invariant of their sort (`headInvB`). -/
def badCtors (R : InputRead) (L : Link) : List Id :=
  (quotTab R L).filterMap fun (c, θ, _, _) => if headInvB R.program c then none else L.ctorAt R c θ

/-- The function of the query that the equivalence `f` of a quotient is lowered to at `θ`, for representations of the
kind `k`: one that gives Booleans, or, where the reader reads `f` as a predicate, a predicate (`predOkB`). -/
def eqvAt (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (f : Id) (θ : List Ty) (k : LK) : Option Id :=
  match (L.sig R).funs f (funTargs R L f θ) with
  | some (gf, [k1, k2], kr) =>
    if k1.eqB k && k2.eqB k && (R.props.contains f && kr.eqB .any && predOkB R r Q L f (funTargs R L f θ) gf [k, k] ||
        !R.props.contains f && (kr.eqB .bool || kr.eqB .prim)) then some gf
    else none
  | _ => none

/-- What `eqvAt` gives is what the equivalence is lowered to. -/
theorem eqvAt_spec {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {f g : Id} {θ : List Ty} {k : LK}
    (h : eqvAt R r L Q f θ k = some g) : ∃ kr, (L.sig R).funs f (funTargs R L f θ) = some (g, [k, k], kr) ∧
      (R.props.contains f = false → kr = .bool ∨ kr = .prim) ∧
      (R.props.contains f = true → kr = .any ∧ predOkB R r Q L f (funTargs R L f θ) g [k, k] = true) := by
  unfold eqvAt at h
  split at h
  · next h1 =>
    split at h
    · next h2 =>
      cases h
      simp only [Bool.and_eq_true] at h2
      obtain ⟨⟨a3, a4⟩, a5⟩ := h2
      cases LK.eqB_eq _ _ a3
      cases LK.eqB_eq _ _ a4
      refine ⟨_, h1, fun hp => ?_, fun hp => ?_⟩
      · simp only [hp, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or, Bool.or_eq_true] at a5
        exact a5.imp (LK.eqB_eq _ _) (LK.eqB_eq _ _)
      · simp only [hp, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false, Bool.and_eq_true] at a5
        exact ⟨LK.eqB_eq _ _ a5.1, a5.2⟩
    · cases h
  · cases h

/-- The constructor `c` at `θ`, whose class function is `g`, as a quotient of the query, which is `full`
where its representations are of a kind of `W` and its sort has no invariant, and has no variables but those of the input otherwise. No other constructor is of its datatype, the query has a function
for its equivalence where this is lowered to one (`eqvAt`), and each variable of the query of its datatype is one of the
input, or of an element of a set whose typing the query unfolds: the sets of values of the datatype
that are of the input are lowered at the kind of the quotient. -/
def classAt (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es W : List Id)
    (e : Id × List Ty × Id) : Option Inox.Certify.ClassSig :=
  let (c, θ, g) := e
  let D := dataOf r
  match L.ctorKinds R c θ, L.ctorAt R c θ, sort_equality R.program c with
  | some (s, [k]), some c', some f =>
      let d := quotData D L s
      if Q.absAt c θ == some g && es.contains s &&
          qArg (foDatas D) (.ADTType d []) && boundTys (L.sig R).tenv θ && tysEqB (erase_all θ) θ &&
          (heldSet R.funs R.ctors R.sorts).contains f && (repKind W.contains k && (ctorSort R.program c).all (noInvB R.program) || (queryVars r).all fun (y, T) =>
            !tysEqB [T] [.ADTType d []] || (coreVars r).any fun p => p.1 == y && tysEqB [p.2] [T]) &&
          D.all (fun d' => d'.name != d || d'.ctors.all (·.1 == c')) &&
          ((coreVars r).all fun (y, T) =>
            !tysEqB [T] [.ADTType d []] || R.vars.any fun (x, _) => match L.ctx R x with
              | some (.Variable y', .data s') => y' == y && s' == s
              | _ => false) &&
          (R.vars.all fun (x, _) => match L.ctx R x with
            | some (.Variable y, k) => isSetOf s k || (queryVars r).all fun (y', T) =>
              y' != y || !tysEqB [T] [.SetType (.ADTType d [])]
            | _ => true) && partSetsOk R r L es (.SetType (.ADTType d [])) then
        some { d, c := c', g, f := (eqvAt R r L Q f θ k).getD "", full := repKind W.contains k && (ctorSort R.program c).all (noInvB R.program),
               prop := R.props.contains f, bad := badCtors R L, hasF := (eqvAt R r L Q f θ k).isSome }
      else none
  | _, _, _ => none

/-- The quotients of the query of the link `L`: those of the same datatype have the same class function. -/
def quotClasses (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) :
    List Inox.Certify.ClassSig :=
  let W := flatInsts R r L (es.length + 1) (typedInsts R L es)
  let qs := Q.abs.filterMap (classAt R r L Q es W)
  if W.all (fun s => (typedInsts R L es).contains s && flatInstB R r L W s) &&
      qs.all fun q => qs.all fun q' => q.d != q'.d || q.g == q'.g then qs
  else []

/-- The sorts of the input without quotients whose instances the link `L` matches with datatypes of the query,
each with one, for the quantifiers over these (`holdsQ`): each value of such a datatype is one that a value
of the sort is lowered to (`flat_up`). -/
def quotPairs (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : List (Id × List Ty × Id) :=
  let W := flatInsts R r L (es.length + 1) (typedInsts R L es)
  if W.all fun s => (typedInsts R L es).contains s && flatInstB R r L W s then
    L.sortPairs.filter fun (s, Ts, s') =>
      let i := (L.sig R).instOf s (erase_all Ts)
      W.contains i && L.srt i == s && tysEqB (L.instTargs R i) Ts && quotData (dataOf r) L i == s' &&
        qdOf R r L s' && detB (inList (quotInsts R L)) (.ADTType s Ts) && flatTyB R.sorts (.ADTType s Ts)
  else []

theorem quotTab_kinds {R : InputRead} {L : Link} {c s : Id} {θ : List Ty} {ks : List LK}
    (h : (c, θ, s, ks) ∈ quotTab R L) : L.ctorKinds R c θ = some (s, ks) := by
  obtain ⟨⟨⟨c0, i⟩, c'⟩, -, h⟩ := List.mem_filterMap.mp h
  obtain ⟨⟨s0, ks0⟩, hk, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  exact hk

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

/-- The lowering of the values of the instances `W`, without quotients: each value of the query of such
a kind is of one of the input. -/
theorem flat_up {E : Bool → Id → Bool} (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : quotTypesCheck R L es = true)
    (H : QuotBase E O R r L Q es F) {W : List Id}
    (hW : ∀ s ∈ W, (typedInsts R L es).contains s = true ∧ flatInstB R r L W s = true) {k : LK} {v' : Value}
    (hk : repKind W.contains k = true) (hg : setTags L.srt (L.instTargs R) k = true)
    (hτ : (wrapsIn k).all (tauWrap L) = true)
    (h : HasV (dataOf r) v' (kindLowTy (quotData (dataOf r) L) k)) :
    ∃ v, HasE O R.program (Inox.Lowered.kindTy L.srt (L.instTargs R) k) v ∧
      Has (L.sig R).kinds (quotVals E O R L es F) k v ∧
      VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k v v'
        (linkCT O (linkCd O R.program) R L) ∧
      Stored O R.program (Inox.Lowered.kindTy L.srt (L.instTargs R) k) v := by
  simp only [quotTypesCheck, Bool.and_eq_true, List.all_eq_true] at hty
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1, -⟩, -⟩, -⟩, -⟩, t6⟩, -⟩, -⟩, -⟩ := hty
  have hTab := quotTab_in R L
  have hB := H.hyps.kinds.eqOk
  have hW' : ∀ {s}, W.contains s = true → s ∈ W := fun h => List.contains_iff_mem.mp h
  have hq : ∀ c θ s ks, L.ctorKinds R c θ = some (s, ks) → W.contains s = true →
      sort_equality R.program c = none ∧ ks.all (repKind W.contains) = true ∧
        (∀ s0, ctorSort R.program c = some s0 → noInvB R.program s0 = true) ∧ ctorSimple R.program c = true := by
    intro c θ s ks h hs
    have h1 := (hW s (hW' hs)).2
    simp only [flatInstB, Bool.and_eq_true] at h1
    have h1 := List.all_eq_true.mp h1.1.1 _ (hTab _ _ _ _ h)
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, fun s0 h0 => by simpa [h0] using h1.1.2, h1.2⟩
  have hUp : CtorsUp (dataOf r) (L.sig R).cmap W.contains (L.instTargs R) (quotData (dataOf r) L) := by
    intro s c' d i fs hs hf hd
    have h1 := (hW s (hW' hs)).2
    simp only [flatInstB, Bool.and_eq_true, List.all_eq_true] at h1
    obtain ⟨hm, p, hp, rfl⟩ := findCtor_mem hf
    have h2 := h1.1.2 d hm
    simp only [hd, bne_self_eq_false, Bool.false_or, List.all_eq_true, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨⟨c, θ, s', ks⟩, hm, ⟨rfl, h3⟩, h4⟩ := h2 p hp
    have h3 : θ = L.instTargs R s' := tysEqB_eq h3
    exact ⟨c, ks, h3 ▸ h4, h3 ▸ quotTab_kinds hm⟩
  have hct : ∀ c s ks vs, (L.sig R).cmap.kinds c (L.instTargs R s) = some (s, ks) →
      W.contains s = true → vs.length = ks.length →
      (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy L.srt (L.instTargs R))), HasE O R.program p.2 p.1) →
      (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy L.srt (L.instTargs R))), Stored O R.program p.2 p.1) →
        ∃ env args, O.has_type R.program env (.ADTV c (L.instTargs R s) vs)
          (.ADTType (L.srt s) args) = true := by
    intro c s ks vs h hs hl hx hst
    have hes := (hW s (hW' hs)).1
    have h6 := t6 _ (hTab _ _ _ _ h)
    simp only [hes, Bool.not_true, Bool.false_or, H.hyps.kinds.sort h, Bool.and_eq_true] at h6
    exact ⟨_, _, flat_adt t1 hTW hO (H.hyps.kinds.sort h) h6.1 h6.2.1 (H.typedTys.fields h hes) (by simpa using hl) hx hst
      (.inl ((hq c _ s ks h hs).2.2.1 _ (H.hyps.kinds.sort h))) (hq c _ s ks h hs).2.2.2⟩
  -- the lowering keeps the equality of the values of these kinds
  have hCk : ∀ {e : LK}, repKind W.contains e = true →
      repKind (comparedSorts es.contains (L.sig R).clSorts) e = true := fun h => repKind_mono (fun s hs => by
    have h1 := hW s (hW' hs)
    simp only [flatInstB, Bool.and_eq_true] at h1
    simp only [comparedSorts, typedInsts_sub h1.1, h1.2.2, Bool.and_self]) h
  obtain ⟨v, a1, a2, a3, a4, a5⟩ := (up_stored (O := O) (Ps := R.program) (P := linkProgram R r L) (K := (L.sig R).cmap)
    (Cd := quotVals E O R L es F) (C := linkCodes E O R.program (linkCd O R.program))
    (CT := linkCT O (linkCd O R.program) R L) (D := dataOf r) (E := (typedInsts R L es).contains) (W := W.contains)
    (T := L.instTargs R) (σ := L.srt) (nm := quotData (dataOf r) L)
    hO (fun _ h => h) H.typedTys
    (fun _ _ _ _ _ h hs hc => ⟨(H.typedKinds.eqOk _ _ _ _ h hs).1,
      (H.hyps.data _ _ _ _ _ h (typedInsts_sub hs) hc).2⟩) H.hyps.kindsFn H.hyps.inj
    (fun h => H.hyps.kinds.sort h) hUp (fun s hs => (hW s (hW' hs)).1) (fun c θ s ks h hs => (hq c θ s ks h hs).2.1)
    (fun _ h => H.hyps.storedEl (hCk h)) (fun _ _ _ h => H.hyps.storedVeq (hCk h))
    (fun c θ s ks vs h hs => H.hyps.ok.own (hq c θ s ks h hs).1 θ vs) (fun _ h => h) hct
    (sizeOf v' + 1)).1 k v' (Nat.lt_succ_self _) hk hg (H.wraps.ok hτ) h
  exact ⟨v, a1, a2, vk_rep.mpr ⟨v, a4, a3⟩, a5⟩

omit [FunTyping] in
/-- `firstOrderCheck` checks what `M` matches. -/
theorem matchOk_of_firstOrder {xq : LK → Bool} {M : List (Id × List Ty × Id)}
    (h : firstOrderCheck R r L xq M = true) : matchOk R r L M = true := by
  simp only [firstOrderCheck, Bool.and_eq_true] at h
  exact h.1.2.2.2

/-- The datatypes of `quotPairs` have no values but those that values of their sorts are lowered to. -/
theorem quotPairs_up (hO : O.Sound) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L))
    (hsrc : sourceCheck r = true) (hty : quotTypesCheck R L es = true)
    (hM : matchOk R r L (quotPairs R r L es) = true)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) (D : Id → Prop) (u0 : Value → Value)
    (hDu : ∀ m ∈ quotPairs R r L es, D m.2.2 → ∀ v' E', O.has_type (linkProgram R r L) E' v' (.ADTType m.2.2 []) = true →
      (∀ E, env_types E = [] → O.has_type R.program E (u0 v') (.ADTType m.1 m.2.1) = true) ∧
        Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F)
          (fieldKindOfTy (L.sig R).instOf (.ADTType m.1 m.2.1)) (u0 v') ∧
        VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
          (fieldKindOfTy (L.sig R).instOf (.ADTType m.1 m.2.1)) (u0 v') v' (linkCT O (linkCd O R.program) R L)) :
    ∃ up, UpPairs O R.program (linkProgram R r L) (L.sig R)
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
      (quotVals (cmpSorts R.program) O R L es F) (linkCT O (linkCd O R.program) R L) up (quotPairs R r L es) ∧
      ∀ v' s' E', D s' → O.has_type (linkProgram R r L) E' v' (.ADTType s' []) = true → up v' = u0 v' := by
  have hD : DataOk (dataOf r) := by
    unfold sourceCheck at hsrc
    simp only [Bool.and_eq_true] at hsrc
    exact dataOk_of_check hsrc.1.1.1.1
  refine upPairs_of hO hTQ D u0 (fun m hm m' hm' he => ?_) (fun m hm _ v' E' ht => ?_) hDu
  · simp only [matchOk, List.all_eq_true, Bool.and_eq_true] at hM
    have := (hM m hm).2 m' hm'
    simp only [he, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact Prod.ext this.1 (Prod.ext (tysEqB_eq this.2) he)
  · unfold quotPairs at hm
    dsimp only at hm
    split at hm
    · next hW =>
      simp only [List.all_eq_true, Bool.and_eq_true] at hW
      obtain ⟨s, Ts, s'⟩ := m
      simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨-, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hm
      have h3 := tysEqB_eq h3
      simp only [qdOf, Bool.and_eq_true] at h5
      obtain ⟨⟨hw, hn⟩, hf⟩ := h5
      have hV : HasV (dataOf r) v' (.ADTType s' []) :=
        hasV_of_has_type_kC hO hTQ hD (Bool.and_eq_true_iff.mp hw).1 (progData_programWithR _ _ _ _ _) (sizeOf v' + 1) v' _ E'
          (Nat.lt_succ_self _) (by simp only [fieldTyN, List.isEmpty_nil, Bool.true_and]; exact hn)
          (by simp only [FragTy]; exact hf) ht
      obtain ⟨v, a1, a2, a3, a4⟩ := flat_up (k := .data ((L.sig R).instOf s (erase_all Ts))) hO hTW hty H hW
        h1 rfl rfl (by simpa only [kindLowTy, h4] using hV)
      simp only [Inox.Lowered.kindTy, h2, h3] at a1 a4
      refine ⟨v, fun E hE => ?_, a2, a3⟩
      simp only [quotTypesCheck, Bool.and_eq_true] at hty
      have hc := flat_closed hty.1.1.1.1.1.1.1.1 hTW hO a1 a4 ⟨h6, h7⟩
      obtain ⟨tys, vs⟩ := E
      cases hE
      have h8 : Intended.resolveT [] (Ty.ADTType s Ts) = .ADTType s Ts := Inox.QEquiv.resolveT_nil _
      rw [← h8] at hc
      exact hTW.detC _ _ (hc.inv hTW.rhs_sq (sq_equivalence.symm (sq_closed (by rw [h8]; exact detB_simple h6))))
    · cases hm

omit [FunTyping] [ByResults] in
/-- What `classAt` checks. -/
theorem classAt_spec {W : List Id} {e : Id × List Ty × Id} {q : Inox.Certify.ClassSig}
    (h : classAt R r L Q es W e = some q) : ∃ c θ s k f kr, e = (c, θ, q.g) ∧
      L.ctorKinds R c θ = some (s, [k]) ∧ L.ctorAt R c θ = some q.c ∧
      sort_equality R.program c = some f ∧ (q.hasF = true → q.prop = false → kr = .bool ∨ kr = .prim) ∧
      (q.hasF = true → (L.sig R).funs f (funTargs R L f θ) = some (q.f, [k, k], kr)) ∧
      q.d = quotData (dataOf r) L s ∧ Q.absAt c θ = some q.g ∧ es.contains s = true ∧
      qArg (foDatas (dataOf r)) (.ADTType q.d []) = true ∧ boundTys (L.sig R).tenv θ = true ∧
      erase_all θ = θ ∧ (heldSet R.funs R.ctors R.sorts).contains f = true ∧ ((q.full = true → repKind W.contains k = true ∧ (ctorSort R.program c).all (noInvB R.program) = true) ∧
        (q.full = false → ∀ y, (y, Ty.ADTType q.d []) ∈ queryVars r → (y, Ty.ADTType q.d []) ∈ coreVars r)) ∧
      (∀ d' ∈ dataOf r, d'.name = q.d → ∀ p ∈ d'.ctors, p.1 = q.c) ∧
      (∀ y, (y, Ty.ADTType q.d []) ∈ coreVars r → ∃ x, L.ctx R x = some (.Variable y, .data s)) ∧
      (∀ x y k', x ∈ R.vars.map Prod.fst → L.ctx R x = some (.Variable y, k') →
        (y, Ty.SetType (.ADTType q.d [])) ∈ queryVars r → ∃ A, k' = .mset A (.data s)) ∧
      partSetsOk R r L es (.SetType (.ADTType q.d [])) = true := by
  obtain ⟨c, θ, g⟩ := e
  unfold classAt at h
  dsimp only at h
  split at h
  · next s k c' f h1 h2 h3 =>
    split at h
    · next h5 =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h5
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩ := h5
        obtain ⟨kr, h4, hkr⟩ : ∃ kr, ((eqvAt R r L Q f θ k).isSome = true →
            (L.sig R).funs f (funTargs R L f θ) = some ((eqvAt R r L Q f θ k).getD "", [k, k], kr)) ∧
            ((eqvAt R r L Q f θ k).isSome = true → R.props.contains f = false → kr = .bool ∨ kr = .prim) := by
          cases he : eqvAt R r L Q f θ k with
          | none => exact ⟨.bool, fun h => by simp at h, fun h => by simp at h⟩
          | some g =>
            obtain ⟨kr, b1, b2, -⟩ := eqvAt_spec he
            exact ⟨kr, fun _ => b1, fun _ => b2⟩
        refine ⟨c, θ, s, k, f, kr, rfl, h1, h2, h3, hkr, h4, rfl, a1, a2, a6, a7, tysEqB_eq a8, a9, ⟨Bool.and_eq_true_iff.mp, fun hn y hy => ?_⟩,
          fun d' hd hn p hp => ?_, fun y hy => ?_, fun x y k' hx hc hy => ?_, a14⟩
        · simp only [Bool.or_eq_true, List.all_eq_true] at a10
          have := a10.resolve_left (by simpa using hn) _ hy
          simp only [tysEqB_refl, Bool.not_true, Bool.false_eq_true, false_or, List.any_eq_true, Bool.and_eq_true,
            beq_iff_eq] at this
          obtain ⟨p, hp, h1, h2⟩ := this
          have h2 := tysEqB_eq h2
          simp only [List.cons.injEq, and_true] at h2
          rwa [← h1, ← h2]
        · have := a11 d' hd
          simp only [hn, bne_self_eq_false, Bool.false_or, List.all_eq_true, beq_iff_eq] at this
          exact this p hp
        · have := a12 _ hy
          simp only [tysEqB_refl, Bool.not_true, Bool.false_or, List.any_eq_true] at this
          obtain ⟨⟨x, T⟩, -, hx⟩ := this
          refine ⟨x, ?_⟩
          split at hx
          · next y' s' he =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hx
            rw [he, hx.1, hx.2]
          · cases hx
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          have := a13 _ hp
          simp only [hc, Bool.or_eq_true, List.all_eq_true] at this
          rcases this with h | h
          · unfold isSetOf at h
            split at h
            · simp only [beq_iff_eq] at h
              subst h
              exact ⟨_, rfl⟩
            · cases h
          · simpa [tysEqB_refl] using h _ hy
    · cases h
  · cases h

omit [FunTyping] [ByResults] in
/-- The class that `classAt` gives is of a predicate where the reader reads its equivalence as one. -/
theorem classAt_propEq {W : List Id} {e : Id × List Ty × Id} {q : Inox.Certify.ClassSig}
    (h : classAt R r L Q es W e = some q) {f : Id} (hf : sort_equality R.program e.1 = some f) :
    q.prop = R.props.contains f := by
  obtain ⟨c, θ, g⟩ := e
  unfold classAt at h
  dsimp only at h hf
  split at h
  · next s k c' f' h1 h2 h3 =>
    rw [h3] at hf; cases hf
    split at h
    · cases h; rfl
    · cases h
  · cases h

omit [FunTyping] [ByResults] in
/-- The constructors that `classAt` gives a class are those of `badCtors`. -/
theorem classAt_bad {W : List Id} {e : Id × List Ty × Id} {q : Inox.Certify.ClassSig}
    (h : classAt R r L Q es W e = some q) : q.bad = badCtors R L := by
  obtain ⟨c, θ, g⟩ := e
  unfold classAt at h
  dsimp only at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

omit [FunTyping] [ByResults] in
/-- The values of a constructor that isn't lowered to one of `badCtors` satisfy the invariant of their sort. -/
theorem headInv_of_bad {c s c' : Id} {θ : List Ty} {ks : List LK} (h : (c, θ, s, ks) ∈ quotTab R L)
    (hc : L.ctorAt R c θ = some c') (hb : c' ∉ badCtors R L) : headInvB R.program c = true := by
  by_contra hn
  exact hb (List.mem_filterMap.mpr ⟨_, h, by simp only [hn, Bool.false_eq_true, ite_false]; exact hc⟩)

omit [FunTyping] [ByResults] in
/-- The classes of equivalences that give Booleans are of those that the reader doesn't read as
predicates. -/
theorem classAt_noProp {W : List Id} {e : Id × List Ty × Id} {q : Inox.Certify.ClassSig}
    (h : classAt R r L Q es W e = some q) (hp : q.prop = false) {f : Id}
    (hf : sort_equality R.program e.1 = some f) : R.props.contains f = false :=
  (classAt_propEq h hf).symm.trans hp

omit [FunTyping] [ByResults] in
/-- The equivalence of a class of a predicate is lowered to a predicate of the query (`predOkB`). -/
theorem classAt_pred {W : List Id} {e : Id × List Ty × Id} {q : Inox.Certify.ClassSig}
    (h : classAt R r L Q es W e = some q) (hq : q.hasF = true) (hp : q.prop = true) {f : Id}
    (hf : sort_equality R.program e.1 = some f) {g : Id} {ks : List LK} {kr : LK}
    (hk : (L.sig R).funs f (funTargs R L f e.2.1) = some (g, ks, kr)) :
    kr = .any ∧ predOkB R r Q L f (funTargs R L f e.2.1) g ks = true := by
  obtain ⟨c, θ, g0⟩ := e
  have hpe := classAt_propEq h hf
  unfold classAt at h
  dsimp only at h hf hk
  split at h
  · next s k c' f' h1 h2 h3 =>
    rw [h3] at hf; cases hf
    split at h
    · cases h
      obtain ⟨g', he⟩ := Option.isSome_iff_exists.mp hq
      obtain ⟨kr', b1, -, b3⟩ := eqvAt_spec he
      rw [hk] at b1; cases b1
      exact b3 (hpe ▸ hp)
    · cases h
  · cases h

omit [FunTyping] [ByResults] in
theorem quotClasses_mem {q : Inox.Certify.ClassSig} (h : q ∈ quotClasses R r L Q es) :
    ∃ W : List Id, (∀ s ∈ W, (typedInsts R L es).contains s = true ∧ flatInstB R r L W s = true) ∧
      ∃ e, classAt R r L Q es W e = some q := by
  unfold quotClasses at h
  dsimp only at h
  split at h
  · next hW =>
    obtain ⟨e, -, h⟩ := List.mem_filterMap.mp h
    exact ⟨_, fun s hs => by
      simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp hW).1 s hs, e, h⟩
  · cases h

/-- **The clauses of the solver hold of the quotients of the query** (`Certify.ClassOk`). -/
theorem quotClasses_ok (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : quotTypesCheck R L es = true)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) (hh : heldOk R.funs R.ctors R.sorts = true)
    {q : Inox.Certify.ClassSig} (h : q ∈ quotClasses R r L Q es) :
    Inox.Certify.ClassOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q := by
  obtain ⟨W, hW, e, he⟩ := quotClasses_mem h
  obtain ⟨c, θ, s, k, f, kr, rfl, h1, h2, h3, hkr, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, -⟩ := classAt_spec he
  have h1' : (L.sig R).cmap.kinds c θ = some (s, [k]) := h1
  have hty0 := hty
  simp only [quotTypesCheck, Bool.and_eq_true, List.all_eq_true] at hty0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1, -⟩, -⟩, -⟩, -⟩, t6⟩, -⟩, -⟩, -⟩ := hty0
  refine classOk_of H.hyps h3 h1' h2 (h5 ▸ h8) h5 (linkGraph_abs H.base h6 h1) (fun c' d i fs hf hd => ?_)
    (fun hfull x' hx => ?_) (fun hp x y hx hy => H.bools _ _ _ x y h3 (classAt_noProp he hp h3) hx hy)
    (fun hqf hp x y x' y' b n hx hy hvx hvy hc => ?_)
    (fun hqf hp x y x' y' hx hy rx ry hvx hvy => ?_)
  · obtain ⟨hm, p, hp, rfl⟩ := findCtor_mem hf
    exact h13 d hm (hd.trans h5.symm) p hp
  · obtain ⟨x, a1, a2, a3, a4⟩ := flat_up hO hTW hty H hW (h12.1 hfull).1
      (by simpa using H.tys.tags h1 h7) (H.wraps.tab _ _ _ _ h1 h7 k (.head _)) hx
    refine ⟨x, a2, ?_, a3⟩
    rintro c1 tps1 vs1 s1 ks1 e hc1 -
    cases e
    have h6 := t6 _ (quotTab_in R L _ _ _ _ h1)
    simp only [H.typedKinds.quot h3 h1', Bool.not_true, Bool.false_or, H.hyps.kinds.sort h1', h3, Option.isNone_some,
      Bool.and_eq_true] at h6
    exact ⟨_, _, _, H.hyps.kinds.sort h1', flat_adt t1 hTW hO (H.hyps.kinds.sort h1') h6.1 h6.2.1 (H.tys.fields h1 h7) rfl
      (by simpa using a1) (by simpa using a4)
      (.inl (by simpa [H.hyps.kinds.sort h1'] using (h12.1 hfull).2)) h6.2.2⟩
  · have := H.applies
    have := H.selects
    exact eqv_lowered hO hTW H.lowers.first H.lowers.lam H.lowers.unint (H.lowers.refs hO hTW H.source H.apps) H.lowers.constOk H.lowers.merges H.apps H.lowers.funs H.lowers.ctors H.lowers.none H.source
      H.lowers.inl (fun _ _ _ _ _ _ hP => by cases hP; exact ⟨hh, H.held⟩) (h4 hqf) (hkr hqf hp)
      (fun θ' h => by unfold funTargs at h; split at h <;> cases h; rfl)
      (fun _ _ _ _ _ _ hP => by cases hP; exact h11) h9 hx hy hvx hvy hc
  · -- an equivalence that is a predicate
    obtain ⟨rfl, hok⟩ := classAt_pred he hqf hp h3 (h4 hqf)
    simp only [predOkB, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨hpf, hbh⟩, hna⟩ := hok
    have := H.applies
    have := H.selects
    refine eqvP_lowered_of hO hTW H.lowers.first H.lowers.lam H.lowers.unint (H.lowers.refs hO hTW H.source H.apps) H.lowers.constOk H.lowers.merges H.apps
      H.lowers.funs H.lowers.ctors H.lowers.none H.source H.lowers.inl
      (fun _ _ _ _ _ _ hP => by cases hP; exact ⟨hh, H.held⟩) (H.predLow _ _ _ _ (h4 hqf) hna hpf) ?_
      (fun θ' h => by unfold funTargs at h; split at h <;> cases h; rfl)
      (fun _ _ _ _ _ _ hP => by cases hP; exact h11) h9 hx hy hvx hvy
      (H.hyps.laws.total c f θ x y h3 rx ry)
      (H.decided c f θ x y h3 ((classAt_propEq he h3).symm.trans hp) rx ry)
    intro fs cs ss is eqs ft hP tp ps body hfi
    simp only [InputRead.program, Program.Program.injEq] at hP
    obtain ⟨rfl, rfl, rfl, -⟩ := hP
    simp only [InputRead.program, Inox.Encoded.FunIn] at hfi
    obtain ⟨pts, r0, hl⟩ := hfi
    unfold bodyHeldB at hbh
    rw [hl] at hbh
    exact hbh

/-- What a value of the instance of a quotient is lowered to is its own class. -/
theorem quotClasses_low (H : QuotBase (cmpSorts R.program) O R r L Q es F)
    {q : Inox.Certify.ClassSig} {c s f : Id} {θ : List Ty} {k : LK}
    (h1 : L.ctorKinds R c θ = some (s, [k])) (h2 : L.ctorAt R c θ = some q.c)
    (h3 : sort_equality R.program c = some f) (h5 : q.d = quotData (dataOf r) L s)
    (h6 : Q.absAt c θ = some q.g) (h7 : es.contains s = true)
    (h8 : qArg (foDatas (dataOf r)) (.ADTType q.d []) = true)
    (h13 : ∀ d' ∈ dataOf r, d'.name = q.d → ∀ p ∈ d'.ctors, p.1 = q.c) {u v : Value}
    (hu : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data s) u)
    (hv : VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
      (.data s) u v (linkCT O (linkCd O R.program) R L)) (hT : HasV (dataOf r) v (.ADTType q.d [])) :
    Inox.Certify.ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q v v := by
  obtain ⟨w', a1, a2, a3⟩ := own_low H h1 h2 h3 h5 h7 h8 h13 hu hv hT
  exact ⟨1, w', by rw [fcall_graph (linkGraph_abs H.base h6 h1) (by decide)]; exact a1, a2, a3⟩

/-- A value of the same SMT value as one that is its own class is its own class as well. -/
theorem quotClasses_same (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hty : quotTypesCheck R L es = true) (H : QuotBase (cmpSorts R.program) O R r L Q es F)
    (hh : heldOk R.funs R.ctors R.sorts = true) {q : Inox.Certify.ClassSig}
    (h : q ∈ quotClasses R r L Q es) (hfull : q.full = true) {u v : Value} (hu : HasV (dataOf r) u (.ADTType q.d []))
    (hv : HasV (dataOf r) v (.ADTType q.d [])) (e : trV (dataOf r) u = trV (dataOf r) v)
    (hc : Inox.Certify.ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O
      (linkProgram R r L) (dataOf r) q v v) :
    Inox.Certify.ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O
      (linkProgram R r L) (dataOf r) q u u := by
  obtain ⟨-, ⟨n1, w1, a1, a2, -⟩, -, -⟩ := (quotClasses_ok hO hTW hty H hh h).total hfull u hu
  obtain ⟨n2, w2, b1, -, b3⟩ := hc
  obtain ⟨W, hW, p, he⟩ := quotClasses_mem h
  obtain ⟨c, θ, s, k, f, kr, -, h1, h2, h3, -, -, h5, h6, h7, h8, -⟩ := classAt_spec he
  have hG := linkGraph_abs H.base h6 h1
  obtain ⟨gg, hg, ht⟩ := graphTy_abs H.hyps (x := q.g)
    (g := { name := q.g, params := [(q.g, .ADTType q.d [])], ret := .ADTType q.d [] })
    h3 h1 hG (by rw [h5]; rfl) (by rw [h5]; rfl) (by rw [h5] at h8; exact h8)
  have ok : ∀ {n x y}, fcall (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) n
      q.g [] [] [x] = .Ok y → gg [x] = .Ok y := fun {n x y} h => by
    by_cases h0 : n ≤ 0
    · rw [fcall_zero h0] at h; cases h
    · rwa [fcall_graph hg h0] at h
  exact ⟨n1, w1, a1, a2, ((ht _ _ (.cons hu .nil) (ok a1)).2 _ _ (.cons hv .nil) (by simp [e]) (ok b1)).trans
    (b3.trans e.symm)⟩

/-- The value `v`, where it is one of the datatype of a quotient of the query that is `full`, is its own
class. -/
def OwnClass (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id)
    (F : Value → Prop) (v : Value) (T : Ty) : Prop :=
  ∀ q ∈ quotClasses R r L Q es, q.full = true → T = .ADTType q.d [] →
    Inox.Certify.ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q v v

/-- The elements of what the sets of the input are lowered to are their own classes. -/
theorem ownClass_set (H : QuotBase (cmpSorts R.program) O R r L Q es F) (x y : Id) (k : LK)
    (v v' : Value) (A : Ty) (hx : x ∈ R.vars.map Prod.fst) (hc : L.ctx R x = some (.Variable y, k))
    (hy : (y, Ty.SetType A) ∈ queryVars r)
    (hh : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) k v)
    (hk : VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) k v v'
      (linkCT O (linkCd O R.program) R L)) (hT : HasV (dataOf r) v' (.SetType A)) (B : Ty)
    (xs : List Value) (hv : v' = .SetV B xs) : ∀ u ∈ xs, OwnClass O R r L Q es F u A := by
  subst hv
  rintro u hu q hq - rfl
  obtain ⟨W, hW, e, he⟩ := quotClasses_mem hq
  obtain ⟨c, θ, s, k0, f, kr, -, h1, h2, h3, -, -, h5, h6, h7, h8, -, -, -, -, h13, -, h15, -⟩ := classAt_spec he
  obtain ⟨A', rfl⟩ := h15 x y k hx hc hy
  obtain ⟨_, _, e1, -, -, hxs⟩ := hasV_set hT
  cases e1
  cases hh with
  | mset hh _ _ =>
    unfold VK at hk
    obtain ⟨w, hw, hwu⟩ := hk.2 u hu
    exact quotClasses_low H h1 h2 h3 h5 h6 h7 h8 h13 (hh w hw) hwu (hxs u hu)

/-- A value of the datatype of a quotient that one of the input is lowered to is its own class. -/
theorem lowInst_own (H : QuotBase (cmpSorts R.program) O R r L Q es F) {q : Inox.Certify.ClassSig}
    (h : q ∈ quotClasses R r L Q es) (hap : instsApart R L es = true) {w : Value}
    (hl : LowInst O R L es F w) (hwT : HasV (dataOf r) w (.ADTType q.d [])) :
    Inox.Certify.ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q w w := by
  obtain ⟨W, hW, e, he⟩ := quotClasses_mem h
  obtain ⟨c, θ, s, k1, f, kr, -, h1, h2, h3, -, -, h5, h6, h7, h8, -, -, -, -, h13, -⟩ := classAt_spec he
  obtain ⟨c', us, d, i, fs, rfl, hc', hd, -⟩ := hasV_data hwT
  obtain ⟨hm, p, hp, rfl⟩ := findCtor_mem hc'
  rcases lowOf_data hl with ⟨s', u, hs', hu, hvk⟩ | ⟨hτ, -⟩
  swap
  · -- the constructor of the quotient is no wrapper of a type parameter
    exact absurd hτ (by rw [h13 d hm hd p hp, H.wraps.apart c θ s [k1] q.c h1 h7 h2]; simp)
  -- the instance is that of the quotient, as its constructor is lowered to that of the quotient
  obtain rfl : s' = s := by
    obtain ⟨c1, tps, vs, c2, tps', tps0, ks, us', rfl, e, k1, k2, -⟩ := vk_data_inv hvk
    cases e
    have := List.all_eq_true.mp (List.all_eq_true.mp hap (c1, tps0, s', ks)
      (List.mem_filter.mpr ⟨quotTab_in R L _ _ _ _ k2, hs'⟩)) (c, θ, s, _)
      (List.mem_filter.mpr ⟨quotTab_in R L _ _ _ _ h1, h7⟩)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
    refine this.resolve_right fun hne => hne ?_
    rw [h2, ← h13 d hm hd p hp]
    exact k1
  exact quotClasses_low H h1 h2 h3 h5 h6 h7 h8 h13 hu hvk hwT

/-- The elements of the parts of the variables that are sets whose typings the query unfolds are their own
classes. -/
theorem ownClass_part (H : QuotBase (cmpSorts R.program) O R r L Q es F) (x y : Id) (k : LK)
    (v v' : Value) (T : Ty) (p : Expr) (w : Value) (A : Ty) (hx : x ∈ R.vars.map Prod.fst)
    (hc : L.ctx R x = some (.Variable y, k)) (hp : SetPart r y v' T p w A)
    (hh : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) k v)
    (hk : VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) k v v'
      (linkCT O (linkCd O R.program) R L)) (B : Ty)
    (xs : List Value) (hv : w = .SetV B xs) : ∀ u ∈ xs, OwnClass O R r L Q es F u A := by
  subst hv
  by_cases hpv : ∃ y', p = .Variable y'
  · obtain ⟨y', rfl⟩ := hpv
    obtain ⟨hm, h1, h2, h3, h4, h5, h6, h7⟩ := hp
    cases h1
    cases h5
    exact ownClass_set H x y k v _ A hx hc (Inox.Lowered.mem_of_lookup h2) hh hk h6 B xs rfl
  rintro u hu q hq - rfl
  obtain ⟨W, hW, e, he⟩ := quotClasses_mem hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16⟩ := classAt_spec he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp.mem
  obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
  have h := List.all_eq_true.mp h16 t ht
  simp only [hp.ty, Option.any_some, tysEqB_refl, Bool.not_true, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hap, h⟩ := h.resolve_left fun h => by
    split at h
    · next y' e => exact hpv ⟨y', e⟩
    · cases h
  have hkp := h _ hx0
  simp only [hc, hp.root, bne_self_eq_false, Bool.false_or] at hkp
  have hl : LowInst O R L es F (.SetV B xs) := by
    by_cases hkr : repKind es.contains k = true ∧ (wrapsIn k).all (tauWrap L) = true
    · exact (lowOf_part H ⟨k, v, hkr.1, hh, hk, hkr.2⟩ hp.typed hp.part).1
    cases k <;> try (simp only [partKind, Bool.and_eq_true] at hkp; exact absurd hkp hkr)
    next ct ks =>
    simp only [partKind, Bool.and_eq_true] at hkp
    obtain hself | h := lowOf_tupdPart H hkp.1 hh hk hp.typed hp.part
    · obtain ⟨tps, vs, rfl⟩ := vk_tupd_adt hk
      cases hself.1
    · exact h.1
  obtain ⟨_, _, e1, -, -, hxs⟩ := hasV_set hp.setTyped
  cases e1
  exact lowInst_own H hq hap (lowOf_elem hl u hu) (hxs u hu)

omit [FunTyping] [ByResults] in
/-- Quotients of the query of the same datatype have the same class function. -/
theorem quotClasses_fun {q q' : Inox.Certify.ClassSig} (h : q ∈ quotClasses R r L Q es)
    (h' : q' ∈ quotClasses R r L Q es) (hd : q.d = q'.d) : q.g = q'.g := by
  unfold quotClasses at h h'
  dsimp only at h h'
  split at h
  · next hW =>
    rw [ite_eq_left hW] at h'
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hW
    exact (hW.2 q h q' h').resolve_left fun h => h hd
  · cases h

/-- Each type of elements of a set whose typing the query unfolds has a value that is its own class. -/
theorem ownClass_some (hO : O.Sound) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L))
    (hty : quotTypesCheck R L es = true) (hh : heldOk R.funs R.ctors R.sorts = true)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) (A : Ty)
    (hF : FragTy (dataOf r) A) (hA : setElTy R r L A = true) :
    ∃ v, O.has_type (linkProgram R r L) (.Env [] []) v A = true ∧ HasV (dataOf r) v A ∧
      OwnClass O R r L Q es F v A := by
  have hPD : ProgData (dataOf r) (linkProgram R r L) := progData_programWithR _ _ _ _ _
  have hD := H.hyps.dataOk
  simp only [setElTy, Bool.and_eq_true] at hA
  obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := hA
  obtain ⟨hfo, hin⟩ := foInB_spec p2
  obtain ⟨v, hv⟩ := inhabited_typed hO hTQ.toAnswered hTQ.admitsConsts (pt := false) (fun h => by cases h) _ _ p5
  have hv := hTQ.detC _ _ (hv.2 [])
  have hV : HasV (dataOf r) v A := QBindTy.hasV_C hO hTQ hD hPD (qTyB_spec p3) hF hv
  by_cases hq : ∃ q ∈ quotClasses R r L Q es, q.full = true ∧ A = .ADTType q.d []
  · obtain ⟨q, hq, hfull, rfl⟩ := hq
    obtain ⟨w, -, hw, hc⟩ := (quotClasses_ok hO hTW hty H hh hq).total hfull v hV
    obtain ⟨u, e, hu, ht⟩ := hasV_typed hO hTQ hD hPD (plainFields_spec p4) _ w _ (Nat.lt_succ_self _) hw hfo hin
    refine ⟨_, ht _, hu, fun q' hq' hfull' e' => ?_⟩
    simp only [Ty.ADTType.injEq, and_true] at e'
    obtain ⟨n, w', h1, h2, h3⟩ := quotClasses_same hO hTW hty H hh hq hfull hu hw e hc
    exact ⟨n, w', quotClasses_fun hq hq' e' ▸ h1, e' ▸ h2, h3⟩
  · exact ⟨v, hv, hV, fun q hq' h e => absurd ⟨q, hq', h, e⟩ hq⟩

/-- The value of a variable of the query of the datatype of a quotient is its own class. -/
theorem quotClasses_vars {vs' : List Value}
    (H : QuotCtx (cmpSorts R.program) O R r L Q es F (OwnClass O R r L Q es F) vs')
    {q : Inox.Certify.ClassSig} (h : q ∈ quotClasses R r L Q es) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs') {y : Id}
    (hy : (y, Ty.ADTType q.d []) ∈ queryVars r)
    {v : Value} (hv : lookup_var bs' y = .Ok v) (hT : HasV (dataOf r) v (.ADTType q.d [])) :
    Inox.Certify.ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q v v := by
  obtain ⟨bs, bs1, e1, hE, hP⟩ := H.vars
  rw [hbs] at e1; cases e1
  by_cases hyc : (y, Ty.ADTType q.d []) ∈ coreVars r
  · obtain ⟨W, hW, e, he⟩ := quotClasses_mem h
    obtain ⟨c, θ, s, k, f, kr, -, h1, h2, h3, -, -, h5, h6, h7, h8, -, -, -, -, h13, h14, -⟩ := classAt_spec he
    obtain ⟨x, hx⟩ := h14 y hyc
    obtain ⟨u, -, hu, v', hv', h0⟩ := hE x _ _ hx
    have h0 := h0 0 (Int.le_refl _)
    rw [fevalA] at h0
    cases hv.symm.trans h0
    exact quotClasses_low H.toQuotBase h1 h2 h3 h5 h6 h7 h8 h13 hu hv' hT
  · refine (hP.1 _ hy hyc v hv).2.2 q h (Bool.eq_true_of_ne_false fun hn => hyc ?_) rfl
    obtain ⟨W, hW, e, he⟩ := quotClasses_mem h
    obtain ⟨c, θ, s, k, f, kr, -, -, -, -, -, -, -, -, -, -, -, -, -, h12, -⟩ := classAt_spec he
    exact h12.2 hn y hy

/-- The variables of the query whose values are those of sets of the input, and the variables of the rests
of the sets whose typings the query unfolds. -/
def ownSetVars (R : InputRead) (r : TermSteps) (L : Link) : List Id :=
  ((queryVars r).map Prod.fst).filter fun y =>
    R.vars.any (fun (x, _) => match L.ctx R x with
      | some (.Variable y', _) => y' == y
      | _ => false) ||
    ((setPartsR r).any (fun t => y == t.2.1 || y == t.2.2) && (queryVars r).all fun p => p.1 != y ||
      match p.2 with
      | .SetType A => setElTy R r L A
      | _ => true)

/-- The elements of the sets `ownSetVars` of values of the datatype of a quotient are their own classes. -/
theorem quotClasses_sets {vs' : List Value}
    (H : QuotCtx (cmpSorts R.program) O R r L Q es F (OwnClass O R r L Q es F) vs')
    {q : Inox.Certify.ClassSig} (h : q ∈ quotClasses R r L Q es) (hfull : q.full = true) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs') {y : Id} (hy : y ∈ ownSetVars R r L)
    (hyT : (y, Ty.SetType (.ADTType q.d [])) ∈ queryVars r) {B : Ty} {xs : List Value}
    (hv : lookup_var bs' y = .Ok (.SetV B xs))
    (hT : HasV (dataOf r) (.SetV B xs) (.SetType (.ADTType q.d []))) :
    ∀ x ∈ xs, Inox.Certify.ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O
      (linkProgram R r L) (dataOf r) q x x := by
  obtain ⟨bs, bs1, e1, hE, hP⟩ := H.vars
  rw [hbs] at e1; cases e1
  have hy := (List.mem_filter.mp hy).2
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hy
  rcases hy with hy | ⟨hp, hall⟩
  · obtain ⟨⟨x, T⟩, hx, hc⟩ := List.any_eq_true.mp hy
    dsimp only at hc
    split at hc
    · next y' k he =>
      simp only [beq_iff_eq] at hc
      subst hc
      obtain ⟨u, -, hu, v', hv', h0⟩ := hE x _ _ he
      have h0 := h0 0 (Int.le_refl _)
      rw [fevalA] at h0
      cases hv.symm.trans h0
      exact fun x' hx' => ownClass_set H.toQuotBase x _ k u _ _ (List.mem_map_of_mem hx) he hyT hu hv' hT
        B xs rfl x' hx' q h hfull rfl
    · cases hc
  · have hn : (y, Ty.SetType (.ADTType q.d [])) ∉ coreVars r := fun hm => by
      have := (List.mem_filter.mp hm).2
      simp [hp] at this
    have hA := List.all_eq_true.mp hall _ hyT
    simp only [bne_self_eq_false, Bool.false_or] at hA
    exact fun x hx => (hP.1 _ hyT hn _ hv).2.2 hA B xs rfl x hx q h hfull rfl

end

end Inox.Joined
