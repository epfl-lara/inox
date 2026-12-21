/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Applications
import Inox.Lowered.IntendedBridge
import Inox.Lowered.ConjunctsSound
import Inox.Rules.FRespectsGraph
import Inox.Rules.AppInj

/-!
# Stage 6 intended-model link bridge

Connects the semantic intended-graph dispatchers (`Inox.Lowered.IntendedBridge`), extended
conjunct lowering (`Inox.Lowered.Conjuncts`, `Inox.Lowered.ConjunctsSound`), graph/oracle
equivalence (`Inox.Rules.FRespectsGraph`), and function-application injectivity
(`Inox.Rules.AppInj`) to the joined link pipeline (`Inox.Joined`) without touching
`Inox/Joined/Applications.lean`.

- **Computable link checkers (`Section 1`):** `intendedDispCheck`, `intendedDispPlainCheck`,
  `intendedLamsCCheck`, `negInCheck`, `propInCheck`, `lowerExOk`, `lowerExLit`, and
  `intendedLinkCheck` / `intendedLinkCheckDom` are purely computable `Bool` functions.
- **Graph respect and injectivity (`Section 2`):** `intendedBaseG`, `linkIntendedGraph`,
  `fRespects_intendedGraph`, `fRespects_intendedGraph_link`, and `appInj_intendedGraph*`
  discharge `GraphRespects`, `ExtRespects`, `FRespects`, and `AppInj`.
- **Link model & top-level query closure (`Sections 3–4`):** `IntendedLinkModelBase`,
  `intended_link_model_base`, `intended_link_model`, and `no_input_solution_intended_link`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Rules

/-! ## Section 1: Computable `IntendedBridge` and `Lowered.Conjuncts` Link Checkers -/

section BridgeCheckers

/-- The type-environment adapter mapping each linked application dispatcher to its input type. -/
def intendedTg (R : InputRead) (L : Link) : Id → Option Ty := L.appTy R

/-- The linked datatype sort names exposed to `dispCheck` / `dispPlainCheck`. -/
def intendedDs (R : InputRead) (L : Link) : List Id := L.dataSorts R

/-- The linked constructor names exposed to `dispCheck` / `dispPlainCheck`. -/
def intendedKs (L : Link) : List Id := L.κ.map Prod.fst

/-- All candidate dispatcher names (`L.ψ`, `L.ψr`, `L.gt`, `L.wa`) exposed to `dispCheck`. -/
def intendedGs (_R : InputRead) (L : Link) : List Id :=
  L.ψ.map Prod.snd ++ L.ψr.map Prod.snd ++ L.gt.map Prod.fst ++ L.wa.map Prod.fst

/-- All linked capture-closure constructor names exposed to `lamsCCheck`. -/
def intendedCsL (L : Link) : List Id := L.lc.map Prod.fst

theorem sig_dsorts_mem {R : InputRead} {L : Link} {s : Id}
    (h : (L.sig R).dsorts s = true) : s ∈ intendedDs R L := by
  simp only [Link.sig, Bool.and_eq_true, Link.dataKind, List.contains_iff_mem] at h
  exact h.1.1.1

private theorem mem_of_lookup_eq_some {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: xs, k, v, h => by
    simp only [List.lookup] at h
    by_cases ha : k == a
    · simp only [ha, Option.some.injEq] at h
      have hka := beq_iff_eq.mp ha
      subst h hka; exact .head _
    · simp only [ha] at h
      exact .tail _ (mem_of_lookup_eq_some h)

theorem sig_kinds_mem {R : InputRead} {L : Link} {c s : Id} {tps : List Ty} {ks : List LK}
    (h : (L.sig R).kinds c = some (s, tps, ks)) : c ∈ intendedKs L := by
  unfold Link.sig at h
  simp only at h
  cases hl : L.κ.lookup c with
  | none => simp [hl] at h
  | some c' => exact List.mem_map.mpr ⟨(c, c'), mem_of_lookup_eq_some hl, rfl⟩

theorem sig_ctors_mem {R : InputRead} {L : Link} {c c' : Id}
    (h : (L.sig R).ctors c = some c') : c ∈ intendedKs L := by
  unfold Link.sig at h
  simp only at h
  cases hl : L.κ.lookup c with
  | none => simp [hl] at h
  | some d => exact List.mem_map.mpr ⟨(c, d), mem_of_lookup_eq_some hl, rfl⟩

theorem intendedTg_mem {R : InputRead} {L : Link} {g : Id} {T : Ty}
    (h : intendedTg R L g = some T) : g ∈ intendedGs R L := by
  unfold intendedTg at h
  rcases appTy_cases h with ⟨x, hx, _⟩ | ⟨_, x, _, hx, _⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, h1⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(x, g), List.mem_of_find?_eq_some hx, rfl⟩)))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(x, g), List.mem_of_find?_eq_some hx, rfl⟩)))
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(g, T), mem_of_lookup_eq_some h1, rfl⟩))
  · exact List.mem_append_right _
      (List.mem_map.mpr ⟨(g, T), mem_of_lookup_eq_some h1, rfl⟩)

theorem sig_apps_mem {R : InputRead} {L : Link} {g : Id} {ks : List LK} {k : LK}
    (h : (L.sig R).apps g = some (ks, k)) : g ∈ intendedGs R L := by
  unfold Link.sig at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨T, hT, _⟩ := h
  exact intendedTg_mem hT

theorem sig_lamsC_mem {R : InputRead} {L : Link} {c : Id} {ps : List Param} {b : Expr} {h0 : Id}
    (h : (L.sig R).lamsC c = some (ps, b, h0)) : c ∈ intendedCsL L := by
  unfold Link.sig at h
  simp only at h
  cases hl : L.lc.lookup c with
  | none => simp [hl] at h
  | some p => exact List.mem_map.mpr ⟨(c, p), mem_of_lookup_eq_some hl, rfl⟩

/-- Computable check that `IntendedBridge`'s `dispCheck` holds for `(R, L)`. -/
def intendedDispCheck (R : InputRead) (L : Link) : Bool :=
  dispCheck R.program (L.sig R) (intendedTg R L) (L.sig R).dsorts (L.sig R).dtargs
    (intendedDs R L) (intendedKs L) (intendedKs L) (intendedGs R L) (intendedGs R L)

/-- Computable check that `IntendedBridge`'s `dispPlainCheck` holds for `(R, L)`. -/
def intendedDispPlainCheck (R : InputRead) (L : Link) : Bool :=
  dispPlainCheck R.program (L.sig R) (intendedTg R L) (L.sig R).dsorts (L.sig R).dtargs
    (intendedDs R L) (intendedKs L) (intendedKs L) (intendedGs R L) (intendedGs R L)

/-- Computable check that `IntendedBridge`'s `lamsCCheck` holds for `(R, L)`. -/
def intendedLamsCCheck (R : InputRead) (L : Link) : Bool :=
  lamsCCheck (L.sig R) (intendedTg R L) (intendedCsL L)

theorem dispCheck_of_dispPlainCheck {R : InputRead} {L : Link}
    (h : intendedDispPlainCheck R L = true) : intendedDispCheck R L = true := by
  unfold intendedDispPlainCheck dispPlainCheck at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

/-- Computable syntactic check for `Inox.Lowered.NegIn X e`. -/
def negInCheck (X : List Expr) : Expr → Bool
  | .PropNot (.Forall qs b) => X.any (exprEq 1000 · (.Forall qs b))
  | .PropNot (.FunctionInvocation f tps es) => X.any (exprEq 1000 · (.FunctionInvocation f tps es))
  | _ => true

theorem negInCheck_sound {X : List Expr} : ∀ {e : Expr}, negInCheck X e = true → NegIn X e := by
  intro e h
  refine ⟨fun qs b he => ?_, fun f tps es he => ?_⟩
  · subst he
    simp only [negInCheck, List.any_eq_true] at h
    obtain ⟨x, hx, heq⟩ := h
    rwa [← exprEq_eq 1000 x _ heq]
  · subst he
    simp only [negInCheck, List.any_eq_true] at h
    obtain ⟨x, hx, heq⟩ := h
    rwa [← exprEq_eq 1000 x _ heq]

mutual
/-- Computable structural check for `Inox.Lowered.PropIn X e` across `PropAnd`/`Assume`/`PropAssume`. -/
def propInCheck (X : List Expr) : Expr → Bool
  | .PropAnd es => propInCheckList X es
  | .Assume _ p => propInCheck X p
  | .PropAssume g p => propInCheck X g && propInCheck X p
  | e => negInCheck X e

def propInCheckList (X : List Expr) : List Expr → Bool
  | [] => true
  | e :: es => propInCheck X e && propInCheckList X es
end

mutual
theorem propInCheck_sound {X : List Expr} : ∀ (e : Expr), propInCheck X e = true → PropIn X e := by
  intro e h
  cases e with
  | PropAnd es =>
    unfold propInCheck at h
    rw [PropIn.eq_def]
    exact fun x hx => propInCheckList_sound es h x hx
  | Assume g p =>
    unfold propInCheck at h
    rw [PropIn.eq_def]
    exact propInCheck_sound p h
  | PropAssume g p =>
    unfold propInCheck at h
    simp only [Bool.and_eq_true] at h
    rw [PropIn.eq_def]
    exact ⟨propInCheck_sound g h.1, propInCheck_sound p h.2⟩
  | _ =>
    exact (PropIn.eq_def X _).mpr (negInCheck_sound h)

theorem propInCheckList_sound {X : List Expr} :
    ∀ (es : List Expr), propInCheckList X es = true → ∀ e ∈ es, PropIn X e
  | [], _, _, he => by cases he
  | e :: es, h, x, hx => by
    unfold propInCheckList at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with hxe | hx
    · rw [hxe]; exact propInCheck_sound e h.1
    · exact propInCheckList_sound es h.2 x hx
end

/-- Computable check that `q'` is lowered from `R.final` via `Inox.Lowered.lowerCEx`, supporting
nested `PropAnd`, `Assume`, and `PropAssume` around negated quantifiers. -/
def lowerExOk (R : InputRead) (L : Link) (M : List (Id × List Ty × Id)) (q' : Expr) : Bool :=
  match lowerCEx (L.sig R) L.lamCode M (lowerRf R L M q') (lowerRc R L M q')
      (Link.binders (R.final.headD (.BooleanLiteral true)) q') (boolExpr R.funs)
      (fun qs Γ => wctx Γ (L.wg R) L.ω qs) 1000 (L.ctx R) (typings R) (lowerInputs R) with
    | some c' => exprEq 1000 c' (lamSub L q')
    | none => false

/-- Computable check that the head constraint of `R.final` (if any) satisfies `PropIn (Link.exs R)`. -/
def propInHeadCheck (R : InputRead) : Bool :=
  match R.final.head? with
  | some c => propInCheck (Link.exs R) c
  | none => true

theorem propInHeadCheck_sound {R : InputRead} (h : propInHeadCheck R = true) :
    ∀ c ∈ R.final.head?, PropIn (Link.exs R) c := by
  intro c hc
  unfold propInHeadCheck at h
  rw [hc] at h
  exact propInCheck_sound c h

/-- Query arm acceptance combining `lowerOk`, `lowerExOk` (via `lowerCEx`), and `litOk`. -/
def lowerExLit (R : InputRead) (r : TermSteps) (L : Link) (q' : Expr) : Bool :=
  lowerOk R L (lowM R r L) q' ||
    (propInHeadCheck R && lowerExOk R L (lowM R r L) q') ||
    litOk L (L.wkeys R) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (queryOf r.tuples (appIds r) r.query) q'

/-- Computable check that a dispatcher in `(L.sig R).apps` does not return an ADT (`DispRes`
leaves ADT type-argument annotations on `VR.adt` unconstrained, whereas `HasV` requires `[]`). -/
def noDataApp (R : InputRead) (L : Link) (g : Inox.Semantics.Id) : Bool :=
  match (L.sig R).apps g with
  | some (_, .int) | some (_, .bool) | some (_, .code _) | none => true
  | some _ => false

/-- Computable check that no free-signature symbol exposes a `.data`/non-primitive dispatcher from
`L.sig R`. -/
def dispFreeRetOk (R : InputRead) (r : Inox.TermSteps) (L : Link) : Bool :=
  (Inox.Bridge.freeSigs r).all (fun s => s.app || s.fail || noDataApp R L s.name) &&
    (r.fns.apps.isEmpty ||
      (L.ψ.all (fun p => noDataApp R L p.2) &&
        L.ψr.all (fun p => noDataApp R L p.2) &&
        L.wa.all (fun p => noDataApp R L p.1)))

/-- Structural `IntendedBridge` + `Lowered.Conjuncts` link checker parameterized by dispatcher
checking (`plain` toggles `intendedDispPlainCheck` vs `intendedDispCheck`). -/
def intendedLinkCheckWith (plain : Bool) (qCheck : Expr → Bool)
    (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  linkCheckWith qCheck R r L &&
  (if plain then intendedDispPlainCheck R L else intendedDispCheck R L) &&
  intendedLamsCCheck R L &&
  dispFreeRetOk R r L &&
  L.lc.all (fun (c, ps, b, _) =>
    ((L.la.lookup c).getD []).all fun p => Inox.Semantics.occurs_free p.1 (.Lambda ps b)) &&
  (appRefsOf R r L).isEmpty &&
  !(witFlag R r L) &&
  L.fnT.isEmpty

theorem intendedLinkCheckWith_parts {plain : Bool} {qCheck : Expr → Bool}
    {R : InputRead} {r : TermSteps} {L : Link}
    (h : intendedLinkCheckWith plain qCheck R r L = true) :
    linkCheckWith qCheck R r L = true ∧
    (if plain then intendedDispPlainCheck R L else intendedDispCheck R L) = true ∧
    intendedLamsCCheck R L = true ∧
    dispFreeRetOk R r L = true ∧
    (∀ c ps b h, (c, ps, b, h) ∈ L.lc → ∀ p ∈ (L.la.lookup c).getD [],
      Inox.Semantics.occurs_free p.1 (.Lambda ps b) = true) ∧
    (appRefsOf R r L).isEmpty = true ∧
    witFlag R r L = false ∧
    L.fnT.isEmpty = true := by
  unfold intendedLinkCheckWith at h
  obtain ⟨h1, hfn⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2, hwf⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨h3, hRa⟩ := Bool.and_eq_true_iff.mp h2
  obtain ⟨h4, hLc⟩ := Bool.and_eq_true_iff.mp h3
  obtain ⟨h5, hDispRet⟩ := Bool.and_eq_true_iff.mp h4
  obtain ⟨h6, hLamsC⟩ := Bool.and_eq_true_iff.mp h5
  obtain ⟨hlc, hdisp⟩ := Bool.and_eq_true_iff.mp h6
  have hwf' : witFlag R r L = false := by simpa [Bool.not_eq_true'] using hwf
  have hLc' : ∀ c ps b h, (c, ps, b, h) ∈ L.lc → ∀ p ∈ (L.la.lookup c).getD [],
      Inox.Semantics.occurs_free p.1 (.Lambda ps b) = true := by
    intro c ps b hh hmem p hp
    have hall := List.all_eq_true.mp hLc (c, ps, b, hh) hmem
    exact List.all_eq_true.mp hall p hp
  exact ⟨hlc, hdisp, hLamsC, hDispRet, hLc', hRa, hwf', hfn⟩

/-- Intended-model link check at fixed `L` with plain-domain dispatcher conditions. -/
def intendedLinkCheckAt (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  intendedLinkCheckWith true (lowerExLit R r L) R r L

/-- Intended-model link check at fixed `L` with general domain dispatcher conditions. -/
def intendedLinkCheckDomAt (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  intendedLinkCheckWith false (lowerExLit R r L) R r L

/-- Intended-model link check over `{L with ur := []}` or `L.withRefs R r` (plain domain). -/
def intendedLinkCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  !(witFlag R r L) &&
    (intendedLinkCheckAt R r { L with ur := [] } ||
      (!(L.refsOf R).isEmpty && intendedLinkCheckAt R r (L.withRefs R r)))

/-- Intended-model link check over `{L with ur := []}` or `L.withRefs R r` (general domain). -/
def intendedLinkCheckDom (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  !(witFlag R r L) &&
    (intendedLinkCheckDomAt R r { L with ur := [] } ||
      (!(L.refsOf R).isEmpty && intendedLinkCheckDomAt R r (L.withRefs R r)))

theorem intendedLinkCheck_cases {R : InputRead} {r : TermSteps} {L0 : Link}
    (h : intendedLinkCheck R r L0 = true) :
    witFlag R r L0 = false ∧
      (intendedLinkCheckAt R r { L0 with ur := [] } = true ∨
        (!(L0.refsOf R).isEmpty = true ∧ intendedLinkCheckAt R r (L0.withRefs R r) = true)) := by
  unfold intendedLinkCheck at h
  obtain ⟨hnw, hrest⟩ := Bool.and_eq_true_iff.mp h
  have hw : witFlag R r L0 = false := by simpa [Bool.not_eq_true'] using hnw
  exact ⟨hw, (Bool.or_eq_true_iff.mp hrest).imp id Bool.and_eq_true_iff.mp⟩

theorem intendedLinkCheckDom_cases {R : InputRead} {r : TermSteps} {L0 : Link}
    (h : intendedLinkCheckDom R r L0 = true) :
    witFlag R r L0 = false ∧
      (intendedLinkCheckDomAt R r { L0 with ur := [] } = true ∨
        (!(L0.refsOf R).isEmpty = true ∧
          intendedLinkCheckDomAt R r (L0.withRefs R r) = true)) := by
  unfold intendedLinkCheckDom at h
  obtain ⟨hnw, hrest⟩ := Bool.and_eq_true_iff.mp h
  have hw : witFlag R r L0 = false := by simpa [Bool.not_eq_true'] using hnw
  exact ⟨hw, (Bool.or_eq_true_iff.mp hrest).imp id Bool.and_eq_true_iff.mp⟩

theorem intendedLinkCheckAt_of_intendedLinkCheck {R : InputRead} {r : TermSteps} {L0 : Link}
    (h : intendedLinkCheck R r L0 = true) :
    ∃ L, intendedLinkCheckAt R r L = true ∧
      linkProgram R r L0 = linkProgram R r L ∧
      freeBodies R r L0 = freeBodies R r L ∧
      (L0.sig R).ctors = (L.sig R).ctors ∧
      L0.refinements R = L.refinements R ∧
      L0.μ = L.μ ∧ L0.τ = L.τ ∧ L0.fnT = L.fnT ∧
      L0.appTy R = L.appTy R ∧
      L0.lm = L.lm ∧
      resultRefsOf R r L0 = resultRefsOf R r L ∧
      appRefsOf R r L0 = appRefsOf R r L ∧
      witFlag R r L0 = false := by
  obtain ⟨hw, h1 | ⟨_, h2⟩⟩ := intendedLinkCheck_cases h
  · exact ⟨{ L0 with ur := [] }, h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hw⟩
  · have hfb : freeBodies R r L0 = freeBodies R r (L0.withRefs R r) := by
      simp [Link.withRefs, freeBodies, freeBody]
    refine ⟨L0.withRefs R r, h2, ?_, hfb, rfl, (withRefs_refinements L0).symm,
      rfl, rfl, rfl, rfl, rfl, (withRefs_resultRefs L0).symm, ?_, hw⟩
    · unfold linkProgram; rw [← withRefs_refinements L0, ← hfb]
    · dsimp only [appRefsOf]; rw [withRefs_appRefs L0]

theorem intendedLinkCheckDomAt_of_intendedLinkCheckDom {R : InputRead} {r : TermSteps} {L0 : Link}
    (h : intendedLinkCheckDom R r L0 = true) :
    ∃ L, intendedLinkCheckDomAt R r L = true ∧
      linkProgram R r L0 = linkProgram R r L ∧
      freeBodies R r L0 = freeBodies R r L ∧
      (L0.sig R).ctors = (L.sig R).ctors ∧
      L0.refinements R = L.refinements R ∧
      L0.μ = L.μ ∧ L0.τ = L.τ ∧ L0.fnT = L.fnT ∧
      L0.appTy R = L.appTy R ∧
      L0.lm = L.lm ∧
      resultRefsOf R r L0 = resultRefsOf R r L ∧
      appRefsOf R r L0 = appRefsOf R r L ∧
      witFlag R r L0 = false := by
  obtain ⟨hw, h1 | ⟨_, h2⟩⟩ := intendedLinkCheckDom_cases h
  · exact ⟨{ L0 with ur := [] }, h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hw⟩
  · have hfb : freeBodies R r L0 = freeBodies R r (L0.withRefs R r) := by
      simp [Link.withRefs, freeBodies, freeBody]
    refine ⟨L0.withRefs R r, h2, ?_, hfb, rfl, (withRefs_refinements L0).symm,
      rfl, rfl, rfl, rfl, rfl, (withRefs_resultRefs L0).symm, ?_, hw⟩
    · unfold linkProgram; rw [← withRefs_refinements L0, ← hfb]
    · dsimp only [appRefsOf]; rw [withRefs_appRefs L0]

end BridgeCheckers

/-! ## Section 2: `intendedBaseG`, `GraphRespects`, `FRespects`, and `AppInj` -/

section GraphRespects

/-- Values that represent keys safely preserved by semantic equivalence (`EV`):
primitive values (integers, Booleans, bit-vectors, reals, floats, strings, etc.) and unary
wrapper constructors `ADTV c tps [.IntV _]`. -/
def isSafeKey : Value → Bool
  | .ADTV _ _ [.IntV _] => true
  | v => Inox.Encoded.IsPrim v

/-- Checks that `intendedMergeG`'s argument list is a 4-tuple `[IntV, SetV, MapV, MapV]` whose
keys are all safe under `EV`. -/
def safeKeys : List Value → Bool
  | [.IntV _, .SetV _ ks, .MapV _ _ xs _, .MapV _ _ ys _] =>
    ks.all isSafeKey &&
      xs.all (fun e => isSafeKey (entKey e)) &&
      ys.all (fun e => isSafeKey (entKey e))
  | _ => false

/-- Equivalence-respecting wrapper around `Inox.MergeFn.mergeG`. -/
noncomputable def intendedMergeG (vs : List Value) : Result Value :=
  if safeKeys vs then Inox.MergeFn.mergeG vs else .Stuck

/-- Predicate recognizing integer values. -/
def isIntV : Value → Bool
  | .IntV _ => true
  | _ => false

/-- The base graph for non-application/non-capture symbols (`L.υ`, `L.mg`, `L.cs`, `L.fps`, `L.lm`).
All dispatcher applications (`S.apps`) and capture lambdas (`S.lamsC`) are supplied by
`Inox.Lowered.intendedGraph`. -/
noncomputable def intendedBaseG (R : InputRead) (L : Link) : Graph :=
  fun x =>
    match L.υ.find? (·.2 == x) with
    | some (f, _) =>
      some fun _ =>
        .Ok (.IntV (Inox.Classes.classCode (interpAt R f ((L.θs.lookup f).getD []))))
    | none =>
      match L.mg.find? (·.h == x) with
      | some _ => some intendedMergeG
      | none =>
        match L.mg.find? (·.c == x) with
        | some _ => some fun _ => .Ok (.IntV 0)
        | none =>
          match L.cs.find? (·.1 == x) with
          | some (_, K, V) => some (constG K V)
          | none =>
            match L.fps.find? (·.1 == x) with
            | some (_, o) => some o.graph
            | none =>
              match L.lm.find? (·.1 == x) with
              | some _ =>
                match mergeGraph Inox.Classes.classCodeT R L x with
                | some fn => some fun vs => if vs.all isIntV then fn vs else .Stuck
                | none => none
              | none => none

/-- The intended graph for a link `(R, L)`: combines `dispG` for `(L.sig R).apps`, `lamG classCodes`
for `(L.sig R).lamsC`, and `intendedBaseG R L` for remaining link helpers. -/
noncomputable def linkIntendedGraph (O : Oracle) (R : InputRead) (L : Link) : Graph :=
  intendedGraph O R.program (L.sig R) (intendedTg R L) (.Env [] []) (intendedBaseG R L)

private theorem isPrim_ev {v w : Value} (h : Inox.Equivalent.EV v w) :
    Inox.Encoded.IsPrim v = Inox.Encoded.IsPrim w ∧
      (Inox.Encoded.IsPrim v = true → v = w) := by
  refine Inox.Equivalent.eqv_elim (motive := fun a b =>
    Inox.Encoded.IsPrim a = Inox.Encoded.IsPrim b ∧ (Inox.Encoded.IsPrim a = true → a = b))
    v w h (fun _ _ => ⟨rfl, fun _ => rfl⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros; exact ⟨rfl, fun h' => by cases h'⟩

private theorem isIntV_ev {v w : Value} (h : Inox.Equivalent.EV v w) :
    isIntV v = isIntV w ∧ (isIntV v = true → v = w) := by
  refine Inox.Equivalent.eqv_elim (motive := fun a b =>
    isIntV a = isIntV b ∧ (isIntV a = true → a = b)) v w h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u _; cases u <;> simp [isIntV]
  all_goals intros; exact ⟨rfl, fun h' => by cases h'⟩

private theorem ev_int_eq {i : Int} {w : Value} (h : Inox.Equivalent.EV (.IntV i) w) :
    w = .IntV i :=
  ((isPrim_ev h).2 rfl).symm

private theorem isSafeKey_ev {v w : Value} (h : Inox.Equivalent.EV v w) :
    isSafeKey v = isSafeKey w ∧ (isSafeKey v = true → v = w) := by
  refine Inox.Equivalent.eqv_elim (motive := fun a b =>
    isSafeKey a = isSafeKey b ∧ (isSafeKey a = true → a = b)) v w h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u _; cases u <;> simp [isSafeKey, Inox.Encoded.IsPrim]
  · intros; exact ⟨rfl, fun h' => by cases h'⟩
  · intros; exact ⟨rfl, fun h' => by cases h'⟩
  · intros; exact ⟨rfl, fun h' => by cases h'⟩
  · intros; exact ⟨rfl, fun h' => by cases h'⟩
  · intros; exact ⟨rfl, fun h' => by cases h'⟩
  · intro c tps xs ys hvs
    cases xs with
    | nil =>
      cases ys with
      | nil => exact ⟨rfl, fun h' => by cases h'⟩
      | cons _ _ => simp [Inox.Equivalent.EVs] at hvs
    | cons x xs' =>
      cases ys with
      | nil => simp [Inox.Equivalent.EVs] at hvs
      | cons y ys' =>
        simp only [Inox.Equivalent.EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at hvs
        cases xs' with
        | cons _ _ =>
          cases ys' with
          | nil => simp at hvs
          | cons _ _ =>
            simp only [isSafeKey]
            exact ⟨rfl, fun h' => by cases h'⟩
        | nil =>
          cases ys' with
          | cons _ _ => simp at hvs
          | nil =>
            have hx : isSafeKey (.ADTV c tps [x]) = isIntV x := by cases x <;> rfl
            have hy : isSafeKey (.ADTV c tps [y]) = isIntV y := by cases y <;> rfl
            obtain ⟨hi, he⟩ := isIntV_ev hvs.1
            exact ⟨by rw [hx, hy, hi], fun h' => by rw [hx] at h'; rw [he h']⟩
  · intros; exact ⟨rfl, fun h' => by cases h'⟩

private theorem evs_all_isPrim : ∀ {vs ws : List Value}, Inox.Equivalent.EVs vs ws →
    vs.all Inox.Encoded.IsPrim = ws.all Inox.Encoded.IsPrim ∧
      (vs.all Inox.Encoded.IsPrim = true → vs = ws)
  | [], [], _ => ⟨rfl, fun _ => rfl⟩
  | [], _ :: _, h => by simp [Inox.Equivalent.EVs] at h
  | _ :: _, [], h => by simp [Inox.Equivalent.EVs] at h
  | x :: xs, y :: ys, h => by
    simp only [Inox.Equivalent.EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at h
    obtain ⟨h1, e1⟩ := isPrim_ev h.1
    obtain ⟨h2, e2⟩ := evs_all_isPrim h.2
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨by rw [h1, h2], fun ⟨hx, hxs⟩ => by rw [e1 hx, e2 hxs]⟩

private theorem evs_all_isIntV : ∀ {vs ws : List Value}, Inox.Equivalent.EVs vs ws →
    vs.all isIntV = ws.all isIntV ∧ (vs.all isIntV = true → vs = ws)
  | [], [], _ => ⟨rfl, fun _ => rfl⟩
  | [], _ :: _, h => by simp [Inox.Equivalent.EVs] at h
  | _ :: _, [], h => by simp [Inox.Equivalent.EVs] at h
  | x :: xs, y :: ys, h => by
    simp only [Inox.Equivalent.EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at h
    obtain ⟨h1, e1⟩ := isIntV_ev h.1
    obtain ⟨h2, e2⟩ := evs_all_isIntV h.2
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨by rw [h1, h2], fun ⟨hx, hxs⟩ => by rw [e1 hx, e2 hxs]⟩

private theorem evs_all_isSafeKey : ∀ {xs ys : List Value}, Inox.Equivalent.EVs xs ys →
    xs.all isSafeKey = ys.all isSafeKey ∧ (xs.all isSafeKey = true → xs = ys)
  | [], [], _ => ⟨rfl, fun _ => rfl⟩
  | [], _ :: _, h => by simp [Inox.Equivalent.EVs] at h
  | _ :: _, [], h => by simp [Inox.Equivalent.EVs] at h
  | x :: xs, y :: ys, h => by
    simp only [Inox.Equivalent.EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at h
    obtain ⟨hs1, he1⟩ := isSafeKey_ev h.1
    obtain ⟨hs2, he2⟩ := evs_all_isSafeKey h.2
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨by rw [hs1, hs2], fun ⟨hx, hxs'⟩ => by rw [he1 hx, he2 hxs']⟩

private theorem em_safe_keys : ∀ {xs ys : List MapEntry}, Inox.Equivalent.EM xs ys →
    xs.all (fun e => isSafeKey (entKey e)) = ys.all (fun e => isSafeKey (entKey e))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Inox.Equivalent.EM] at h
  | _ :: _, [], h => by simp [Inox.Equivalent.EM] at h
  | .MapEntry a b :: xs, .MapEntry c d :: ys, h => by
    simp only [Inox.Equivalent.EM, Inox.Equivalent.map_cons, Bool.and_eq_true] at h
    simp only [List.all_cons]
    rw [show entKey (.MapEntry a b) = a from rfl, show entKey (.MapEntry c d) = c from rfl,
      (isSafeKey_ev h.1.1).1, em_safe_keys h.2]

private theorem lookK_ev {w : Value} : ∀ {xs ys : List MapEntry} {d d' : Value},
    Inox.Equivalent.EM xs ys → Inox.Equivalent.EV d d' →
    xs.all (fun e => isSafeKey (entKey e)) = true →
    Inox.Equivalent.EV (Inox.MergeFn.lookK w d xs) (Inox.MergeFn.lookK w d' ys)
  | [], [], d, d', _, hd, _ => by simpa [Inox.MergeFn.lookK] using hd
  | [], _ :: _, _, _, h, _, _ => by simp [Inox.Equivalent.EM] at h
  | _ :: _, [], _, _, h, _, _ => by simp [Inox.Equivalent.EM] at h
  | .MapEntry a b :: xs, .MapEntry c d0 :: ys, d, d', hxs, hd, hsx => by
    simp only [Inox.Equivalent.EM, Inox.Equivalent.map_cons, Bool.and_eq_true] at hxs
    simp only [List.all_cons, Bool.and_eq_true, entKey] at hsx
    obtain rfl := (isSafeKey_ev hxs.1.1).2 hsx.1
    simp only [Inox.MergeFn.lookK]
    split
    · exact hxs.1.2
    · exact lookK_ev hxs.2 hd hsx.2

private theorem removeK_em {w : Value} : ∀ {xs ys : List MapEntry},
    Inox.Equivalent.EM xs ys → xs.all (fun e => isSafeKey (entKey e)) = true →
    Inox.Equivalent.EM (Inox.MergeFn.removeK w xs) (Inox.MergeFn.removeK w ys)
  | [], [], _, _ => by simp [Inox.MergeFn.removeK, Inox.Equivalent.EM]
  | [], _ :: _, h, _ => by simp [Inox.Equivalent.EM] at h
  | _ :: _, [], h, _ => by simp [Inox.Equivalent.EM] at h
  | .MapEntry a b :: xs, .MapEntry c d0 :: ys, hxs, hsx => by
    simp only [Inox.Equivalent.EM, Inox.Equivalent.map_cons, Bool.and_eq_true] at hxs
    simp only [List.all_cons, Bool.and_eq_true, entKey] at hsx
    obtain rfl := (isSafeKey_ev hxs.1.1).2 hsx.1
    simp only [Inox.MergeFn.removeK]
    split
    · exact hxs.2
    · simp only [Inox.Equivalent.EM, Inox.Equivalent.map_cons, Bool.and_eq_true,
        Inox.Equivalent.eqv_refl, true_and]
      exact ⟨hxs.1.2, removeK_em hxs.2 hsx.2⟩

private theorem withoutK_em {ks : List Value} : ∀ {xs ys : List MapEntry},
    Inox.Equivalent.EM xs ys → xs.all (fun e => isSafeKey (entKey e)) = true →
    Inox.Equivalent.EM (Inox.MergeFn.withoutK ks xs) (Inox.MergeFn.withoutK ks ys)
  | [], [], _, _ => by simp [Inox.MergeFn.withoutK, Inox.Equivalent.EM]
  | [], _ :: _, h, _ => by simp [Inox.Equivalent.EM] at h
  | _ :: _, [], h, _ => by simp [Inox.Equivalent.EM] at h
  | .MapEntry a b :: xs, .MapEntry c d0 :: ys, hxs, hsx => by
    simp only [Inox.Equivalent.EM, Inox.Equivalent.map_cons, Bool.and_eq_true] at hxs
    simp only [List.all_cons, Bool.and_eq_true, entKey] at hsx
    obtain rfl := (isSafeKey_ev hxs.1.1).2 hsx.1
    simp only [Inox.MergeFn.withoutK]
    split
    · exact withoutK_em hxs.2 hsx.2
    · simp only [Inox.Equivalent.EM, Inox.Equivalent.map_cons, Bool.and_eq_true,
        Inox.Equivalent.eqv_refl, true_and]
      exact ⟨hxs.1.2, withoutK_em hxs.2 hsx.2⟩

private theorem takeK_em {xs xs' : List MapEntry} {d d' : Value}
    (hxs : Inox.Equivalent.EM xs xs') (hd : Inox.Equivalent.EV d d')
    (hsx : xs.all (fun e => isSafeKey (entKey e)) = true) :
    ∀ {ks : List Value} {acc acc' : List MapEntry},
      ks.all isSafeKey = true →
      Inox.Equivalent.EM acc acc' →
      acc.all (fun e => isSafeKey (entKey e)) = true →
      Inox.Equivalent.EM (Inox.MergeFn.takeK xs d ks acc) (Inox.MergeFn.takeK xs' d' ks acc') := by
  intro ks
  induction ks with
  | nil => intro acc acc' _ hacc _; exact hacc
  | cons k ks ih =>
    intro acc acc' hks hacc hsa
    simp only [List.all_cons, Bool.and_eq_true] at hks
    simp only [Inox.MergeFn.takeK]
    refine ih hks.2 ?_ ?_
    · simp only [Inox.Equivalent.EM, Inox.Equivalent.map_cons, Bool.and_eq_true,
        Inox.Equivalent.eqv_refl, true_and]
      exact ⟨lookK_ev hxs hd hsx, removeK_em hacc hsa⟩
    · simp only [List.all_cons, Bool.and_eq_true, entKey]
      refine ⟨hks.1, List.all_eq_true.mpr fun e he => ?_⟩
      exact (List.all_eq_true.mp hsa) e (Inox.MergeFn.mem_removeK he)

private theorem ev_setV_inv {A : Ty} {ks : List Value} {w : Value}
    (h : Inox.Equivalent.EV (.SetV A ks) w) :
    ∃ A' ks', w = .SetV A' ks' ∧ Inox.Equivalent.EVs ks ks' := by
  refine Inox.Equivalent.eqv_elim (motive := fun a b =>
    match a with
    | .SetV _ ks => ∃ A' ks', b = .SetV A' ks' ∧ Inox.Equivalent.EVs ks ks'
    | _ => True) (.SetV A ks) w h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u _; cases u <;> trivial
  · intros; trivial
  · intros; trivial
  · intro _ u _ ys _ hxs; exact ⟨u, ys, rfl, hxs⟩
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial

private theorem ev_mapV_inv {K V : Ty} {xs : List MapEntry} {d w : Value}
    (h : Inox.Equivalent.EV (.MapV K V xs d) w) :
    ∃ K' V' xs' d', w = .MapV K' V' xs' d' ∧
      erase K = erase K' ∧ erase V = erase V' ∧
      Inox.Equivalent.EM xs xs' ∧ Inox.Equivalent.EV d d' := by
  refine Inox.Equivalent.eqv_elim (motive := fun a b =>
    match a with
    | .MapV K V xs d => ∃ K' V' xs' d', b = .MapV K' V' xs' d' ∧
        erase K = erase K' ∧ erase V = erase V' ∧
        Inox.Equivalent.EM xs xs' ∧ Inox.Equivalent.EV d d'
    | _ => True) (.MapV K V xs d) w h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u _; cases u <;> trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro _ _ K' V' _ ys _ d' hK hV hys hd; exact ⟨K', V', ys, d', rfl, hK, hV, hys, hd⟩
  · intros; trivial
  · intros; trivial

private theorem evs_symm : ∀ {vs ws : List Value},
    Inox.Equivalent.EVs vs ws → Inox.Equivalent.EVs ws vs
  | [], [], _ => Inox.Equivalent.values_nil
  | [], _ :: _, h => by simp [Inox.Equivalent.EVs] at h
  | _ :: _, [], h => by simp [Inox.Equivalent.EVs] at h
  | _ :: vs, _ :: ws, h => by
    simp only [Inox.Equivalent.EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at h ⊢
    exact ⟨Inox.Equivalent.eqv_symm h.1, evs_symm h.2⟩

private theorem safeKeys_true_of_ev {vs ws : List Value}
    (h : Inox.Equivalent.EVs vs ws) (hs : safeKeys vs = true) : safeKeys ws = true := by
  cases vs with
  | nil => simp [safeKeys] at hs
  | cons v0 vs1 =>
    cases vs1 with
    | nil => simp [safeKeys] at hs
    | cons v1 vs2 =>
      cases vs2 with
      | nil => simp [safeKeys] at hs
      | cons v2 vs3 =>
        cases vs3 with
        | nil => simp [safeKeys] at hs
        | cons v3 vs4 =>
          cases vs4 with
          | cons _ _ => simp [safeKeys] at hs
          | nil =>
            cases v0 with
            | IntV _ =>
              cases v1 with
              | SetV _ _ =>
                cases v2 with
                | MapV _ _ _ _ =>
                  cases v3 with
                  | MapV _ _ _ _ =>
                    cases ws with
                    | nil => simp [Inox.Equivalent.EVs] at h
                    | cons w0 ws1 =>
                      cases ws1 with
                      | nil => simp [Inox.Equivalent.EVs, Inox.Equivalent.values_cons] at h
                      | cons w1 ws2 =>
                        cases ws2 with
                        | nil => simp [Inox.Equivalent.EVs, Inox.Equivalent.values_cons] at h
                        | cons w2 ws3 =>
                          cases ws3 with
                          | nil => simp [Inox.Equivalent.EVs, Inox.Equivalent.values_cons] at h
                          | cons w3 ws4 =>
                            cases ws4 with
                            | cons _ _ => simp [Inox.Equivalent.EVs, Inox.Equivalent.values_cons] at h
                            | nil =>
                              simp only [Inox.Equivalent.EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at h
                              obtain ⟨h0, h1, h2, h3, -⟩ := h
                              obtain rfl := ev_int_eq h0
                              obtain ⟨_, _, rfl, hks⟩ := ev_setV_inv h1
                              obtain ⟨_, _, _, _, rfl, _, _, hxs, _⟩ := ev_mapV_inv h2
                              obtain ⟨_, _, _, _, rfl, _, _, hys, _⟩ := ev_mapV_inv h3
                              simp only [safeKeys, Bool.and_eq_true] at hs ⊢
                              exact ⟨⟨(evs_all_isSafeKey hks).1 ▸ hs.1.1, (em_safe_keys hxs) ▸ hs.1.2⟩,
                                (em_safe_keys hys) ▸ hs.2⟩
                  | _ => simp [safeKeys] at hs
                | _ => simp [safeKeys] at hs
              | _ => simp [safeKeys] at hs
            | _ => simp [safeKeys] at hs

private theorem safeKeys_ev {vs ws : List Value} (h : Inox.Equivalent.EVs vs ws) :
    safeKeys vs = safeKeys ws :=
  Bool.eq_iff_iff.mpr
    ⟨safeKeys_true_of_ev h, fun hw => safeKeys_true_of_ev (evs_symm h) hw⟩

private theorem intendedMergeG_rl {vs ws : List Value} (h : Inox.Equivalent.EVs vs ws) :
    Inox.FEquivalent.RL Inox.Equivalent.EV (intendedMergeG vs) (intendedMergeG ws) := by
  by_cases hs : safeKeys vs = true
  · have hsw : safeKeys ws = true := (safeKeys_ev h).symm.trans hs
    cases vs with
    | nil => simp [safeKeys] at hs
    | cons v0 vs1 =>
      cases vs1 with
      | nil => simp [safeKeys] at hs
      | cons v1 vs2 =>
        cases vs2 with
        | nil => simp [safeKeys] at hs
        | cons v2 vs3 =>
          cases vs3 with
          | nil => simp [safeKeys] at hs
          | cons v3 vs4 =>
            cases vs4 with
            | cons _ _ => simp [safeKeys] at hs
            | nil =>
              cases v0 with
              | IntV _ =>
                cases v1 with
                | SetV _ _ =>
                  cases v2 with
                  | MapV _ _ _ _ =>
                    cases v3 with
                    | MapV _ _ _ _ =>
                      cases ws with
                      | nil => simp [Inox.Equivalent.EVs] at h
                      | cons w0 ws1 =>
                        cases ws1 with
                        | nil => simp [Inox.Equivalent.EVs, Inox.Equivalent.values_cons] at h
                        | cons w1 ws2 =>
                          cases ws2 with
                          | nil => simp [Inox.Equivalent.EVs, Inox.Equivalent.values_cons] at h
                          | cons w2 ws3 =>
                            cases ws3 with
                            | nil => simp [Inox.Equivalent.EVs, Inox.Equivalent.values_cons] at h
                            | cons w3 ws4 =>
                              cases ws4 with
                              | cons _ _ => simp [Inox.Equivalent.EVs, Inox.Equivalent.values_cons] at h
                              | nil =>
                                simp only [Inox.Equivalent.EVs, Inox.Equivalent.values_cons,
                                  Bool.and_eq_true] at h
                                obtain ⟨h0, h1, h2, h3, -⟩ := h
                                obtain rfl := ev_int_eq h0
                                obtain ⟨_, _, rfl, hks'⟩ := ev_setV_inv h1
                                obtain ⟨_, _, _, _, rfl, _, _, hxs', hd1'⟩ := ev_mapV_inv h2
                                obtain ⟨_, _, _, _, rfl, hK2, hV2, hys', hd2'⟩ := ev_mapV_inv h3
                                simp only [safeKeys, Bool.and_eq_true] at hs
                                obtain ⟨⟨hksS, hxsS⟩, hysS⟩ := hs
                                obtain rfl := (evs_all_isSafeKey hks').2 hksS
                                simp only [intendedMergeG, safeKeys, hksS, hxsS, hysS, Bool.and_self,
                                  ite_true, (em_safe_keys hxs') ▸ hxsS, (em_safe_keys hys') ▸ hysS,
                                  Inox.MergeFn.mergeG, Inox.FEquivalent.RL, Inox.Equivalent.RR]
                                refine Or.inr (Inox.Equivalent.ev_map' hK2 hV2 ?_ hd2')
                                refine takeK_em hxs' hd1' hxsS hksS (withoutK_em hys' hysS) ?_
                                exact List.all_eq_true.mpr fun e he =>
                                  (List.all_eq_true.mp hysS) e (Inox.MergeFn.mem_withoutK he)
                    | _ => simp [safeKeys] at hs
                  | _ => simp [safeKeys] at hs
                | _ => simp [safeKeys] at hs
              | _ => simp [safeKeys] at hs
  · have hns : safeKeys vs = false := Bool.eq_false_iff.mpr hs
    have hnsw : safeKeys ws = false := (safeKeys_ev h).symm.trans hns
    simp only [intendedMergeG, hns, hnsw]
    exact Inox.FEquivalent.RL.refl_ev _

private theorem constG_rl {K V : Ty} {vs ws : List Value} (h : Inox.Equivalent.EVs vs ws) :
    Inox.FEquivalent.RL Inox.Equivalent.EV (constG K V vs) (constG K V ws) := by
  cases vs with
  | nil => cases ws <;> simp_all [Inox.Equivalent.EVs, constG]; exact Inox.FEquivalent.RL.refl_ev _
  | cons v vs1 =>
    cases ws with
    | nil => simp [Inox.Equivalent.EVs] at h
    | cons w ws1 =>
      simp only [Inox.Equivalent.EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at h
      cases vs1 with
      | nil =>
        cases ws1 with
        | nil =>
          simp only [constG, Inox.FEquivalent.RL, Inox.Equivalent.RR]
          exact Or.inr (Inox.Equivalent.ev_map' rfl rfl Inox.Equivalent.map_nil h.1)
        | cons _ _ => simp at h
      | cons _ _ =>
        cases ws1 with
        | nil => simp at h
        | cons _ _ => simp only [constG]; exact Inox.FEquivalent.RL.refl_ev _

private theorem fpFn_prim_or_stuck (o : FpFn) (vs : List Value) :
    vs.all Inox.Encoded.IsPrim = true ∨ o.graph vs = .Stuck := by
  cases o <;> dsimp only [FpFn.graph] <;> repeat' split <;>
    first | (left; rfl) | (right; rfl)

private theorem fpFn_rl (o : FpFn) {vs ws : List Value} (h : Inox.Equivalent.EVs vs ws) :
    Inox.FEquivalent.RL Inox.Equivalent.EV (o.graph vs) (o.graph ws) := by
  by_cases hp : vs.all Inox.Encoded.IsPrim = true
  · obtain rfl := (evs_all_isPrim h).2 hp
    exact Inox.FEquivalent.RL.refl_ev _
  · have hnw : ws.all Inox.Encoded.IsPrim ≠ true := by
      rw [← (evs_all_isPrim h).1]; exact hp
    have hv := (fpFn_prim_or_stuck o vs).resolve_left hp
    have hw := (fpFn_prim_or_stuck o ws).resolve_left hnw
    rw [hv, hw]
    exact Inox.FEquivalent.RL.refl_ev _

theorem graphRespects_intendedBaseG (R : InputRead) (L : Link) :
    Inox.FEquivalent.GraphRespects (intendedBaseG R L) := by
  intro f fn hf vs ws hevs
  unfold intendedBaseG at hf
  split at hf
  · cases hf; exact Inox.FEquivalent.RL.refl_ev _
  · split at hf
    · cases hf; exact intendedMergeG_rl hevs
    · split at hf
      · cases hf; exact Inox.FEquivalent.RL.refl_ev _
      · split at hf
        · cases hf; exact constG_rl hevs
        · split at hf
          · cases hf; exact fpFn_rl _ hevs
          · split at hf
            · split at hf
              · cases hf
                by_cases hi : vs.all isIntV = true
                · obtain rfl := (evs_all_isIntV hevs).2 hi
                  exact Inox.FEquivalent.RL.refl_ev _
                · have hni : vs.all isIntV = false := Bool.eq_false_iff.mpr hi
                  have hniw : ws.all isIntV = false := (evs_all_isIntV hevs).1.symm.trans hni
                  simp only [hni, hniw]
                  exact Inox.FEquivalent.RL.refl_ev _
              · cases hf
            · cases hf

private theorem lamArgV_int {O : Oracle} {Ps : Program} {S : LSig} {Tg : Id → Option Ty}
    {C : Codes} {c x : Id} {w v : Value} (hO : O.Sound) (hFun : FunTys Tg)
    (h : LamArgV S C (TypedCd O Ps (.Env [] []) Tg) c x w v) : ∃ i, v = .IntV i := by
  rcases h with ⟨_, ⟨i, hw⟩, hvw⟩ | ⟨q, _, ⟨T, hT, hw⟩, hvr⟩
  · exact ⟨i, hvw.trans hw⟩
  · obtain ⟨Ts, U, rfl⟩ := hFun q T hT
    obtain ⟨ps', b', env', rfl⟩ := Inox.Lowered.typed_fn_closure hO hw
    obtain ⟨j, _, hj, -⟩ := Inox.Lowered.vr_closure hvr rfl
    exact ⟨j, hj⟩

private theorem lamsCCheck_lam_props {S : LSig} {Tg : Id → Option Ty} {csL : List Id}
    {c : Id} {ps : List Param} {b : Expr} {h0 : Id}
    (hc : c ∈ csL) (hl : lamsCCheck S Tg csL = true) (hS : S.lamsC c = some (ps, b, h0)) :
    ((S.lamArgs c).map Prod.fst).Nodup ∧
      ∀ z, occurs_free z (.Lambda ps b) = true → z ∈ (S.lamArgs c).map Prod.fst := by
  have h1 := List.all_eq_true.mp hl c hc
  rw [hS] at h1
  simp only [Bool.and_eq_true] at h1
  exact ⟨nodupB_spec h1.1.1.1.2,
    fun z hz => Inox.Lowered.free_lam_noDep_scoped h1.1.1.2 h1.1.2 hz⟩

theorem graphRespects_intendedGraph (O : Oracle) {R : InputRead} {L : Link}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF R.program)
    (hDisp : intendedDispCheck R L = true) (hLamsC : intendedLamsCCheck R L = true) :
    Inox.FEquivalent.GraphRespects (linkIntendedGraph O R L) := by
  have hAppTy : AppTyped O R.program (L.sig R) classCodes
      (TypedCd O R.program (.Env [] []) (intendedTg R L))
      (typedDom O R.program (.Env [] []) (intendedTg R L)) :=
    dispCheck_appTyped hO hTW (fun _ => sig_dsorts_mem) (fun _ _ => intendedTg_mem)
      (fun _ _ _ => sig_apps_mem) hDisp
  have hAppCg : AppCongr O R.program (L.sig R) classCodes
      (TypedCd O R.program (.Env [] []) (intendedTg R L))
      (typedDom O R.program (.Env [] []) (intendedTg R L)) :=
    dispCheck_appCongr hO hR hTW (fun _ => sig_dsorts_mem) (fun _ _ _ _ => sig_kinds_mem)
      (fun _ _ => sig_ctors_mem) (fun _ _ => intendedTg_mem) (fun _ _ _ => sig_apps_mem) hDisp
  have hFunTys : FunTys (intendedTg R L) :=
    dispCheck_funTys (fun _ _ => intendedTg_mem) hDisp
  have hAppsChk : appsCheck (L.sig R) (intendedTg R L) (L.sig R).dsorts
      (L.sig R).dtargs (intendedGs R L) = true := by
    unfold intendedDispCheck dispCheck at hDisp
    simp only [Bool.and_eq_true] at hDisp
    exact hDisp.2
  have hNoFn : ∀ g ks k, (L.sig R).apps g = some (ks, k) → noFnLKs ks = true :=
    fun g ks k hg => noFnLKs_of_FKs (appsCheck_fk (fun _ _ _ => sig_apps_mem) hAppsChk g ks k hg).1
  refine graphRespects_disp_lam (dispGraph_intendedGraph O R.program (L.sig R)
    (intendedTg R L) (.Env [] []) (intendedBaseG R L)) hAppTy hAppCg hNoFn ?_
  intro f fn hf
  cases hApp : (L.sig R).apps f with
  | some p => exact .inl ⟨p.1, p.2, rfl⟩
  | none =>
    right
    cases hLam : (L.sig R).lamsC f with
    | some pb =>
      obtain ⟨ps, b, h0⟩ := pb
      have hf' : fn = lamG classCodes (lamCE (L.sig R) classCodes
          (TypedCd O R.program (.Env [] []) (intendedTg R L)) f ps b) := by
        have hg := intendedGraph_lamC (O := O) (Ps := R.program) (S := L.sig R)
          (Tg := intendedTg R L) (env := .Env [] []) (baseG := intendedBaseG R L) hLam hApp
        dsimp only [linkIntendedGraph] at hf
        rw [hg] at hf
        exact (Option.some.inj hf).symm
      subst hf'
      obtain ⟨hnd, hfr⟩ := lamsCCheck_lam_props (sig_lamsC_mem hLam) hLamsC hLam
      have hG : Inox.FEquivalent.GraphRespects
          (fun y => if y = f then some (lamG classCodes (lamCE (L.sig R) classCodes
            (TypedCd O R.program (.Env [] []) (intendedTg R L)) f ps b)) else none) := by
        refine graphRespects_lamG_classCodes fun g fg hg => ?_
        split at hg
        · next hgf =>
          subst hgf
          refine ⟨_, (Option.some.inj hg).symm,
            lamCongr_lamCE hO hFunTys hnd hfr, lamClass_lamCE, fun vs ws w hvs hw => ?_⟩
          obtain ⟨env, rfl, het, hcap, hc⟩ := hw
          have hAll : vs.all isIntV = true := by
            refine List.all_eq_true.mpr fun v hv => ?_
            obtain ⟨k, hk, hmem⟩ := List.mem_iff_getElem.mp hv
            have hc' := List.forall₂_iff_get.mp hc
            have hlen : k < ((L.sig R).lamArgs g).length := by omega
            obtain ⟨u, _, harg⟩ := hc'.2 k hlen hk
            obtain ⟨i, hi⟩ := lamArgV_int hO hFunTys harg
            simp only [List.get_eq_getElem] at hi
            rw [← hmem, hi]
            rfl
          obtain rfl := (evs_all_isIntV hvs).2 hAll
          exact ⟨.ClosureV ps b env, ⟨env, rfl, het, hcap, hc⟩, Inox.Classes.Same.refl _⟩
        · cases hg
      exact hG f _ (by simp)
    | none =>
      dsimp only [linkIntendedGraph, intendedGraph] at hf
      rw [hApp, hLam] at hf
      exact graphRespects_intendedBaseG R L f fn hf

/-- Discharges `FRespects (linkIntendedGraph O R L) O P` from `O.Sound`, `O.Respects`, `O.TypingWF`,
computable `intendedDispCheck` + `intendedLamsCCheck`, and oracle extensional/typing WF transfer. -/
theorem fRespects_intendedGraph (O : Oracle) {R : InputRead} {L : Link} {P : Program}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF R.program) (hTP : O.TypingWF P)
    (hDisp : intendedDispCheck R L = true) (hLamsC : intendedLamsCCheck R L = true)
    (hExtWF : ∀ a a' b b', Inox.Equivalent.EV a a' → Inox.Equivalent.EV b b' →
      O.Det (.ext_equal P a b) (O.ext_equal P a b) → O.WF (.ext_equal P a' b'))
    (hTyWF : ∀ penv1 penv2 ps qs vs,
      Inox.Equivalent.EV
        (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
        (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types P penv1 vs ps) →
      O.WF (.params_have_types P penv2 vs qs)) :
    Inox.FEquivalent.FRespects (linkIntendedGraph O R L) O P :=
  Inox.Rules.fRespects_of_graph hO hR
    (graphRespects_intendedGraph O hO hR hTW hDisp hLamsC)
    (Inox.Rules.extRespects_of_oracle hO hTP hExtWF)
    (Inox.Rules.typesRespect_of_oracle hTP hTyWF)

/-- Discharges `FRespects (linkIntendedGraph O R L) O (linkProgram R r L0)` cleanly: `ExtRespects`
is discharged automatically because `linkProgram` uses `.NoFunctionEquality` (`NoExt`). -/
theorem fRespects_intendedGraph_link (O : Oracle) {R : InputRead} {r : TermSteps} {L0 L : Link}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hDisp : intendedDispCheck R L = true) (hLamsC : intendedLamsCCheck R L = true)
    (hTyWF : ∀ penv1 penv2 ps qs vs,
      Inox.Equivalent.EV
        (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
        (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types (linkProgram R r L0) penv1 vs ps) →
      O.WF (.params_have_types (linkProgram R r L0) penv2 vs qs)) :
    Inox.FEquivalent.FRespects (linkIntendedGraph O R L) O (linkProgram R r L0) :=
  fRespects_intendedGraph O hO hR hTW hTQ hDisp hLamsC
    (fun _ a' _ b' _ _ _ => Inox.Rules.noExt_ext_wf O (P := linkProgram R r L0) rfl a' b')
    hTyWF

/-- Derives `AppInj (linkIntendedGraph O R L) O P D s` via `Inox.Rules.appInj_classes`. -/
theorem appInj_intendedGraph (O : Oracle) {R : InputRead} {L : Link}
    {P : Program} {D : List Data}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF R.program) (hTP : O.TypingWF P)
    (hDisp : intendedDispCheck R L = true) (hLamsC : intendedLamsCCheck R L = true)
    (hExtWF : ∀ a a' b b', Inox.Equivalent.EV a a' → Inox.Equivalent.EV b b' →
      O.Det (.ext_equal P a b) (O.ext_equal P a b) → O.WF (.ext_equal P a' b'))
    (hTyWF : ∀ penv1 penv2 ps qs vs,
      Inox.Equivalent.EV
        (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
        (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types P penv1 vs ps) →
      O.WF (.params_have_types P penv2 vs qs))
    [Inox.Bridge.FunTyping] (s : Sig) :
    Inox.Rules.AppInj (linkIntendedGraph O R L) O P D s :=
  Inox.Rules.appInj_classes
    (fRespects_intendedGraph O hO hR hTW hTP hDisp hLamsC hExtWF hTyWF) s

/-- Derives `AppInj` over `linkProgram R r L0` via `fRespects_intendedGraph_link` and `appInj_classes`. -/
theorem appInj_intendedGraph_link (O : Oracle) {R : InputRead}
    {r : TermSteps} {L0 L : Link} {D : List Data}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hDisp : intendedDispCheck R L = true) (hLamsC : intendedLamsCCheck R L = true)
    (hTyWF : ∀ penv1 penv2 ps qs vs,
      Inox.Equivalent.EV
        (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
        (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types (linkProgram R r L0) penv1 vs ps) →
      O.WF (.params_have_types (linkProgram R r L0) penv2 vs qs))
    [Inox.Bridge.FunTyping] (s : Sig) :
    Inox.Rules.AppInj (linkIntendedGraph O R L) O (linkProgram R r L0) D s :=
  Inox.Rules.appInj_classes
    (fRespects_intendedGraph_link O hO hR hTW hTQ hDisp hLamsC hTyWF) s

theorem fRespects_intendedGraph_sq (O : Inox.Semantics.Oracle) {R : InputRead} {L : Link}
    {PW P : Inox.Semantics.Program}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF R.program) (hTPW : O.TypingWF PW)
    (hSQ : ∀ q q', Inox.QEquiv.SQ q q' → O.WF q → O.WF q')
    (hDisp : intendedDispCheck R L = true)
    (hLamsC : intendedLamsCCheck R L = true) :
    Inox.FEquivalent.FRespects (linkIntendedGraph O R L) O P :=
  Inox.Rules.fRespects_of_graph_sq hO hR hTPW hSQ
    (graphRespects_intendedGraph O hO hR hTW hDisp hLamsC)

theorem appInj_intendedGraph_sq (O : Inox.Semantics.Oracle) {R : InputRead} {L : Link}
    {PW P : Inox.Semantics.Program} {D : List Inox.Bridge.Data}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF R.program) (hTPW : O.TypingWF PW)
    (hSQ : ∀ q q', Inox.QEquiv.SQ q q' → O.WF q → O.WF q')
    (hDisp : intendedDispCheck R L = true)
    (hLamsC : intendedLamsCCheck R L = true)
    [Inox.Bridge.FunTyping] (s : Sig) :
    Inox.Rules.AppInj (linkIntendedGraph O R L) O P D s :=
  Inox.Rules.appInj_classes
    (fRespects_intendedGraph_sq O hO hR hTW hTPW hSQ hDisp hLamsC) s

theorem fRespects_intendedGraph_sq_link (O : Inox.Semantics.Oracle) {R : InputRead}
    {r : Inox.TermSteps} {L0 L : Link}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hSQ : ∀ q q', Inox.QEquiv.SQ q q' → O.WF q → O.WF q')
    (hDisp : intendedDispCheck R L = true)
    (hLamsC : intendedLamsCCheck R L = true) :
    Inox.FEquivalent.FRespects (linkIntendedGraph O R L) O (linkProgram R r L0) :=
  fRespects_intendedGraph_sq O hO hR hTW hTQ hSQ hDisp hLamsC

theorem appInj_intendedGraph_sq_link (O : Inox.Semantics.Oracle) {R : InputRead}
    {r : Inox.TermSteps} {L0 L : Link} {D : List Inox.Bridge.Data}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hSQ : ∀ q q', Inox.QEquiv.SQ q q' → O.WF q → O.WF q')
    (hDisp : intendedDispCheck R L = true)
    (hLamsC : intendedLamsCCheck R L = true)
    [Inox.Bridge.FunTyping] (s : Sig) :
    Inox.Rules.AppInj (linkIntendedGraph O R L) O (linkProgram R r L0) D s :=
  appInj_intendedGraph_sq O hO hR hTW hTQ hSQ hDisp hLamsC s

end GraphRespects

/-! ### Section 3: Intended-Model Link Semantics & Soundness -/

section IntendedLinkSemantics

private theorem find?_some_prop {α : Type _} {p : α → Bool} :
    ∀ {xs : List α} {a : α}, List.find? p xs = some a → p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    simp only [List.find?_cons] at h
    split at h
    · rename_i hx
      simp only [Option.some.injEq] at h
      subst h
      exact hx
    · exact find?_some_prop h

private theorem find?_fst_eq {β : Type _} {xs : List (Inox.Semantics.Id × β)}
    {k : Inox.Semantics.Id} {p : Inox.Semantics.Id × β}
    (h : List.find? (·.1 == k) xs = some p) : p.1 = k := by
  have hb := find?_some_prop h
  exact beq_iff_eq.mp hb

private theorem find?_snd_eq {α : Type _} {xs : List (α × Inox.Semantics.Id)}
    {k : Inox.Semantics.Id} {p : α × Inox.Semantics.Id}
    (h : List.find? (·.2 == k) xs = some p) : p.2 = k := by
  have hb := find?_some_prop h
  exact beq_iff_eq.mp hb

private theorem eq_fst_of_nodup_snd {α β : Type _} :
    ∀ {xs : List (α × β)}, (xs.map Prod.snd).Nodup →
      ∀ {a₁ a₂ : α} {b : β}, (a₁, b) ∈ xs → (a₂, b) ∈ xs → a₁ = a₂
  | [], _, _, _, _, h1, _ => by simp at h1
  | (_, _) :: xs, hnd, _, _, _, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hny, hnd'⟩
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · exact (Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm
    · exact False.elim (hny (by rw [← (Prod.mk.inj h1').2]; exact List.mem_map.mpr ⟨_, h2', rfl⟩))
    · exact False.elim (hny (by rw [← (Prod.mk.inj h2').2]; exact List.mem_map.mpr ⟨_, h1', rfl⟩))
    · exact eq_fst_of_nodup_snd hnd' h1' h2'

/-- Semantic domain typing obligation required for general (`plain = false`) `dispCheck`. -/
def IntendedDomHyps (O : Inox.Semantics.Oracle) (R : InputRead) (L : Link) : Prop :=
  ∀ g ks k, (L.sig R).apps g = some (ks, k) →
    ∀ vs, Inox.Lowered.Has (L.sig R).kinds
        (Inox.Lowered.TypedCd O R.program (Inox.Semantics.Env.Env [] []) (intendedTg R L))
        (.tuple ks) (Inox.Semantics.Value.TupleV vs) →
      Inox.Lowered.typedDom O R.program (Inox.Semantics.Env.Env [] []) (intendedTg R L) g vs

/-- Closure / higher-order function hypotheses needed by `lower_eval_intended` when
`L.lc`, `L.υ`, or `L.lm` are nonempty. -/
structure IntendedFunHyps (O : Inox.Semantics.Oracle) (R : InputRead) (L : Link) : Prop where
  lamsC_typed : ∀ (c : Inox.Semantics.Id) (ps : List Inox.Semantics.Param)
      (b : Inox.Semantics.Expr) (h : Inox.Semantics.Id) (env : Inox.Semantics.Env),
      (L.sig R).lamsC c = some (ps, b, h) →
      Inox.Semantics.env_types env = [] →
      Inox.Semantics.capture env (.Lambda ps b) = env →
      (∀ p ∈ (L.sig R).lamArgs c,
        ∃ w v, Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p.1 = .Ok w ∧
          Inox.Lowered.LamArgV (L.sig R) Inox.Lowered.classCodes
            (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) c p.1 w v) →
      Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L) h (.ClosureV ps b env)
  unints_eval : ∀ (f c g : Inox.Semantics.Id),
      (L.sig R).unints f = some (c, g) →
      ∀ (fuel : ℤ) (vs : List Inox.Semantics.Value) (r : Inox.Semantics.Value),
        Inox.Lowered.unintEval O R.program fuel f vs = .Ok r →
        ∃ w j B,
          Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L) g w ∧
          Inox.Lowered.classCodes j = some B ∧ B w ∧
          Inox.Semantics.fapplyA (Inox.Semantics.asmC Inox.Semantics.noGraph O R.program)
            Inox.Semantics.noGraph O R.program fuel w vs = .Ok r ∧
          ∃ gc, linkIntendedGraph O R L c = some gc ∧ gc [] = .Ok (.IntV j) ∧
          ∀ t, (L.sig R).utyp f = some t →
            ∃ gt, linkIntendedGraph O R L t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)
  unintsT_eval : ∀ (f : Inox.Semantics.Id) (θ : List Inox.Semantics.Ty) (c g : Inox.Semantics.Id),
      (L.sig R).unintsT f = some (θ, c, g) →
      ∀ (fuel : ℤ) (vs : List Inox.Semantics.Value) (r : Inox.Semantics.Value),
        Inox.Lowered.unintEvalAt O R.program fuel f θ vs = .Ok r →
        ∃ w j B,
          Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L) g w ∧
          Inox.Lowered.classCodes j = some B ∧ B w ∧
          Inox.Semantics.fapplyA (Inox.Semantics.asmC Inox.Semantics.noGraph O R.program)
            Inox.Semantics.noGraph O R.program fuel w vs = .Ok r ∧
          ∃ gc, linkIntendedGraph O R L c = some gc ∧ gc [] = .Ok (.IntV j)
  unints_rtyp : ∀ (f c g : Inox.Semantics.Id),
      (L.sig R).unints f = some (c, g) →
      ∀ (fuel : ℤ) (vs : List Inox.Semantics.Value) (r : Inox.Semantics.Value),
        Inox.Lowered.unintEval O R.program fuel f vs = .Ok r →
        ∀ t, (L.sig R).rtyp f = some t → Inox.Encoded.IsPrim r = true ∧
          ∃ gt, linkIntendedGraph O R L t = some gt ∧ gt [r] = .Ok (.BoolV true)
  gfuns_eval : ∀ (f g : Inox.Semantics.Id) (ks : List Inox.Lowered.LK) (k : Inox.Lowered.LK),
      (L.sig R).gfuns f = some (g, ks, k) →
      ∀ (fuel : ℤ) (tps : List Inox.Semantics.Ty) (tenv : List Inox.Semantics.TypeBinding)
        (vs : List Inox.Semantics.Value) (v : Inox.Semantics.Value),
        Inox.Lowered.Has (L.sig R).kinds
          (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) (.tuple ks) (.TupleV vs) →
        Inox.Semantics.fcallA (Inox.Semantics.asmC Inox.Semantics.noGraph O R.program)
          Inox.Semantics.noGraph O R.program fuel f tps tenv vs = .Ok v →
        Inox.Lowered.Has (L.sig R).kinds
          (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) k v ∧
          ∃ gg, linkIntendedGraph O R L g = some gg ∧ gg vs = .Ok v
  lams_eval : ∀ (P : Inox.Semantics.Program) (c : Inox.Semantics.Id)
      (ps : List Inox.Semantics.Param) (b : Inox.Semantics.Expr) (h : Inox.Semantics.Id)
      (n : ℕ) (caps : List (Inox.Semantics.Id × Inox.Semantics.Id)),
      (L.sig R).lams c = some (ps, b, h, n, caps) →
      ∀ (env : Inox.Semantics.Env),
        Inox.Semantics.env_types env = [] →
        Inox.Semantics.capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel,
          Inox.Semantics.fcallA (Inox.Semantics.asmC (linkIntendedGraph O R L) O P)
            (linkIntendedGraph O R L) O P fuel p.2 [] [] [] = .Ok w ∧
          Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p.1 = .Ok w) →
        ∀ (vs : List Inox.Semantics.Value),
          List.Forall₂
            (fun p w => Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p.1 = .Ok w ∧
              ∃ i, w = .IntV i)
            ((L.sig R).lamArgs c) vs →
          Inox.Lowered.Has (L.sig R).kinds
              (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) (.fn h n)
              (.ClosureV ps b env) ∧
            ∃ j B ps',
              Inox.Lowered.classCodes j = some B ∧ B (.ClosureV ps b env) ∧
              (Inox.Semantics.param_ids ps').Nodup ∧ (Inox.Semantics.param_ids ps').length = n ∧
              ∃ gc, linkIntendedGraph O R L c = some gc ∧ gc vs = .Ok (Inox.Lowered.mkClo h ps' j)

theorem IntendedFunHyps.empty {O : Inox.Semantics.Oracle} {R : InputRead} {L : Link}
    (hlc : L.lc = []) (hυ : L.υ = []) (hlm : L.lm = []) (hgf : L.gf = []) :
    IntendedFunHyps O R L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c ps b h env hlc'
    simp [Link.sig, hlc] at hlc'
  · intro f c g hu
    simp [Link.sig, hυ] at hu
  · intro f θ c g hu
    simp [Link.sig, hυ] at hu
  · intro f c g hu
    simp [Link.sig, hυ] at hu
  · intro f g ks k hg
    simp [Link.sig, hgf] at hg
  · intro P c ps b h n caps hlm'
    simp [Link.sig, hlm] at hlm'

/-- Extracted boolean components of `linkCheckWith qOk R r L = true`. -/
structure LinkChecks (qOk : Inox.Semantics.Expr → Bool) (R : InputRead)
    (r : Inox.TermSteps) (L : Link) : Prop where
  dataLink : dataLinkCheck R L (linkProgram R r L)
      (if dataLinkCheck R L (linkProgram R r L) L.sortPairs = true then L.sortPairs else []) = true
  free : ((Inox.Bridge.freeSigs r).zip (freeBodies R r L)).all (fun x =>
      if x.1.fail = true then failSigOk r L x.1
      else if x.1.app = true then appSigOk r L x.1
      else (((((L.sig R).apps x.1.name).isSome || L.υ.any (·.2 == x.1.name)) ||
        L.mg.any (fun m => m.h == x.1.name || m.c == x.1.name)) ||
        L.cs.any (·.1 == x.1.name)) || L.fps.any (·.1 == x.1.name) ||
        ((Inox.Bridge.kind (Inox.Bridge.dataOf r) x.1.ret).isSome &&
          Inox.Bridge.infer (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r) x.1.params x.2 ==
            Inox.Bridge.kind (Inox.Bridge.dataOf r) x.1.ret)) = true
  vars : R.vars.all (fun p =>
      isPrimTy p.2 || isDataTy p.2 || isFunTy p.2 ||
        (smKind L.τ (L.elemData R) p.2).isSome || isTupTy p.2 || isConvTy p.2) = true
  query : ∀ q ∈ Inox.Bridge.queryOf r.tuples (Inox.Bridge.appIds r) r.query, qOk q = true
  funs : ∀ f g, (f, g) ∈ L.φ → ∀ g' ks k, (L.sig R).funs f = some (g', ks, k) →
      funCheck (L.sig R) R.funs (List.map Inox.Bridge.funOf r.equations ++
        Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L)) f g' ks k = true
  γt : (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query).all
      (fun x => match L.pre x.1 with
        | some x0 =>
          (match List.lookup x0 R.vars with
            | some T' =>
              (primEq T' x.2 || fieldTyOk L.μ T' x.2 ||
                isFunTy T' && ((match x.2 with | .IntegerType => true | _ => false) &&
                  Option.all (fun g => (List.lookup g L.fnT).isNone) (List.lookup x0 L.ψ) ||
                  L.typedVar R r x0 x.2) ||
                match wrapTy L.τ T', x.2 with | some c, .ADTType s [] => wrapOk (Inox.Bridge.dataOf r) c s | _, _ => false) ||
              smTyOk (Inox.Bridge.dataOf r) L.τ L.τs (L.elemData R) L.μ T' x.2 ||
              tupTyOk (Inox.Bridge.dataOf r) L.μ T' x.2 || convEq (Inox.Bridge.dataOf r) L.μ T' x.2
            | none => false) &&
          match L.ctx R x0 with | some (e, _) => ctxVar e == some x.1 | _ => false
        | none =>
          match List.lookup x.1 (L.wkeys R) with
          | some T' => witTyEq T' x.2 || fieldTyOk L.μ T' x.2 && adtWitOk R L x.1 ||
              witTupOk (Inox.Bridge.dataOf r) T' x.2 || witFnTyOk (L.wg R) T' x.2
          | none =>
            if (List.lookup x.1 L.lm).isSome = true then L.lamVar R r x.1 x.2
            else match List.lookup x.1
                (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query) with
              | some .IntegerType => match x.2 with | .IntegerType => true | _ => false
              | some (.SetType .IntegerType) => L.sd.any (·.2.2 == x.1) &&
                  match x.2 with | .SetType .IntegerType => true | _ => false
              | _ => match x.2 with | .BooleanType => true | _ => false) = true
  ρ : ∀ p ∈ L.ρ, match L.ctx R p.1 with
      | some (e, _) => match ctxVar e with
        | some y => L.pre y == some p.1 &&
            (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query).any (·.1 == y)
        | none => true
      | _ => true
  ctors : ∀ c c', (c, c') ∈ L.κ → ∀ c0, (L.sig R).ctors c = some c0 →
      ctorCheck (L.sig R) R.ctors R.sorts
        (List.flatMap (Inox.Bridge.ctorsOfDataR (L.refinements R)) (Inox.Bridge.dataOf r))
        (List.map (fun d => Inox.Semantics.ADTSort.Sort d.name [] none none) (Inox.Bridge.dataOf r)) c c0 = true
  ctorInj : ∀ c c0 d d0, (c, c0) ∈ L.κ → (d, d0) ∈ L.κ →
      (L.sig R).ctors c = (L.sig R).ctors d → c = d
  fieldInj : ∀ f f0 g g0, (f, f0) ∈ L.σ → (g, g0) ∈ L.σ →
      (L.sig R).fields f = (L.sig R).fields g → f = g
  fieldKinds : ∀ c c0 id s fs, (c, c0) ∈ L.κ →
      Inox.Semantics.lookup_ctor R.ctors c = .Ok (.Constructor id s fs) →
      (L.instFields R s fs).all (fieldKindOk (L.sig R).fieldKinds (L.fieldKind R) s) = true
  dataMap : dataMapOk R.ctors R.sorts (L.sig R).ctors (Inox.Bridge.dataOf r) L.μ = true
  ψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true
  ψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true
  unints : unintsCheck R r L = true
  wNodup : (List.map Prod.fst (L.wkeys R)).Nodup
  wMem : ∀ y T, (y, T) ∈ L.wkeys R →
      L.pre y = none ∧ (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query).any (·.1 == y) = true
  wrap : wrapLinkCheck L (linkProgram R r L) = true
  rfuns : ∀ f g, (f, g) ∈ L.φ → ∀ g' ks k, (L.sig R).rfuns f = some (g', ks, k) →
      funCheck (L.sig R).base R.funs (List.map Inox.Bridge.funOf r.equations ++
        Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L)) f g' ks k = true
  mg : ∀ m ∈ L.mg, mergeCheck R r L m = true
  cs : ∀ p ∈ L.cs, constCheck R r L p = true
  fps : ∀ p ∈ L.fps, fpCheck R r L p = true
  invs : invsBool R.funs R.sorts = true
  lm : ∀ p ∈ L.lm, lamFree R r L p.1 = true
  gt : ∀ p ∈ L.gt, gtCheck R r L p = true
  wa : ∀ p ∈ L.wa, waCheck R r L p = true
  held : heldOk R.funs R.sorts = true
  typFns : typFnsCheck R r L = true
  wgNodup : (List.map Prod.fst (L.wkeys R ++ L.gkeys R)).Nodup
  gkeys : ∀ p ∈ L.gkeys R, p.2 = .IntegerType ∧
      !(Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query).any (·.1 == p.1) = true

theorem linkChecks_of {qOk : Inox.Semantics.Expr → Bool} {R : InputRead}
    {r : Inox.TermSteps} {L : Link} (h : linkCheckWith qOk R r L = true) :
    LinkChecks qOk R r L := by
  unfold linkCheckWith at h
  dsimp only at h
  iterate 25 rw [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩
  rw [Bool.and_eq_true] at h1 h20 h25 h26
  refine ⟨h1.1, h1.2, h2, ?_, ?_, h5, ?_, ?_, ?_, ?_, ?_, h11, ?_, ?_, h14, ?_, ?_, h17, ?_, ?_,
    ?_, ?_, h21, ?_, ?_, ?_, h25.1, h25.2, ?_, ?_⟩
  · exact List.all_eq_true.mp h3
  · intro f g hmem g' ks k hfn
    have hm := List.all_eq_true.mp h4 (f, g) hmem
    simpa [hfn] using hm
  · intro p hp
    have hm := List.all_eq_true.mp h6 p hp
    cases hcx : L.ctx R p.1 with
    | none => simp
    | some q =>
      rcases q with ⟨e, lk⟩
      cases hcv : ctxVar e with
      | none => simp [hcv]
      | some y => simpa [hcx, hcv] using hm
  · intro c c' hc c0 hc0
    have hm := List.all_eq_true.mp h7 (c, c') hc
    simpa [hc0] using hm
  · intro c c0 d d0 hc hd heq
    have hm := List.all_eq_true.mp (List.all_eq_true.mp h8 (c, c0) hc) (d, d0) hd
    simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hm
    exact hm
  · intro f f0 g g0 hf hg heq
    have hm := List.all_eq_true.mp (List.all_eq_true.mp h9 (f, f0) hf) (g, g0) hg
    simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hm
    exact hm
  · intro c c0 id s fs hc hlk
    have hm := List.all_eq_true.mp h10 (c, c0) hc
    simpa [hlk] using hm
  · exact List.all_eq_true.mp h12
  · exact List.all_eq_true.mp h13
  · exact of_decide_eq_true h15
  · intro y T hy
    have hm := List.all_eq_true.mp h16 (y, T) hy
    simpa [Bool.and_eq_true, beq_iff_eq] using hm
  · intro f g hmem g' ks k hfn
    have hm := List.all_eq_true.mp h18 (f, g) hmem
    simpa [hfn] using hm
  · exact List.all_eq_true.mp h19
  · exact List.all_eq_true.mp h20.1
  · exact List.all_eq_true.mp h20.2
  · exact List.all_eq_true.mp h22
  · exact List.all_eq_true.mp h23
  · exact List.all_eq_true.mp h24
  · exact of_decide_eq_true h26.1
  · intro p hp
    have hm := List.all_eq_true.mp h26.2 p hp
    rw [Bool.and_eq_true] at hm
    refine ⟨?_, hm.2⟩
    cases hT : p.2 with
    | IntegerType => rfl
    | _ => simp [hT] at hm

theorem gt_nil_of_fnT_empty {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hfnT : L.fnT.isEmpty = true) :
    L.gt = [] := by
  have hempty : L.fnT = [] := List.isEmpty_iff.mp hfnT
  cases hg : L.gt with
  | nil => rfl
  | cons p ps =>
    have hspec := gtCheck_spec (hgt p (by simp [hg]))
    rcases hspec with ⟨_, _, _, _, _, _, hfn, _⟩
    simp [hempty] at hfn

theorem appTy_none_of_mem_φ {qOk : Inox.Semantics.Expr → Bool} {R : InputRead}
    {r : Inox.TermSteps} {L : Link} (hL : linkCheckWith qOk R r L = true)
    (hfnT : L.fnT.isEmpty = true) {f g : Inox.Semantics.Id} (hfg : (f, g) ∈ L.φ) :
    L.appTy R g = none := by
  have hc := linkChecks_of hL
  have hgtNil := gt_nil_of_fnT_empty hc.gt hfnT
  unfold Link.appTy
  cases hψ : List.find? (·.2 == g) L.ψ with
  | some p =>
    have hp := List.mem_of_find?_eq_some hψ
    have heq : p.2 = g := find?_snd_eq hψ
    have hsp := appCheckL_spec (hc.ψ p hp)
    rcases hsp with ⟨_, _, _, _, _, _, _, hφ, _⟩
    exact False.elim (hφ (f, g) hfg heq.symm)
  | none =>
    cases hψr : List.find? (·.2 == g) L.ψr with
    | some p =>
      have hp := List.mem_of_find?_eq_some hψr
      have heq : p.2 = g := find?_snd_eq hψr
      have hsp := rappCheck_spec (hc.ψr p hp)
      rcases hsp with ⟨_, _, _, _, _, _, _, _, _, _, hφ, _⟩
      exact False.elim (hφ (f, g) hfg heq.symm)
    | none =>
      simp only [hgtNil, List.lookup_nil]
      cases hwa : List.lookup g L.wa with
      | none => rfl
      | some T =>
        have hmem := mem_of_lookup_eq_some hwa
        have hsp := waCheck_spec (hc.wa (g, T) hmem)
        rcases hsp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hφ, _⟩
        exact False.elim (hφ (f, g) hfg rfl)

theorem appTy_none_of_eq {qOk : Inox.Semantics.Expr → Bool} {R : InputRead}
    {r : Inox.TermSteps} {L : Link} (hL : linkCheckWith qOk R r L = true)
    (hfnT : L.fnT.isEmpty = true) {e : Inox.Equation} (he : e ∈ r.equations) :
    L.appTy R (Inox.Bridge.sigOf e).name = none := by
  have hc := linkChecks_of hL
  have hgtNil := gt_nil_of_fnT_empty hc.gt hfnT
  unfold Link.appTy
  cases hψ : List.find? (·.2 == (Inox.Bridge.sigOf e).name) L.ψ with
  | some p =>
    have hp := List.mem_of_find?_eq_some hψ
    have heq : p.2 = (Inox.Bridge.sigOf e).name := find?_snd_eq hψ
    have hsp := appCheckL_spec (hc.ψ p hp)
    rcases hsp with ⟨_, _, _, _, _, _, heqs, _⟩
    exact False.elim (heqs e he heq.symm)
  | none =>
    cases hψr : List.find? (·.2 == (Inox.Bridge.sigOf e).name) L.ψr with
    | some p =>
      have hp := List.mem_of_find?_eq_some hψr
      have heq : p.2 = (Inox.Bridge.sigOf e).name := find?_snd_eq hψr
      have hsp := rappCheck_spec (hc.ψr p hp)
      rcases hsp with ⟨_, _, _, _, _, _, _, _, _, heqs, _⟩
      exact False.elim (heqs e he heq.symm)
    | none =>
      simp only [hgtNil, List.lookup_nil]
      cases hwa : List.lookup (Inox.Bridge.sigOf e).name L.wa with
      | none => rfl
      | some T =>
        have hmem := mem_of_lookup_eq_some hwa
        have hsp := waCheck_spec (hc.wa ((Inox.Bridge.sigOf e).name, T) hmem)
        rcases hsp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heqs, _⟩
        exact False.elim (heqs e he rfl)

theorem appTy_none_of_mem_υ {qOk : Inox.Semantics.Expr → Bool} {R : InputRead}
    {r : Inox.TermSteps} {L : Link} (hL : linkCheckWith qOk R r L = true)
    (hfnT : L.fnT.isEmpty = true) {f c : Inox.Semantics.Id} (hfc : (f, c) ∈ L.υ) :
    L.appTy R c = none := by
  have hc := linkChecks_of hL
  have hgtNil := gt_nil_of_fnT_empty hc.gt hfnT
  have ⟨_, hu⟩ := unintsCheck_spec hc.unints
  have hsp := hu f c hfc
  rcases hsp with ⟨_, _, _, _, _, hψ, ⟨hψr, _⟩, _⟩
  unfold Link.appTy
  cases hp1 : List.find? (·.2 == c) L.ψ with
  | some p =>
    exact False.elim (hψ p (List.mem_of_find?_eq_some hp1) (find?_snd_eq hp1))
  | none =>
    cases hp2 : List.find? (·.2 == c) L.ψr with
    | some p =>
      exact False.elim (hψr p (List.mem_of_find?_eq_some hp2) (find?_snd_eq hp2))
    | none =>
      simp only [hgtNil, List.lookup_nil]
      cases hwa : List.lookup c L.wa with
      | none => rfl
      | some T =>
        have hw := wa_not_unint hc.wa hfc (c, T) (mem_of_lookup_eq_some hwa)
        exact False.elim (hw rfl)

theorem intendedBaseG_none_of_mem_φ {qOk : Inox.Semantics.Expr → Bool} {R : InputRead}
    {r : Inox.TermSteps} {L : Link} (hL : linkCheckWith qOk R r L = true)
    {f g : Inox.Semantics.Id} (hfg : (f, g) ∈ L.φ) :
    intendedBaseG R L g = none := by
  have hc := linkChecks_of hL
  have ⟨_, hu⟩ := unintsCheck_spec hc.unints
  unfold intendedBaseG
  cases h1 : List.find? (·.2 == g) L.υ with
  | some p =>
    rcases hu p.1 p.2 (List.mem_of_find?_eq_some h1) with ⟨_, _, _, _, hφ, _⟩
    exact False.elim (hφ (f, g) hfg (find?_snd_eq h1).symm)
  | none =>
    cases h2 : List.find? (·.h == g) L.mg with
    | some m =>
      have hm := mergeCheck_spec (hc.mg m (List.mem_of_find?_eq_some h2))
      rcases hm with ⟨_, _, _, _, _, _, _, _, hφ, _⟩
      have hb := find?_some_prop h2
      exact False.elim (hφ (f, g) hfg |>.1 (beq_iff_eq.mp hb).symm)
    | none =>
      cases h3 : List.find? (·.c == g) L.mg with
      | some m =>
        have hm := mergeCheck_spec (hc.mg m (List.mem_of_find?_eq_some h3))
        rcases hm with ⟨_, _, _, _, _, _, _, _, hφ, _⟩
        have hb := find?_some_prop h3
        exact False.elim (hφ (f, g) hfg |>.2 (beq_iff_eq.mp hb).symm)
      | none =>
        cases h4 : List.find? (·.1 == g) L.cs with
        | some p =>
          have hp := constCheck_spec (hc.cs p (List.mem_of_find?_eq_some h4))
          rcases hp with ⟨_, _, _, _, _, hφ, _⟩
          exact False.elim (hφ (f, g) hfg (find?_fst_eq h4).symm)
        | none =>
          cases h5 : List.find? (·.1 == g) L.fps with
          | some p =>
            have hp := fpCheck_spec (hc.fps p (List.mem_of_find?_eq_some h5))
            rcases hp with ⟨_, _, _, _, _, _, hφ, _⟩
            exact False.elim (hφ (f, g) hfg (find?_fst_eq h5).symm)
          | none =>
            cases h6 : List.find? (·.1 == g) L.lm with
            | some p =>
              have hp := lamFree_spec (hc.lm p (List.mem_of_find?_eq_some h6))
              rcases hp with ⟨_, _, _, _, _, _, _, hφ, _⟩
              exact False.elim (hφ (f, g) hfg (find?_fst_eq h6).symm)
            | none => rfl

theorem intendedBaseG_none_of_eq {qOk : Inox.Semantics.Expr → Bool} {R : InputRead}
    {r : Inox.TermSteps} {L : Link} (hL : linkCheckWith qOk R r L = true)
    {e : Inox.Equation} (he : e ∈ r.equations) :
    intendedBaseG R L (Inox.Bridge.sigOf e).name = none := by
  have hc := linkChecks_of hL
  have ⟨_, hu⟩ := unintsCheck_spec hc.unints
  unfold intendedBaseG
  cases h1 : List.find? (·.2 == (Inox.Bridge.sigOf e).name) L.υ with
  | some p =>
    rcases hu p.1 p.2 (List.mem_of_find?_eq_some h1) with ⟨_, _, _, heq, _⟩
    exact False.elim (heq e he (find?_snd_eq h1).symm)
  | none =>
    cases h2 : List.find? (·.h == (Inox.Bridge.sigOf e).name) L.mg with
    | some m =>
      have hm := mergeCheck_spec (hc.mg m (List.mem_of_find?_eq_some h2))
      rcases hm with ⟨_, _, _, _, _, _, _, _, _, heq⟩
      have hb := find?_some_prop h2
      exact False.elim (heq e he |>.1 (beq_iff_eq.mp hb).symm)
    | none =>
      cases h3 : List.find? (·.c == (Inox.Bridge.sigOf e).name) L.mg with
      | some m =>
        have hm := mergeCheck_spec (hc.mg m (List.mem_of_find?_eq_some h3))
        rcases hm with ⟨_, _, _, _, _, _, _, _, _, heq⟩
        have hb := find?_some_prop h3
        exact False.elim (heq e he |>.2 (beq_iff_eq.mp hb).symm)
      | none =>
        cases h4 : List.find? (·.1 == (Inox.Bridge.sigOf e).name) L.cs with
        | some p =>
          have hp := constCheck_spec (hc.cs p (List.mem_of_find?_eq_some h4))
          rcases hp with ⟨_, _, _, _, _, _, heq⟩
          exact False.elim (heq e he (find?_fst_eq h4).symm)
        | none =>
          cases h5 : List.find? (·.1 == (Inox.Bridge.sigOf e).name) L.fps with
          | some p =>
            have hp := fpCheck_spec (hc.fps p (List.mem_of_find?_eq_some h5))
            rcases hp with ⟨_, _, _, _, _, _, _, heq⟩
            exact False.elim (heq e he (find?_fst_eq h5).symm)
          | none =>
            cases h6 : List.find? (·.1 == (Inox.Bridge.sigOf e).name) L.lm with
            | some p =>
              have hp := lamFree_spec (hc.lm p (List.mem_of_find?_eq_some h6))
              rcases hp with ⟨_, _, _, _, _, _, _, _, heq, _⟩
              exact False.elim (heq e he (find?_fst_eq h6).symm)
            | none => rfl

theorem lamsC_none_of_mem_φ {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hlc : ∀ p ∈ L.lc, lcCheck R r L p = true) {f g : Inox.Semantics.Id} (hfg : (f, g) ∈ L.φ) :
    (L.sig R).lamsC g = none := by
  cases h : List.lookup g L.lc with
  | none => simp [Link.sig, h]
  | some v =>
    have hm := mem_of_lookup_eq_some h
    have hsp := lcCheck_spec (hlc (g, v) hm)
    rcases hsp with ⟨_, _, _, _, _, _, _, hφ, _⟩
    exact False.elim (hφ (f, g) hfg rfl)

theorem lamsC_none_of_eq {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hlc : ∀ p ∈ L.lc, lcCheck R r L p = true) {e : Inox.Equation} (he : e ∈ r.equations) :
    (L.sig R).lamsC (Inox.Bridge.sigOf e).name = none := by
  cases h : List.lookup (Inox.Bridge.sigOf e).name L.lc with
  | none => simp [Link.sig, h]
  | some v =>
    have hm := mem_of_lookup_eq_some h
    have hsp := lcCheck_spec (hlc ((Inox.Bridge.sigOf e).name, v) hm)
    rcases hsp with ⟨_, _, _, _, _, _, _, _, heq, _⟩
    exact False.elim (heq e he rfl)

theorem lamsC_none_of_freeSig {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hlc : ∀ p ∈ L.lc, lcCheck R r L p = true) {s : Inox.Bridge.Sig} (hs : s ∈ Inox.Bridge.freeSigs r) :
    (L.sig R).lamsC s.name = none := by
  cases h : List.lookup s.name L.lc with
  | none => simp [Link.sig, h]
  | some v =>
    have hm := mem_of_lookup_eq_some h
    have hsp := lcCheck_spec (hlc (s.name, v) hm)
    rcases hsp with ⟨_, _, _, _, _, _, _, _, _, hfs, _⟩
    exact False.elim (hfs s hs rfl)

theorem linkIntendedGraph_eq_none (O : Inox.Semantics.Oracle) {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hL : linkCheckWith qOk R r L = true) (hfnT : L.fnT.isEmpty = true)
    (hlc : ∀ p ∈ L.lc, lcCheck R r L p = true)
    {e : Inox.Equation} (he : e ∈ r.equations) :
    linkIntendedGraph O R L (Inox.Bridge.sigOf e).name = none := by
  apply Inox.Lowered.intendedGraph_eq_none
  · simp [Link.sig, appTy_none_of_eq hL hfnT he]
  · exact lamsC_none_of_eq hlc he
  · exact intendedBaseG_none_of_eq hL he

theorem linkIntendedGraph_fun_none {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hL : linkCheckWith qOk R r L = true) (hfnT : L.fnT.isEmpty = true)
    (hlc : ∀ p ∈ L.lc, lcCheck R r L p = true) :
    ∀ f g ks k, (L.sig R).funs f = some (g, ks, k) →
      (L.sig R).apps g = none ∧ (L.sig R).lamsC g = none ∧ intendedBaseG R L g = none := by
  intro f g ks k hfn
  simp only [Link.sig] at hfn
  cases h1 : List.lookup f L.φ with
  | none => simp [h1] at hfn
  | some g0 =>
    cases h2 : List.lookup f R.sigs with
    | none => simp [h1, h2] at hfn
    | some p =>
      simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hfn
      rcases hfn with ⟨rfl, _⟩
      have hmem := mem_of_lookup_eq_some h1
      exact ⟨by simp [Link.sig, appTy_none_of_mem_φ hL hfnT hmem],
        lamsC_none_of_mem_φ hlc hmem, intendedBaseG_none_of_mem_φ hL hmem⟩

theorem linkIntendedGraph_rfun_none (O : Inox.Semantics.Oracle) {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hL : linkCheckWith qOk R r L = true) (hfnT : L.fnT.isEmpty = true)
    (hlc : ∀ p ∈ L.lc, lcCheck R r L p = true) :
    ∀ f g ks k, (L.sig R).rfuns f = some (g, ks, k) → linkIntendedGraph O R L g = none := by
  intro f g ks k hrf
  have ⟨hf, _⟩ := rfuns_funs hrf
  have hnone := linkIntendedGraph_fun_none hL hfnT hlc f g ks k hf
  exact Inox.Lowered.intendedGraph_eq_none hnone.1 hnone.2.1 hnone.2.2

theorem linkIntendedGraph_typFn_none (O : Inox.Semantics.Oracle) {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hL : linkCheckWith qOk R r L = true) (hfnT : L.fnT.isEmpty = true)
    (hlc : ∀ p ∈ L.lc, lcCheck R r L p = true) :
    ∀ T g s', (T, g, s') ∈ L.typFns → linkIntendedGraph O R L g = none := by
  intro T g s' hmem
  have hc := linkChecks_of hL
  have htf := hc.typFns
  unfold typFnsCheck at htf
  rw [Bool.and_eq_true, Bool.and_eq_true] at htf
  have hall := List.all_eq_true.mp htf.2.1 (T, g, s') hmem
  simp only [List.any_eq_true, beq_iff_eq] at hall
  rcases hall with ⟨e, he, hname⟩
  rw [← hname]
  exact linkIntendedGraph_eq_none O hL hfnT hlc he

theorem linkIntendedGraph_unint (O : Inox.Semantics.Oracle) {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hL : linkCheckWith qOk R r L = true) (hfnT : L.fnT.isEmpty = true)
    (hlc : ∀ p ∈ L.lc, lcCheck R r L p = true)
    {f c : Inox.Semantics.Id} (hfc : (f, c) ∈ L.υ) :
    linkIntendedGraph O R L c =
      some (fun _ => .Ok (.IntV (Inox.Classes.classCode (interpAt R f ((List.lookup f L.θs).getD []))))) := by
  have hc := linkChecks_of hL
  have ⟨hnodup, hu⟩ := unintsCheck_spec hc.unints
  have ⟨_, _, _, _, _, _, _, hs⟩ := hu f c hfc
  rcases hs with ⟨s, hs, hname, _⟩
  have happs : (L.sig R).apps c = none := by simp [Link.sig, appTy_none_of_mem_υ hL hfnT hfc]
  have hlamsC : (L.sig R).lamsC c = none := by rw [← hname]; exact lamsC_none_of_freeSig hlc hs
  rw [linkIntendedGraph, Inox.Lowered.intendedGraph_other happs hlamsC]
  unfold intendedBaseG
  cases hf : List.find? (·.2 == c) L.υ with
  | none =>
    exact False.elim ((List.find?_eq_none.mp hf (f, c) hfc) (beq_self_eq_true c))
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have hpeq : p.2 = c := find?_snd_eq hf
    have hfp : p.1 = f := by
      rcases p with ⟨a, b⟩
      dsimp only at hpeq
      subst hpeq
      exact eq_fst_of_nodup_snd hnodup hp hfc
    simp only [hfp]

theorem linkIntendedGraph_mergeH (O : Inox.Semantics.Oracle) {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hL : linkCheckWith qOk R r L = true) (hlc : ∀ p ∈ L.lc, lcCheck R r L p = true)
    {m : MergeEntry} (hm : m ∈ L.mg) :
    linkIntendedGraph O R L m.h = some intendedMergeG := by
  have hc := linkChecks_of hL
  obtain ⟨_, hmerge, _, _, happh, _, hυ, _⟩ := mergeCheck_spec (hc.mg m hm)
  rcases hmerge with ⟨p1, p2, p3, x, _, _, _, _, _, _, _, _, _, sh, hsmem, hsh, _⟩
  have happs : (L.sig R).apps m.h = none := by simp [Link.sig, happh]
  have hlamsC : (L.sig R).lamsC m.h = none := by rw [← hsh]; exact lamsC_none_of_freeSig hlc hsmem
  rw [linkIntendedGraph, Inox.Lowered.intendedGraph_other happs hlamsC]
  unfold intendedBaseG
  have hυ' : List.find? (·.2 == m.h) L.υ = none :=
    List.find?_eq_none.mpr fun p hp hb => (hυ p hp).1 (beq_iff_eq.mp hb)
  cases hmg : List.find? (·.h == m.h) L.mg with
  | some _ => simp [hυ']
  | none =>
    exact False.elim ((List.find?_eq_none.mp hmg m hm) (beq_self_eq_true m.h))

theorem linkIntendedGraph_mergeC (O : Inox.Semantics.Oracle) {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hL : linkCheckWith qOk R r L = true) (hlc : ∀ p ∈ L.lc, lcCheck R r L p = true)
    {m : MergeEntry} (hm : m ∈ L.mg) :
    linkIntendedGraph O R L m.c = some (fun _ => .Ok (.IntV 0)) := by
  have hc := linkChecks_of hL
  obtain ⟨_, _, ⟨sc, hsc, hsc_name, _⟩, _, _, happc, hυ, hmc, _⟩ := mergeCheck_spec (hc.mg m hm)
  have happs : (L.sig R).apps m.c = none := by simp [Link.sig, happc]
  have hlamsC : (L.sig R).lamsC m.c = none := by rw [← hsc_name]; exact lamsC_none_of_freeSig hlc hsc
  rw [linkIntendedGraph, Inox.Lowered.intendedGraph_other happs hlamsC]
  unfold intendedBaseG
  have hυ' : List.find? (·.2 == m.c) L.υ = none :=
    List.find?_eq_none.mpr fun p hp hb => (hυ p hp).2 (beq_iff_eq.mp hb)
  have hmh : List.find? (·.h == m.c) L.mg = none :=
    List.find?_eq_none.mpr fun m' hm' hb => hmc m' hm' (beq_iff_eq.mp hb)
  cases hmc' : List.find? (·.c == m.c) L.mg with
  | some _ => simp [hυ', hmh]
  | none =>
    exact False.elim ((List.find?_eq_none.mp hmc' m hm) (beq_self_eq_true m.c))

theorem linkIntendedGraph_const (O : Inox.Semantics.Oracle) {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hL : linkCheckWith qOk R r L = true) (hlc : ∀ p ∈ L.lc, lcCheck R r L p = true)
    {g : Inox.Semantics.Id} {K V : Inox.Semantics.Ty} (hcs : (g, K, V) ∈ L.cs) :
    ∃ K' V', linkIntendedGraph O R L g = some (Inox.Lowered.constG K' V') := by
  have hc := linkChecks_of hL
  have hsp := constCheck_spec (hc.cs (g, K, V) hcs)
  rcases hsp with ⟨⟨s, hs, hsn, _⟩, _, happ, hυ, hmg, _⟩
  have happs : (L.sig R).apps g = none := by simp [Link.sig, happ]
  have hlamsC : (L.sig R).lamsC g = none := by rw [← hsn]; exact lamsC_none_of_freeSig hlc hs
  rw [linkIntendedGraph, Inox.Lowered.intendedGraph_other happs hlamsC]
  unfold intendedBaseG
  have h1 : List.find? (·.2 == g) L.υ = none :=
    List.find?_eq_none.mpr fun p hp hb => hυ p hp (beq_iff_eq.mp hb)
  have h2 : List.find? (·.h == g) L.mg = none :=
    List.find?_eq_none.mpr fun m hm hb => (hmg m hm).1 (beq_iff_eq.mp hb)
  have h3 : List.find? (·.c == g) L.mg = none :=
    List.find?_eq_none.mpr fun m hm hb => (hmg m hm).2 (beq_iff_eq.mp hb)
  cases h4 : List.find? (·.1 == g) L.cs with
  | some p => exact ⟨p.2.1, p.2.2, by simp [h1, h2, h3]⟩
  | none =>
    exact False.elim ((List.find?_eq_none.mp h4 (g, K, V) hcs) (beq_self_eq_true g))

theorem linkIntendedGraph_fp (O : Inox.Semantics.Oracle) {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hL : linkCheckWith qOk R r L = true) (hlc : ∀ p ∈ L.lc, lcCheck R r L p = true)
    {g : Inox.Semantics.Id} {o : Inox.Lowered.FpFn} (hfp : (L.sig R).fps g = some o) :
    linkIntendedGraph O R L g = some o.graph := by
  have hc := linkChecks_of hL
  simp only [Link.sig] at hfp
  cases hf : List.find? (·.1 == g) L.fps with
  | none => simp [hf] at hfp
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at hfp
    subst hfp
    have hsp := fpCheck_spec (hc.fps p (List.mem_of_find?_eq_some hf))
    rcases hsp with ⟨⟨s, hs, hsn, _⟩, happ, hυ, hmg, hcs, hlm, _⟩
    have hpeq : p.1 = g := find?_fst_eq hf
    have happs : (L.sig R).apps g = none := by simp [Link.sig, hpeq ▸ happ]
    have hlamsC : (L.sig R).lamsC g = none := by rw [← hpeq, ← hsn]; exact lamsC_none_of_freeSig hlc hs
    rw [linkIntendedGraph, Inox.Lowered.intendedGraph_other happs hlamsC]
    unfold intendedBaseG
    have h1 : List.find? (·.2 == g) L.υ = none :=
      List.find?_eq_none.mpr fun q hq hb => hυ q hq (hpeq ▸ beq_iff_eq.mp hb)
    have h2 : List.find? (·.h == g) L.mg = none :=
      List.find?_eq_none.mpr fun m hm hb => (hmg m hm).1 (hpeq ▸ beq_iff_eq.mp hb)
    have h3 : List.find? (·.c == g) L.mg = none :=
      List.find?_eq_none.mpr fun m hm hb => (hmg m hm).2 (hpeq ▸ beq_iff_eq.mp hb)
    have h4 : List.find? (·.1 == g) L.cs = none :=
      List.find?_eq_none.mpr fun q hq hb => hcs q hq (hpeq ▸ beq_iff_eq.mp hb)
    simp [h1, h2, h3, h4, hf]

theorem funs_intended {qOk : Inox.Semantics.Expr → Bool} {R : InputRead}
    {r : Inox.TermSteps} {L : Link} (hL : linkCheckWith qOk R r L = true) :
    Inox.Lowered.Funs R.program (linkProgram R r L) (L.sig R) := by
  have hc := linkChecks_of hL
  intro f g ks k hfn
  have hfn' := hfn
  simp only [Link.sig] at hfn'
  cases h1 : List.lookup f L.φ with
  | none => simp [h1] at hfn'
  | some g0 =>
    have hfc := hc.funs f g0 (mem_of_lookup_eq_some h1) g ks k hfn
    unfold funCheck at hfc
    cases hf1 : Inox.Semantics.lookup_fun R.funs f with
    | Stuck => simp [hf1] at hfc
    | OutOfFuel => simp [hf1] at hfc
    | Ok fd =>
      cases hf2 : Inox.Semantics.lookup_fun (List.map Inox.Bridge.funOf r.equations ++
          Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L)) g with
      | Stuck => simp [hf1, hf2] at hfc
      | OutOfFuel => simp [hf1, hf2] at hfc
      | Ok gd =>
        cases fd with
        | FunDef f0 tp ps _ _ b =>
          cases gd with
          | FunDef g0 tp' ps' _ _ b' =>
            simp only [hf1, hf2, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hfc
            rcases hfc with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hlen1⟩, hlen2⟩, hbody⟩
            refine ⟨tp, ps, ps', b, b', ?_, ?_, hnd, hlen1, hlen2, funBodyCheck_sound hbody⟩
            · exact ⟨_, _, hf1⟩
            · exact ⟨_, _, hf2⟩

theorem rfuns_intended {qOk : Inox.Semantics.Expr → Bool} {R : InputRead}
    {r : Inox.TermSteps} {L : Link} (hL : linkCheckWith qOk R r L = true) :
    Inox.Lowered.Funs R.program (linkProgram R r L) (L.sig R).base := by
  have hc := linkChecks_of hL
  intro f g ks k hfn
  have ⟨hf, g0, hmem⟩ := rfuns_funs hfn
  have hfc := hc.rfuns f g0 hmem g ks k hfn
  unfold funCheck at hfc
  cases hf1 : Inox.Semantics.lookup_fun R.funs f with
  | Stuck => simp [hf1] at hfc
  | OutOfFuel => simp [hf1] at hfc
  | Ok fd =>
    cases hf2 : Inox.Semantics.lookup_fun (List.map Inox.Bridge.funOf r.equations ++
        Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L)) g with
    | Stuck => simp [hf1, hf2] at hfc
    | OutOfFuel => simp [hf1, hf2] at hfc
    | Ok gd =>
      cases fd with
      | FunDef f0 tp ps _ _ b =>
        cases gd with
        | FunDef g0 tp' ps' _ _ b' =>
          simp only [hf1, hf2, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hfc
          rcases hfc with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hlen1⟩, hlen2⟩, hbody⟩
          refine ⟨tp, ps, ps', b, b', ?_, ?_, hnd, hlen1, hlen2, funBodyCheck_sound hbody⟩
          · exact ⟨_, _, hf1⟩
          · exact ⟨_, _, hf2⟩

theorem ctors_intended {qOk : Inox.Semantics.Expr → Bool} {R : InputRead}
    {r : Inox.TermSteps} {L : Link} (hL : linkCheckWith qOk R r L = true) :
    Inox.Lowered.Ctors R.program (linkProgram R r L) (L.sig R) := by
  have hc := linkChecks_of hL
  refine Inox.Lowered.Ctors.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c c' hct
    have hmem := mem_of_lookup_eq_some hct
    have hchk := hc.ctors c c' hmem c' hct
    unfold ctorCheck at hchk
    cases h1 : Inox.Semantics.lookup_ctor R.ctors c with
    | Stuck => simp [h1] at hchk
    | OutOfFuel => simp [h1] at hchk
    | Ok ct =>
      cases h2 : Inox.Semantics.lookup_ctor (List.flatMap (Inox.Bridge.ctorsOfDataR (L.refinements R))
          (Inox.Bridge.dataOf r)) c' with
      | Stuck => simp [h1, h2] at hchk
      | OutOfFuel => simp [h1, h2] at hchk
      | Ok ct' =>
        cases ct with
        | Constructor c0 s fs =>
          cases ct' with
          | Constructor c1 s' fs' =>
            simp only [h1, h2, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨⟨rfl, rfl⟩, hnoInv⟩, hfok⟩
            refine ⟨fs, fs', ?_, ?_, fieldsOk_of hfok⟩
            · exact ⟨s, h1⟩
            · exact ctorOf_of h2 hnoInv
  · intro c d c' h1 h2
    have hm1 := mem_of_lookup_eq_some h1
    have hm2 := mem_of_lookup_eq_some h2
    exact hc.ctorInj c c' d c' hm1 hm2 (h1.trans h2.symm)
  · intro f g f' h1 h2
    have hm1 := mem_of_lookup_eq_some h1
    have hm2 := mem_of_lookup_eq_some h2
    exact hc.fieldInj f f' g f' hm1 hm2 (h1.trans h2.symm)
  · intro c s tps ks hk
    simp only [Link.sig] at hk
    cases h1 : List.lookup c L.κ with
    | none => simp [h1] at hk
    | some c0 =>
      cases h2 : Inox.Semantics.lookup_ctor R.ctors c with
      | Stuck => simp [h1, h2] at hk
      | OutOfFuel => simp [h1, h2] at hk
      | Ok ct =>
        cases ct with
        | Constructor id s0 fs =>
          simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hk
          rcases hk with ⟨rfl, rfl, rfl⟩
          have hchk := hc.ctors c c0 (mem_of_lookup_eq_some h1) c0 (by simp [Link.sig, h1])
          unfold ctorCheck at hchk
          simp only [h2] at hchk
          have hid : id = c := by
            cases hct' : Inox.Semantics.lookup_ctor (List.flatMap (Inox.Bridge.ctorsOfDataR (L.refinements R))
                (Inox.Bridge.dataOf r)) c0 with
            | Stuck => simp [hct'] at hchk
            | OutOfFuel => simp [hct'] at hchk
            | Ok ct' =>
              cases ct' with
              | Constructor c1 s1 fs1 =>
                simp only [hct', Bool.and_eq_true, beq_iff_eq] at hchk
                exact hchk.1.1.1
          subst id
          refine ⟨fs, ?_, ?_⟩
          · exact ⟨s0, h2⟩
          · exact fieldKinds_instFields (fieldKinds_of (hc.fieldKinds c c0 c s0 fs (mem_of_lookup_eq_some h1) h2))
  · intro c p fs B hinv
    simp only [Link.sig] at hinv
    cases h1 : Inox.Semantics.lookup_ctor R.ctors c with
    | Stuck => simp [h1] at hinv
    | OutOfFuel => simp [h1] at hinv
    | Ok ct =>
      cases ct with
      | Constructor c0 s fs0 =>
        simp only [h1] at hinv
        cases h2 : Inox.Semantics.lookup_sort R.sorts s with
        | Stuck => simp [h2] at hinv
        | OutOfFuel => simp [h2] at hinv
        | Ok st =>
          cases st with
          | «Sort» s0 tps invOpt eq =>
            cases invOpt with
            | none => simp [h2] at hinv
            | some inv =>
              simp only [h2] at hinv
              cases h3 : Inox.Semantics.lookup_fun R.funs inv with
              | Stuck => simp [h3] at hinv
              | OutOfFuel => simp [h3] at hinv
              | Ok fd =>
                cases fd with
                | FunDef g tp ps _ _ b =>
                  cases ps with
                  | nil => simp [h3] at hinv
                  | cons q rest =>
                    cases rest with
                    | cons _ _ => simp [h3] at hinv
                    | nil =>
                      simp only [h3] at hinv
                      by_cases hginv : g = inv
                      · simp only [hginv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hinv
                        rcases hinv with ⟨rfl, rfl, rfl⟩
                        subst g
                        exact ⟨R.funs, R.ctors, R.sorts, R.interps,
                          (if R.extEq = true then Inox.Semantics.FunctionEquality.ExtensionalEquality
                           else Inox.Semantics.FunctionEquality.NoFunctionEquality),
                          (if R.total then Inox.Semantics.FunctionTypes.TotalFunctions
                           else Inox.Semantics.FunctionTypes.PartialFunctions), c0, s, s0, tps, eq, inv, tp, rfl, h1, h2, ⟨_, _, h3⟩⟩
                      · simp [hginv] at hinv
  · intro c; exact sortEq_programWithR _ _ _ _ c
  · intro c s tps ks hk hs
    simp only [Link.sig, Link.eqList] at hk hs ⊢
    cases h1 : List.lookup c L.κ with
    | none => simp [h1] at hk
    | some c0 =>
      cases h2 : Inox.Semantics.lookup_ctor R.ctors c with
      | Stuck => simp [h1, h2] at hk
      | OutOfFuel => simp [h1, h2] at hk
      | Ok ct =>
        cases ct with
        | Constructor id s0 fs =>
          simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hk
          rcases hk with ⟨rfl, _, rfl⟩
          split at hs
          · rename_i hcnd
            simp only [hcnd, ↓reduceIte]
            rw [Bool.and_eq_true] at hcnd
            have hfields := List.all_eq_true.mp hcnd.2 (c, c0) (mem_of_lookup_eq_some h1)
            simp only [h2, hs] at hfields
            simpa [List.all_map] using hfields
          · simp at hs
  · intro s hs c
    simp only [Link.sig, Link.eqList] at hs
    split at hs
    · rename_i hcnd
      rw [Bool.and_eq_true] at hcnd
      exact Inox.Simplified.sort_equality_none hcnd.1 c
    · simp at hs

private theorem all_of_pw_ve {K : Inox.Semantics.Id → Option Inox.Semantics.Id} {C : Inox.Lowered.Codes}
    {ek : Inox.Lowered.EK}
    (h : ∀ K C x x', Inox.Lowered.VE K C ek x x' → isSafeKey x' = true) :
    ∀ {xs xs' : List Inox.Semantics.Value},
      Inox.Lowered.Pw (Inox.Lowered.VE K C ek) xs xs' → xs'.all isSafeKey = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, hpw => by
    rcases hpw with ⟨hxy, hrest⟩
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨h _ _ _ _ hxy, all_of_pw_ve h hrest⟩
  | [], _ :: _, hfalse => by simp [Inox.Lowered.Pw] at hfalse
  | _ :: _, [], hfalse => by simp [Inox.Lowered.Pw] at hfalse

private theorem all_of_pwe_ve {K : Inox.Semantics.Id → Option Inox.Semantics.Id} {C : Inox.Lowered.Codes}
    {kk w : Inox.Lowered.EK}
    (h : ∀ K C x x', Inox.Lowered.VE K C kk x x' → isSafeKey x' = true) :
    ∀ {es es' : List Inox.Semantics.MapEntry},
      Inox.Lowered.PwE (Inox.Lowered.VE K C kk) (Inox.Lowered.VE K C w) es es' →
        es'.all (fun e => isSafeKey (Inox.Bridge.entKey e)) = true
  | [], [], _ => rfl
  | Inox.Semantics.MapEntry.MapEntry _ _ :: _, Inox.Semantics.MapEntry.MapEntry _ _ :: _, hpwe => by
    rcases hpwe with ⟨hkk, _, hrest⟩
    simp only [List.all_cons, Bool.and_eq_true, Inox.Bridge.entKey]
    exact ⟨h _ _ _ _ hkk, all_of_pwe_ve h hrest⟩
  | [], _ :: _, hfalse => by simp [Inox.Lowered.PwE] at hfalse
  | _ :: _, [], hfalse => by simp [Inox.Lowered.PwE] at hfalse

private theorem safeKeys_of_mergeArgs {kk w : Inox.Lowered.EK} {ks m1 m2 : Inox.Semantics.Value}
    (hk : kk.key = true) (_hw : w.key = true)
    (hks : Inox.Lowered.SetLow kk ks) (hm1 : Inox.Lowered.MapLow kk w m1)
    (hm2 : Inox.Lowered.MapLow kk w m2) (i : ℤ) :
    safeKeys [Inox.Semantics.Value.IntV i, ks, m1, m2] = true := by
  cases hkk : kk with
  | prim p =>
    subst hkk
    rcases hks with ⟨K1, C1, A1, xs0, xs, rfl, hves⟩
    rcases hm1 with ⟨K2, C2, A2, B2, e1, ys1, d10, d1, rfl, hve1, _⟩
    rcases hm2 with ⟨K3, C3, A3, B3, e2, ys2, d20, d2, rfl, hve2, _⟩
    have hisSafe : ∀ K C x x', Inox.Lowered.VE K C (.prim p) x x' → isSafeKey x' = true := by
      intro K C x x' hv
      rcases hv with ⟨hp, rfl⟩
      cases p with
      | int => rcases hp with ⟨_, rfl⟩; simp [isSafeKey, Inox.Encoded.IsPrim]
      | bool => rcases hp with ⟨_, rfl⟩; simp [isSafeKey, Inox.Encoded.IsPrim]
      | real => rcases hp with ⟨_, _, rfl⟩; simp [isSafeKey, Inox.Encoded.IsPrim]
      | bv s wd => rcases hp with ⟨_, rfl⟩; simp [isSafeKey, Inox.Encoded.IsPrim]
      | str => rcases hp with ⟨_, rfl⟩; simp [isSafeKey, Inox.Encoded.IsPrim]
    have hs1 : xs.all isSafeKey = true := all_of_pw_ve hisSafe hves
    have hs2 : ys1.all (fun e => isSafeKey (Inox.Bridge.entKey e)) = true := all_of_pwe_ve hisSafe hve1
    have hs3 : ys2.all (fun e => isSafeKey (Inox.Bridge.entKey e)) = true := all_of_pwe_ve hisSafe hve2
    simp [safeKeys, hs1, hs2, hs3]
  | wrap c =>
    subst hkk
    rcases hks with ⟨K1, C1, A1, xs0, xs, rfl, hves⟩
    rcases hm1 with ⟨K2, C2, A2, B2, e1, ys1, d10, d1, rfl, hve1, _⟩
    rcases hm2 with ⟨K3, C3, A3, B3, e2, ys2, d20, d2, rfl, hve2, _⟩
    have hisSafe : ∀ K C x x', Inox.Lowered.VE K C (.wrap c) x x' → isSafeKey x' = true := by
      intro K C x x' hv
      rcases hv with ⟨_, tps, rfl, rfl⟩
      simp [isSafeKey]
    have hs1 : xs.all isSafeKey = true := all_of_pw_ve hisSafe hves
    have hs2 : ys1.all (fun e => isSafeKey (Inox.Bridge.entKey e)) = true := all_of_pwe_ve hisSafe hve1
    have hs3 : ys2.all (fun e => isSafeKey (Inox.Bridge.entKey e)) = true := all_of_pwe_ve hisSafe hve2
    simp [safeKeys, hs1, hs2, hs3]
  | data _ | set _ => simp [Inox.Lowered.EK.key, hkk] at hk

/-- With class codes at every type, `lowerT` is `lowerV`. -/
@[simp] theorem lowerT_classCodeT (cs : List Constructor) (ss : List ADTSort) (K : Id → Option Id)
    (T : Ty) (v : Value) :
    lowerT cs ss Inox.Classes.classCodeT K T v = lowerV Inox.Classes.classCode K v :=
  lowerT_const cs ss _ K T v

/-- Function values mapped by `CodeTy O R L` satisfy `TypedCd` under `R.program` as required by
`intendedGraph`. -/
def IntendedCodeHyps (O : Inox.Semantics.Oracle) (R : InputRead) (L : Link) : Prop :=
  ∀ g w, CodeTy O R L g w →
    Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L) g w

theorem IntendedCodeHyps.empty {O : Inox.Semantics.Oracle} {R : InputRead} {L : Link}
    (hψ : L.ψ = []) (hψr : L.ψr = []) (hgt : L.gt = []) (hwa : L.wa = []) :
    IntendedCodeHyps O R L := by
  intro g w ⟨T, hT, _⟩
  simp [Link.appTy, hψ, hψr, hgt, hwa] at hT

theorem IntendedCodeHyps.of_fnT_empty {O : Inox.Semantics.Oracle} {R : InputRead}
    {r : Inox.TermSteps} {L : Link} (hfn : L.fnT.isEmpty = true)
    (_hfnT : fnTCheck R r L = true) (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hψ : L.ψ = []) (hψr : L.ψr = []) (hwa : L.wa = []) :
    IntendedCodeHyps O R L :=
  IntendedCodeHyps.empty hψ hψr (gt_nil_of_fnT_empty hgt hfn) hwa

theorem dispFreeRetOk_empty {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hψ : L.ψ = []) (hψr : L.ψr = []) (hgt : L.gt = []) (hwa : L.wa = []) :
    dispFreeRetOk R r L = true := by
  have hAppsNone : ∀ g, (L.sig R).apps g = none := by
    intro g
    simp [Link.sig, Link.appTy, hψ, hψr, hgt, hwa]
  have hnd : ∀ g, noDataApp R L g = true := fun g => by simp [noDataApp, hAppsNone g]
  simp [dispFreeRetOk, hψ, hψr, hwa, hnd]

theorem dispFreeRetOk_of_fnT_empty {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hfn : L.fnT.isEmpty = true) (_hfnT : fnTCheck R r L = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hψ : L.ψ = []) (hψr : L.ψr = []) (hwa : L.wa = []) :
    dispFreeRetOk R r L = true :=
  dispFreeRetOk_empty hψ hψr (gt_nil_of_fnT_empty hgt hfn) hwa

section UrRfInvariance

theorem linkIntendedGraph_withUr (O : Inox.Semantics.Oracle) (R : InputRead) (L0 : Link)
    (u : List (Inox.Semantics.Id × List Inox.Semantics.Id × Inox.Semantics.Id × Inox.Semantics.Expr)) :
    linkIntendedGraph O R { L0 with ur := u } = linkIntendedGraph O R L0 := rfl

theorem linkIntendedGraph_withRefs (O : Inox.Semantics.Oracle) (R : InputRead)
    (r : Inox.TermSteps) (L0 : Link) :
    linkIntendedGraph O R (L0.withRefs R r) = linkIntendedGraph O R L0 := rfl

theorem intendedDomHyps_of_withUr {O : Inox.Semantics.Oracle} {R : InputRead} {L0 : Link}
    {u : List (Inox.Semantics.Id × List Inox.Semantics.Id × Inox.Semantics.Id × Inox.Semantics.Expr)}
    (h : IntendedDomHyps O R L0) : IntendedDomHyps O R { L0 with ur := u } := h

theorem intendedDomHyps_of_withRefs {O : Inox.Semantics.Oracle} {R : InputRead}
    {r : Inox.TermSteps} {L0 : Link} (h : IntendedDomHyps O R L0) :
    IntendedDomHyps O R (L0.withRefs R r) := h

theorem intendedFunHyps_of_withUr {O : Inox.Semantics.Oracle} {R : InputRead} {L0 : Link}
    {u : List (Inox.Semantics.Id × List Inox.Semantics.Id × Inox.Semantics.Id × Inox.Semantics.Expr)}
    (h : IntendedFunHyps O R L0) : IntendedFunHyps O R { L0 with ur := u } where
  lamsC_typed := h.lamsC_typed
  unints_eval := h.unints_eval
  unintsT_eval := h.unintsT_eval
  unints_rtyp := h.unints_rtyp
  gfuns_eval := h.gfuns_eval
  lams_eval := h.lams_eval

theorem intendedFunHyps_of_withRefs {O : Inox.Semantics.Oracle} {R : InputRead}
    {r : Inox.TermSteps} {L0 : Link} (h : IntendedFunHyps O R L0) :
    IntendedFunHyps O R (L0.withRefs R r) where
  lamsC_typed := h.lamsC_typed
  unints_eval := h.unints_eval
  unintsT_eval := h.unintsT_eval
  unints_rtyp := h.unints_rtyp
  gfuns_eval := h.gfuns_eval
  lams_eval := h.lams_eval

theorem intendedCodeHyps_of_withUr {O : Inox.Semantics.Oracle} {R : InputRead} {L0 : Link}
    {u : List (Inox.Semantics.Id × List Inox.Semantics.Id × Inox.Semantics.Id × Inox.Semantics.Expr)}
    (h : IntendedCodeHyps O R L0) : IntendedCodeHyps O R { L0 with ur := u } := h

theorem intendedCodeHyps_of_withRefs {O : Inox.Semantics.Oracle} {R : InputRead}
    {r : Inox.TermSteps} {L0 : Link} (h : IntendedCodeHyps O R L0) :
    IntendedCodeHyps O R (L0.withRefs R r) := h

theorem dispFreeRetOk_withUr {R : InputRead} {r : Inox.TermSteps} {L0 : Link}
    {u : List (Inox.Semantics.Id × List Inox.Semantics.Id × Inox.Semantics.Id × Inox.Semantics.Expr)} :
    dispFreeRetOk R r { L0 with ur := u } = dispFreeRetOk R r L0 := rfl

theorem dispFreeRetOk_withRefs {R : InputRead} {r : Inox.TermSteps} {L0 : Link} :
    dispFreeRetOk R r (L0.withRefs R r) = dispFreeRetOk R r L0 := rfl

end UrRfInvariance

private theorem classCodes_hit (v : Inox.Semantics.Value) :
    ∃ B, Inox.Lowered.classCodes (Inox.Classes.classCode v) = some B ∧ B v :=
  ⟨fun u => Inox.Classes.classCode u = Inox.Classes.classCode v,
    by simp [Inox.Lowered.classCodes], rfl⟩

private theorem has_cd_mono
    {Tk : Inox.Semantics.Id → Option (Inox.Semantics.Id × List Inox.Semantics.Ty × List Inox.Lowered.LK)}
    {Cd1 Cd2 : Inox.Semantics.Id → Inox.Semantics.Value → Prop}
    (h : ∀ g w, Cd1 g w → Cd2 g w) :
    ∀ {k v}, Inox.Lowered.Has Tk Cd1 k v → Inox.Lowered.Has Tk Cd2 k v := by
  intro k v hv
  induction hv with
  | int n => exact .int n
  | prim hp => exact .prim hp
  | any x => exact .any x
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih1 ih2 => exact .tupleCons ih1 ih2
  | data hc _ ih => exact .data hc ih
  | code hc => exact .code (h _ _ hc)
  | wrap i => exact .wrap i
  | bool b => exact .bool b
  | set _ hA hn ih => exact .set (fun x hx => ih x hx) hA hn
  | map _ _ _ hA hB hn ih1 ih2 ih3 =>
    exact .map (fun a b hab => ih1 a b hab) (fun a b hab => ih2 a b hab) ih3 hA hB hn
  | mset _ hA hn ih => exact .mset (fun x hx => ih x hx) hA hn
  | mmap _ _ _ hA hB hn ih1 ih2 ih3 =>
    exact .mmap (fun a b hab => ih1 a b hab) (fun a b hab => ih2 a b hab) ih3 hA hB hn
  | bv hb => exact .bv hb
  | char hc => exact .char hc
  | unit => exact .unit
  | real hr => exact .real hr
  | sbv hs => exact .sbv hs
  | fn hc => exact .fn (h _ _ hc)
  | fp hf hc => exact .fp hf hc
  | rm m => exact .rm m
  | str hs => exact .str hs

private theorem envOk_cd_mono {G : Inox.Semantics.Graph} {O : Inox.Semantics.Oracle}
    {P : Inox.Semantics.Program} {K : Inox.Semantics.Id → Option Inox.Semantics.Id}
    {C : Inox.Lowered.Codes}
    {Tk : Inox.Semantics.Id → Option (Inox.Semantics.Id × List Inox.Semantics.Ty × List Inox.Lowered.LK)}
    {Cd1 Cd2 : Inox.Semantics.Id → Inox.Semantics.Value → Prop} {B : ℤ}
    {Γ : Inox.Semantics.Id → Option (Inox.Semantics.Expr × Inox.Lowered.LK)} {env env' : Inox.Semantics.Env}
    (h : ∀ g w, Cd1 g w → Cd2 g w) (hE : Inox.Lowered.EnvOk G O P K C Tk Cd1 B Γ env env') :
    Inox.Lowered.EnvOk G O P K C Tk Cd2 B Γ env env' := by
  intro x y k hx
  obtain ⟨v, hv1, hv2, v', hv3, hv4⟩ := hE x y k hx
  exact ⟨v, hv1, has_cd_mono h hv2, v', hv3, hv4⟩

private theorem hApp_intended {O : Inox.Semantics.Oracle} {R : InputRead} {L : Link}
    (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hDisp : intendedDispCheck R L = true)
    (hDom : IntendedDomHyps O R L ∨ intendedDispPlainCheck R L = true) :
    ∀ g ks k, (L.sig R).apps g = some (ks, k) → ∀ w,
      Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L) g w →
      ∀ j B, Inox.Lowered.classCodes j = some B → B w →
      ∀ vs vs', Inox.Lowered.Has (L.sig R).kinds
          (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) (.tuple ks) (.TupleV vs) →
        Inox.Lowered.VKs (L.sig R).ctors Inox.Lowered.classCodes ks vs vs' →
        ∀ fuel r, Inox.Semantics.fapplyA (Inox.Semantics.asmC Inox.Semantics.noGraph O R.program)
            Inox.Semantics.noGraph O R.program fuel w vs = Inox.Semantics.Result.Ok r →
          Inox.Lowered.Has (L.sig R).kinds
            (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) k r ∧
          ∃ r', Inox.Lowered.VK (L.sig R).ctors Inox.Lowered.classCodes k r r' ∧
            ∃ gg, linkIntendedGraph O R L g = some gg ∧ gg (.IntV j :: vs') = .Ok r' := by
  rcases hDom with hDom | hPlain
  · intro g ks k hg w hw j B hj hB vs vs' hvs
    exact Inox.Lowered.dispCheck_hApp_classes hO hRsp hTW
      (Inox.Lowered.dispGraph_intendedGraph O R.program (L.sig R) (intendedTg R L) (.Env [] [])
        (intendedBaseG R L))
      (fun _ => sig_dsorts_mem) (fun _ _ _ _ => sig_kinds_mem) (fun _ _ => sig_ctors_mem)
      (fun _ _ => intendedTg_mem) (fun _ _ _ => sig_apps_mem) hDisp g ks k hg w hw j B hj hB
      vs vs' hvs (hDom g ks k hg vs hvs)
  · exact Inox.Lowered.dispPlainCheck_hApp hO hRsp hTW
      (Inox.Lowered.dispGraph_intendedGraph O R.program (L.sig R) (intendedTg R L) (.Env [] [])
        (intendedBaseG R L))
      (fun _ => sig_dsorts_mem) (fun _ _ _ _ => sig_kinds_mem) (fun _ _ => sig_ctors_mem)
      (fun _ _ => intendedTg_mem) (fun _ _ _ => sig_apps_mem) hPlain

private theorem hLamC_intended {O : Inox.Semantics.Oracle} {R : InputRead} {L : Link}
    (hO : O.Sound) (hDisp : intendedDispCheck R L = true)
    (hLamsC : intendedLamsCCheck R L = true) (hFun : IntendedFunHyps O R L) :
    ∀ c ps b h, (L.sig R).lamsC c = some (ps, b, h) → ∀ env,
      Inox.Semantics.env_types env = [] → Inox.Semantics.capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p.1 = .Ok w ∧
          Inox.Lowered.LamArgV (L.sig R) Inox.Lowered.classCodes
            (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) c p.1 w v)
          ((L.sig R).lamArgs c) vs →
      List.Forall₂ (fun p v => ∀ w,
          Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p.1 = .Ok w →
          Inox.Lowered.LamCT Inox.Lowered.DCodes.all (L.sig R) c p.1 w v)
          ((L.sig R).lamArgs c) vs →
      Inox.Lowered.Has (L.sig R).kinds
          (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) (.code h) (.ClosureV ps b env) ∧
        ∃ j B, Inox.Lowered.codesAt Inox.Lowered.DCodes.all h Inox.Lowered.classCodes j = some B ∧ B (.ClosureV ps b env) ∧
          ∃ gc, linkIntendedGraph O R L c = some gc ∧ gc vs = .Ok (.IntV j) := by
  exact Inox.Lowered.intended_hLamC (baseG := intendedBaseG R L) hO
    (Inox.Lowered.dispCheck_funTys (fun _ _ => intendedTg_mem) hDisp)
    (fun _ _ _ _ => sig_lamsC_mem) hLamsC hFun.lamsC_typed

private theorem mergeCall_intended_eval {O : Inox.Semantics.Oracle} {R : InputRead} {L : Link}
    {P : Inox.Semantics.Program} {fuel : ℤ} {env : Inox.Semantics.Env}
    {h c p1 p2 p3 : Inox.Semantics.Id} {ks m1 m2 cv : Inox.Semantics.Value}
    {gc : List Inox.Semantics.Value → Inox.Semantics.Result Inox.Semantics.Value}
    (hf : 0 < fuel) (hGh : linkIntendedGraph O R L h = some intendedMergeG)
    (hGc : linkIntendedGraph O R L c = some gc) (hcv : gc [] = .Ok cv)
    (h1 : Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p1 = .Ok ks)
    (h2 : Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p2 = .Ok m1)
    (h3 : Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p3 = .Ok m2)
    (hsafe : safeKeys [cv, ks, m1, m2] = true) :
    Inox.Semantics.fevalA (Inox.Semantics.asmC (linkIntendedGraph O R L) O P)
        (linkIntendedGraph O R L) O P fuel env (Inox.MergeFn.mergeCall h c p1 p2 p3) =
      Inox.MergeFn.mergeG [cv, ks, m1, m2] := by
  have ec : Inox.Semantics.fcallA (Inox.Semantics.asmC (linkIntendedGraph O R L) O P)
      (linkIntendedGraph O R L) O P fuel c [] (Inox.Semantics.env_types env) [] =
      Inox.Semantics.Result.Ok cv := by
    rw [Inox.Semantics.fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hGc]
    exact hcv
  simp only [Inox.MergeFn.mergeCall, Inox.Semantics.fevalA, Inox.Semantics.feval_listA, ec,
    h1, h2, h3]
  rw [Inox.Semantics.fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hGh]
  simp only [intendedMergeG, hsafe, ↓reduceIte]

private theorem noTP_intended {R : InputRead}
    {r : Inox.TermSteps} {L : Link} (hfnT : fnTCheck R r L = true) :
    Inox.Lowered.NoTP (L.sig R) R.program := by
  by_cases hnil : L.lm = [] ∧ L.lc = []
  · exact .inl fun c => by simp [Link.sig, hnil.1, hnil.2]
  · refine .inr fun f tparams ps' b' hf => ?_
    have hm := Inox.Bridge.lookup_fun_mem hf.choose_spec.choose_spec
    have hfn := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at hfn
    cases hlm : L.lm with
    | cons p ps =>
      have h' := hfn.1.1.1 p (by rw [hlm]; exact List.mem_cons_self)
      obtain ⟨c0, ps0, b0, h0⟩ := p
      simp only [lamCheck, Bool.and_eq_true, List.all_eq_true] at h'
      have := h'.1.1.1.2 _ hm
      simpa using this
    | nil =>
      cases hlcl : L.lc with
      | nil => exact absurd ⟨hlm, hlcl⟩ hnil
      | cons p ps =>
        have h' := hfn.1.1.2 p (by rw [hlcl]; exact List.mem_cons_self)
        obtain ⟨c0, ps0, b0, h0⟩ := p
        simp only [lcCheck, Bool.and_eq_true, List.all_eq_true] at h'
        have := h'.1.1.1.1.2 _ hm
        simpa using this

private theorem merge_ok_intended {O : Inox.Semantics.Oracle} (hO : O.Sound)
    {PW : Inox.Semantics.Program} (hTW : O.TypingWF PW) {P : Inox.Semantics.Program}
    {R : InputRead} {L : Link}
    (hne : ∀ c, Inox.Semantics.sort_equality P c = none)
    {g h c p1 p2 p3 x : Inox.Semantics.Id} {T : Inox.Semantics.Ty} {kk : Inox.Lowered.EK}
    (hfun : Inox.Encoded.FunIn g [] [p1, p2, p3]
      (Inox.MergeFn.mergeBody h c p1 p2 p3 x T) P)
    (hGg : linkIntendedGraph O R L g = none)
    (hGh : linkIntendedGraph O R L h = some intendedMergeG)
    (hGc : linkIntendedGraph O R L c = some fun _ => .Ok (.IntV 0))
    (hx1 : x ≠ p1) (hx2 : x ≠ p2) (hx3 : x ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hT : ∀ env w, O.has_type P env w T = true → Inox.MergeFn.KeyV kk w)
    (hWT : ∀ env w, O.WF (.has_type P env w T)) :
    Inox.Lowered.MergeOk (linkIntendedGraph O R L) O P g kk := by
  intro w ks m1 m2 r hkk hwk hks hm1 hm2 f0 hr fuel hf tps tenv
  obtain ⟨_, _, A, ks0, kl, rfl, hkl⟩ := hks
  obtain ⟨_, _, A1, B1, xs0, xs, d10, d1, rfl, hxs, hd1⟩ := hm1
  obtain ⟨_, _, kt, vt, ys0, ys, d20, d2, rfl, hys, hd2⟩ := hm2
  have hsafe : safeKeys [.IntV 0, .SetV A kl, .MapV A1 B1 xs d1, .MapV kt vt ys d2] = true :=
    safeKeys_of_mergeArgs hkk hwk
      ⟨_, _, A, ks0, kl, rfl, hkl⟩ ⟨_, _, A1, B1, xs0, xs, d10, d1, rfl, hxs, hd1⟩
      ⟨_, _, kt, vt, ys0, ys, d20, d2, rfl, hys, hd2⟩ 0
  let G' : Inox.Semantics.Graph := fun nm =>
    if nm = h then some Inox.MergeFn.mergeG else linkIntendedGraph O R L nm
  have hne_hc : c ≠ h := by
    intro hce; subst hce; rw [hGh] at hGc
    have := congrArg (fun fn => fn []) (Option.some.inj hGc)
    unfold intendedMergeG at this
    cases this
  have hne_gh : g ≠ h := by intro hge; subst hge; rw [hGh] at hGg; cases hGg
  have hG' : Inox.Semantics.fcallA (Inox.Semantics.asmC G' O P) G' O P fuel g tps tenv
      [.SetV A kl, .MapV A1 B1 xs d1, .MapV kt vt ys d2] = Inox.Semantics.Result.Ok r :=
    Inox.MergeFn.merge_ok hO hTW hne hfun (by simp [G', hne_gh, hGg]) (by simp [G'])
      (gc := fun _ => .Ok (.IntV 0)) (by simp [G', hne_hc, hGc]) rfl hx1 hx2 hx3 h12 h13 h23 hT hWT
      w (.SetV A kl) (.MapV A1 B1 xs d1) (.MapV kt vt ys d2) r hkk hwk
      ⟨_, _, A, ks0, kl, rfl, hkl⟩ ⟨_, _, A1, B1, xs0, xs, d10, d1, rfl, hxs, hd1⟩
      ⟨_, _, kt, vt, ys0, ys, d20, d2, rfl, hys, hd2⟩ f0 hr fuel hf tps tenv
  have hfn : ∀ G0 : Inox.Semantics.Graph, G0 g = none →
      Inox.Semantics.fcallA (Inox.Semantics.asmC G0 O P) G0 O P fuel g tps tenv
        [.SetV A kl, .MapV A1 B1 xs d1, .MapV kt vt ys d2] =
      Inox.Semantics.fevalA (Inox.Semantics.asmC G0 O P) G0 O P (fuel - 1)
        (.Env (Inox.Semantics.bind_types [] tps tenv)
          (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
            .Binding p3 (.MapV kt vt ys d2) :: []))
        (Inox.MergeFn.mergeBody h c p1 p2 p3 x T) := by
    intro G0 hG0
    cases P
    simp only [Inox.Encoded.FunIn] at hfun
    obtain ⟨_, _, hfun⟩ := hfun
    rw [Inox.Semantics.fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hG0]
    simp only [hfun, Inox.Semantics.bind_all]
  rw [hfn G' (by simp [G', hne_gh, hGg]), Inox.MergeFn.mergeBody,
    Inox.FMono.feval_assume_forall hO] at hG'
  cases ha : Inox.Semantics.asmC G' O P
      (.Env (Inox.Semantics.bind_types [] tps tenv)
        (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
          .Binding p3 (.MapV kt vt ys d2) :: []))
      [.Param x T]
      (.Equals (.MapApply (Inox.MergeFn.mergeCall h c p1 p2 p3) (.Variable x))
        (.IfExpr (.ElementOfSet (.Variable x) (.Variable p1))
          (.MapApply (.Variable p2) (.Variable x)) (.MapApply (.Variable p3) (.Variable x)))) with
  | none => simp [ha] at hG'
  | some b =>
    cases b
    · simp [ha] at hG'
    · simp only [ha] at hG'
      have hCallEq : ∀ (n : ℤ) (env0 : Inox.Semantics.Env), 0 < n →
          Inox.Semantics.lookup_var (Inox.Semantics.env_vars env0) p1 = .Ok (.SetV A kl) →
          Inox.Semantics.lookup_var (Inox.Semantics.env_vars env0) p2 = .Ok (.MapV A1 B1 xs d1) →
          Inox.Semantics.lookup_var (Inox.Semantics.env_vars env0) p3 = .Ok (.MapV kt vt ys d2) →
          Inox.Semantics.fevalA (Inox.Semantics.asmC (linkIntendedGraph O R L) O P)
            (linkIntendedGraph O R L) O P n env0 (Inox.MergeFn.mergeCall h c p1 p2 p3) =
          Inox.Semantics.fevalA (Inox.Semantics.asmC G' O P) G' O P n env0
            (Inox.MergeFn.mergeCall h c p1 p2 p3) := by
        intro n env0 hn e1 e2 e3
        rw [mergeCall_intended_eval hn hGh hGc rfl e1 e2 e3 hsafe,
          Inox.MergeFn.mergeCall_eval hn (by simp [G']) (gc := fun _ => .Ok (.IntV 0))
            (by simp [G', hne_hc, hGc]) rfl e1 e2 e3]
      let qbody : Inox.Semantics.Expr :=
        .Equals (.MapApply (Inox.MergeFn.mergeCall h c p1 p2 p3) (.Variable x))
          (.IfExpr (.ElementOfSet (.Variable x) (.Variable p1))
            (.MapApply (.Variable p2) (.Variable x)) (.MapApply (.Variable p3) (.Variable x)))
      let env0 : Inox.Semantics.Env :=
        .Env (Inox.Semantics.bind_types [] tps tenv)
          (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
            .Binding p3 (.MapV kt vt ys d2) :: [])
      have hcap : Inox.Semantics.capture env0 (.Forall [.Param x T] qbody) =
          .Env (Inox.Semantics.bind_types [] tps tenv)
            (Inox.Semantics.sort_bindings (Inox.Semantics.trim_vars (.Forall [.Param x T] qbody) []
              (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
                .Binding p3 (.MapV kt vt ys d2) :: []))) := rfl
      have htrim1 : Inox.Semantics.lookup_var
          (Inox.Semantics.sort_bindings (Inox.Semantics.trim_vars (.Forall [.Param x T] qbody) []
            (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
              .Binding p3 (.MapV kt vt ys d2) :: []))) p1 = .Ok (.SetV A kl) := by
        have hocc : Inox.Semantics.occurs_free p1 (.Forall [.Param x T] qbody) = true := by
          simp [qbody, Inox.Semantics.occurs_free, Inox.Semantics.occurs_free_params,
            Inox.Semantics.param_ids, Inox.Semantics.mem_id, Inox.MergeFn.mergeCall, hx1.symm]
        have := Inox.Canon.lookup_sort_trim hocc
          (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
            .Binding p3 (.MapV kt vt ys d2) :: [])
        simpa [Inox.Semantics.lookup_var] using this
      have htrim2 : Inox.Semantics.lookup_var
          (Inox.Semantics.sort_bindings (Inox.Semantics.trim_vars (.Forall [.Param x T] qbody) []
            (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
              .Binding p3 (.MapV kt vt ys d2) :: []))) p2 = .Ok (.MapV A1 B1 xs d1) := by
        have hocc : Inox.Semantics.occurs_free p2 (.Forall [.Param x T] qbody) = true := by
          simp [qbody, Inox.Semantics.occurs_free, Inox.Semantics.occurs_free_params,
            Inox.Semantics.param_ids, Inox.Semantics.mem_id, Inox.MergeFn.mergeCall, hx2.symm]
        have := Inox.Canon.lookup_sort_trim hocc
          (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
            .Binding p3 (.MapV kt vt ys d2) :: [])
        simpa [Inox.Semantics.lookup_var, h12.symm] using this
      have htrim3 : Inox.Semantics.lookup_var
          (Inox.Semantics.sort_bindings (Inox.Semantics.trim_vars (.Forall [.Param x T] qbody) []
            (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
              .Binding p3 (.MapV kt vt ys d2) :: []))) p3 = .Ok (.MapV kt vt ys d2) := by
        have hocc : Inox.Semantics.occurs_free p3 (.Forall [.Param x T] qbody) = true := by
          simp [qbody, Inox.Semantics.occurs_free, Inox.Semantics.occurs_free_params,
            Inox.Semantics.param_ids, Inox.Semantics.mem_id, Inox.MergeFn.mergeCall, hx3.symm]
        have := Inox.Canon.lookup_sort_trim hocc
          (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
            .Binding p3 (.MapV kt vt ys d2) :: [])
        simpa [Inox.Semantics.lookup_var, h13.symm, h23.symm] using this
      have hasm : Inox.Semantics.asmC (linkIntendedGraph O R L) O P env0 [.Param x T] qbody =
          some true := by
        refine (Inox.FMono.asmC_true_iff hO).2 fun vs hvs => ?_
        obtain ⟨m, hm⟩ := (Inox.FMono.asmC_true_iff hO).1 ha vs hvs
        change Inox.Semantics.ftinstanceA (Inox.Semantics.asmC G' O P) G' O P m
          (Inox.Semantics.capture env0 (.Forall [.Param x T] qbody))
          [.Param x T] vs qbody = .Ok true at hm
        cases vs with
        | nil =>
          simp [Inox.Semantics.ftinstanceA, hcap, Inox.Semantics.param_ids,
            Inox.Semantics.bind_all] at hm
        | cons u us =>
          cases us with
          | cons _ _ =>
            simp [Inox.Semantics.ftinstanceA, hcap, Inox.Semantics.param_ids,
              Inox.Semantics.bind_all] at hm
          | nil =>
            refine ⟨max m 2, ?_⟩
            have hm' := (Inox.FMono.ftinstance_mono hO (Inox.Semantics.Asm.Le.refl _) (le_max_left m 2) _ _ _ _).ok hm
            simp only [Inox.Semantics.ftinstanceA, hcap, Inox.Semantics.bind_all,
              Inox.Semantics.param_ids, Inox.Semantics.append_env] at hm' ⊢
            have hlt1 : Inox.Semantics.lookup_var (.Binding x u ::
                Inox.Semantics.sort_bindings (Inox.Semantics.trim_vars (.Forall [.Param x T] qbody) []
                  (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
                    .Binding p3 (.MapV kt vt ys d2) :: []))) p1 = .Ok (.SetV A kl) := by
              simp [Inox.Semantics.lookup_var, hx1.symm, htrim1]
            have hlt2 : Inox.Semantics.lookup_var (.Binding x u ::
                Inox.Semantics.sort_bindings (Inox.Semantics.trim_vars (.Forall [.Param x T] qbody) []
                  (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
                    .Binding p3 (.MapV kt vt ys d2) :: []))) p2 = .Ok (.MapV A1 B1 xs d1) := by
              simp [Inox.Semantics.lookup_var, hx2.symm, htrim2]
            have hlt3 : Inox.Semantics.lookup_var (.Binding x u ::
                Inox.Semantics.sort_bindings (Inox.Semantics.trim_vars (.Forall [.Param x T] qbody) []
                  (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
                    .Binding p3 (.MapV kt vt ys d2) :: []))) p3 = .Ok (.MapV kt vt ys d2) := by
              simp [Inox.Semantics.lookup_var, hx3.symm, htrim3]
            let envU : Inox.Semantics.Env :=
              .Env (Inox.Semantics.bind_types [] tps tenv) (.Binding x u ::
                Inox.Semantics.sort_bindings (Inox.Semantics.trim_vars (.Forall [.Param x T] qbody) []
                  (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
                    .Binding p3 (.MapV kt vt ys d2) :: [])))
            have heqC := hCallEq (max m 2) envU (by omega) hlt1 hlt2 hlt3
            change Inox.Semantics.ftruthA (Inox.Semantics.asmC G' O P) G' O P (max m 2) envU qbody =
              .Ok true at hm'
            change Inox.Semantics.ftruthA (Inox.Semantics.asmC (linkIntendedGraph O R L) O P)
              (linkIntendedGraph O R L) O P (max m 2) envU qbody = .Ok true
            have hlhs : Inox.Semantics.fevalA (Inox.Semantics.asmC (linkIntendedGraph O R L) O P)
                (linkIntendedGraph O R L) O P (max m 2) envU
                (.MapApply (Inox.MergeFn.mergeCall h c p1 p2 p3) (.Variable x)) =
              Inox.Semantics.fevalA (Inox.Semantics.asmC G' O P) G' O P (max m 2) envU
                (.MapApply (Inox.MergeFn.mergeCall h c p1 p2 p3) (.Variable x)) := by
              simp only [Inox.Semantics.fevalA, heqC]
            have hrhs : Inox.Semantics.fevalA (Inox.Semantics.asmC (linkIntendedGraph O R L) O P)
                (linkIntendedGraph O R L) O P (max m 2) envU
                (.IfExpr (.ElementOfSet (.Variable x) (.Variable p1))
                  (.MapApply (.Variable p2) (.Variable x))
                  (.MapApply (.Variable p3) (.Variable x))) =
              Inox.Semantics.fevalA (Inox.Semantics.asmC G' O P) G' O P (max m 2) envU
                (.IfExpr (.ElementOfSet (.Variable x) (.Variable p1))
                  (.MapApply (.Variable p2) (.Variable x))
                  (.MapApply (.Variable p3) (.Variable x))) := by
              simp only [Inox.Semantics.fevalA, Inox.Semantics.feval_boolA, Inox.Semantics.feval_setA]
            rw [Inox.Semantics.ftruthA.eq_def] at hm' ⊢
            dsimp only [qbody] at hm' ⊢
            rw [Inox.Semantics.fevalA] at hm' ⊢
            rw [hlhs, hrhs]
            cases h1 : Inox.Semantics.fevalA (Inox.Semantics.asmC G' O P) G' O P (max m 2) envU
                (.MapApply (Inox.MergeFn.mergeCall h c p1 p2 p3) (.Variable x)) <;>
              simp [h1] at hm' ⊢
            cases h2 : Inox.Semantics.fevalA (Inox.Semantics.asmC G' O P) G' O P (max m 2) envU
                (.IfExpr (.ElementOfSet (.Variable x) (.Variable p1))
                  (.MapApply (.Variable p2) (.Variable x))
                  (.MapApply (.Variable p3) (.Variable x))) <;>
              simp [h2] at hm' ⊢
            cases h3 : O.value_eq P (max m 2) _ _ <;> simp [h3] at hm' ⊢
            exact hm'
      rw [hfn (linkIntendedGraph O R L) hGg, Inox.MergeFn.mergeBody,
        Inox.FMono.feval_assume_forall hO, hasm]
      rw [← hCallEq (fuel - 1) _ (by omega)
        (by simp [Inox.Semantics.env_vars, Inox.Semantics.lookup_var])
        (by simp [Inox.Semantics.env_vars, Inox.Semantics.lookup_var, h12.symm])
        (by simp [Inox.Semantics.env_vars, Inox.Semantics.lookup_var, h13.symm, h23.symm])] at hG'
      exact hG'

private theorem mapsOk_intended {O : Inox.Semantics.Oracle} (hO : O.Sound)
    {PW : Inox.Semantics.Program} (hTW : O.TypingWF PW) {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L0 L : Link}
    (hlink : linkCheckWith qOk R r L = true) (hfnT : fnTCheck R r L = true)
    (hfn : L.fnT.isEmpty = true) (hLink : LinkChecks qOk R r L)
    (hLp0 : linkProgram R r L0 = linkProgram R r L) :
    Inox.Lowered.MapsOk (linkIntendedGraph O R L) O (linkProgram R r L0) (L.sig R) := by
  rw [hLp0]
  have hlc : ∀ p ∈ L.lc, lcCheck R r L p = true := by
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at hfnT
    exact hfnT.1.1.2
  refine ⟨fun g kk hg => ?_, fun g hg => ?_, fun g o hg => ?_⟩
  · simp only [Link.sig, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨m, hm, rfl, hkm⟩ := hg
    obtain ⟨⟨e, he, hne⟩, ⟨p1, p2, p3, x, hfun, hx1, hx2, hx3, h12, h13, h23, -, hcs, -⟩,
      -, -, -, -, -, -, -, -⟩ := mergeCheck_spec (hLink.mg _ hm)
    have hmk := Inox.MergeFn.mergeKeyP_of_match hkm hcs
    refine merge_ok_intended hO hTW (sortEq_programWithR _ _ _ _) hfun
      (hne ▸ linkIntendedGraph_eq_none O hlink hfn hlc he)
      (linkIntendedGraph_mergeH O hlink hlc hm) (linkIntendedGraph_mergeC O hlink hlc hm)
      hx1 hx2 hx3 h12 h13 h23 ?_ ?_
    · intro env w ht
      unfold linkProgram programWithR at ht
      exact Inox.MergeFn.keyV_of_has_type_mergeKey hO hmk
        (fun _ _ h => Inox.Joined.lookup_sort_noEq h) env w ht
    · intro env w
      dsimp only [linkProgram, programWithR]
      exact Inox.MergeFn.wf_mergeKey hO hmk
        (fun _ _ h => Inox.Joined.lookup_sort_noEq h) env w
  · simp only [Link.sig, List.any_eq_true, beq_iff_eq] at hg
    obtain ⟨⟨c, K, V⟩, hc, rfl⟩ := hg
    obtain ⟨K', V', hcg⟩ := linkIntendedGraph_const O hlink hlc hc
    exact Inox.Lowered.constOk_graph hcg
  · exact Inox.Lowered.fpOk_graph (linkIntendedGraph_fp O hlink hlc hg)

private theorem dataHas_intended {R : InputRead} {r : Inox.TermSteps}
    {L : Link} {Cd : Inox.Semantics.Id → Inox.Semantics.Value → Prop}
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true) :
    DataHas Inox.Classes.classCode (L.sig R).kinds Cd (L.sig R).ctors Inox.Lowered.classCodes
      R.ctors R.sorts (L.elemData R) := by
  intro s hs x hx
  obtain ⟨⟨hd, hta⟩, -, hf⟩ := elemData_spec hs
  exact ⟨has_dataKind hd (by rw [hta]; rfl) hx, (lower_ty hM classCodes_hit hx hf).1⟩

private theorem baseSound_intended {O : Inox.Semantics.Oracle} (hO : O.Sound)
    (hRsp : O.Respects) {R : InputRead} (hTW : O.TypingWF R.program)
    {qOk : Inox.Semantics.Expr → Bool} {r : Inox.TermSteps} {L0 L : Link}
    (hlink : linkCheckWith qOk R r L = true)
    (hDisp : intendedDispCheck R L = true)
    (hLamsC : intendedLamsCCheck R L = true)
    (hfnT : fnTCheck R r L = true) (hfn : L.fnT.isEmpty = true)
    (hDom : IntendedDomHyps O R L ∨ intendedDispPlainCheck R L = true)
    (hFun : IntendedFunHyps O R L) (hLp0 : linkProgram R r L0 = linkProgram R r L) :
    Inox.Lowered.BaseSound (linkIntendedGraph O R L) O R.program (linkProgram R r L0)
      Inox.Lowered.classCodes (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
      (L.sig R) := by
  have hlc : ∀ p ∈ L.lc, lcCheck R r L p = true := by
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at hfnT
    exact hfnT.1.1.2
  have hInl0 : ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, Inox.Encoded.FunIn f tparams ps b R.program := by
    intro f ps b h
    simp only [Link.sig] at h
    split at h
    · next f0 tps ps0 _ _ b0 hl =>
      split at h
      · next he =>
        subst he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨tps, _, _, hl⟩
      · cases h
    · cases h
  have hInl : ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, Inox.Encoded.FunIn f tparams ps b R.program ∧
        ∀ ts, (L.sig R).inlT f = some ts → ts = tparams := by
    intro f ps b h
    obtain ⟨tparams, hf⟩ := hInl0 f ps b h
    refine ⟨tparams, hf, fun ts ht => ?_⟩
    obtain ⟨_, _, hf'⟩ : ∃ pts r, Inox.Semantics.lookup_fun R.funs f = .Ok (.FunDef f tparams ps pts r b) := hf
    simp only [Link.sig, hf'] at ht
    simpa using ht.symm
  refine Inox.Lowered.base_sound hO hTW (hLp0 ▸ rfuns_intended hlink) (hLp0 ▸ ctors_intended hlink)
    (linkIntendedGraph_rfun_none O hlink hfn hlc)
    (hApp_intended hO hRsp hTW hDisp hDom) hFun.unints_eval hFun.unintsT_eval hFun.gfuns_eval
    (fun c ps b h n caps hl => by
      have := hFun.lams_eval (linkProgram R r L0) c ps b h n caps hl
      exact this)
    (hLamC_intended hO hDisp hLamsC hFun) hInl (noTP_intended hfnT) (fun h => nomatch h)

private theorem upOk_intended {O : Inox.Semantics.Oracle} (hO : O.Sound)
    {qOk : Inox.Semantics.Expr → Bool} {R : InputRead} {r : Inox.TermSteps} {L0 L : Link}
    (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hlink : linkCheckWith qOk R r L = true) (hLink : LinkChecks qOk R r L)
    (hfnT : fnTCheck R r L = true) (hfn : L.fnT.isEmpty = true)
    (hLp0 : linkProgram R r L0 = linkProgram R r L) :
    UpOk (linkIntendedGraph O R L) O R.program (linkProgram R r L0) (L.sig R)
      Inox.Lowered.classCodes (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
      (upV L (L.targs R))
      (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs = true then L.sortPairs else []) := by
  have hlc : ∀ p ∈ L.lc, lcCheck R r L p = true := by
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at hfnT
    exact hfnT.1.1.2
  have hdl : dataLinkCheck R L (linkProgram R r L0)
      (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs = true then L.sortPairs else []) =
      true := by
    have := hLink.dataLink
    rw [← hLp0] at this
    exact this
  have htyp0 := hLink.typFns
  simp only [typFnsCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at htyp0
  rw [← hLp0] at htyp0
  have hA : typFnOk R L (linkProgram R r L0)
      (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs = true then L.sortPairs else [])
      (L.sig R).typFns = true := htyp0.1
  have hG : ∀ T g s', (T, g, s') ∈ (L.sig R).typFns → linkIntendedGraph O R L g = none := by
    intro T g s' hm
    obtain ⟨e, he, hne⟩ := htyp0.2.1 (T, g, s') hm
    have hn' : (Inox.Bridge.sigOf e).name = g := hne
    rw [← hn']
    exact linkIntendedGraph_eq_none O hlink hfn hlc he
  refine
    { prim := fun _ hv => Inox.Joined.upV_prim hv
      data := fun v' s Ts s' E E' hm hE ht => by
        have hc := List.all_eq_true.mp hdl _ hm
        simp only [Bool.and_eq_true] at hc
        obtain ⟨a1, a2, a3, a4⟩ := up_typed (C := Inox.Lowered.classCodes)
          (Cd := Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
          hO hTW hTQ hdl (sizeOf v' + 1) v' (Nat.lt_succ_self _) s Ts s' E E' Ts hm
          (by rw [hE]; exact Inox.Joined.resolve_argTys hO [] hc.1.1) ht
        exact ⟨a1, a2, a3, .inr (.noClo a4)⟩
      wrap := fun v' a c s' E' hw ht => by
        simp only [Link.sig] at hw
        cases hτ : L.τ.lookup a with
        | none => simp [hτ] at hw
        | some c0 =>
          cases hτs : L.τs.lookup a with
          | none => simp [hτ, hτs] at hw
          | some s0 =>
            simp only [hτ, hτs, Option.some.injEq, Prod.mk.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            have hwrap : wrapLinkCheck L (linkProgram R r L0) = true := hLp0 ▸ hLink.wrap
            have hwc := List.all_eq_true.mp hwrap (a, _) (Inox.Lowered.mem_of_lookup hτ)
            simp only [hτs] at hwc
            exact wrap_typed hO hTQ hwc ht
      tuple := fun _ => rfl
      total := fun v' T g s' E tenv hm ht =>
        typing_total hO hTQ hA hG (sizeOf v' + 1) v' (Nat.lt_succ_self _) T g s' E tenv hm ht
      guarded := fun v' T g s' E E' hm hE ht hex => by
        simp only [Link.sig] at hm
        have hc := List.all_eq_true.mp hA _ hm
        simp only [typFnEntryOk] at hc
        cases T with
        | ADTType s Ts =>
          simp only [Bool.and_eq_true] at hc
          obtain ⟨a1, a2, a3, a4⟩ := up_guarded (C := Inox.Lowered.classCodes)
            (Cd := Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
            hO hTW hTQ hdl hA hG (sizeOf v' + 1) v' (Nat.lt_succ_self _) s Ts g s' E E' Ts hm
            (by rw [hE]; exact Inox.Joined.resolve_argTys hO [] hc.1.1.1.1) ht hex
          exact ⟨a1, a2, a3, .inr (.noClo a4)⟩
        | _ => simp at hc }

private theorem dispG_hasV_of_noDataApp {O : Inox.Semantics.Oracle}
    {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hDisp : intendedDispCheck R L = true)
    {s : Inox.Bridge.Sig} {ks : List Inox.Lowered.LK} {k : Inox.Lowered.LK}
    {Ts : List Inox.Semantics.Ty} {U : Inox.Semantics.Ty}
    (hg : (L.sig R).apps s.name = some (ks, k))
    (hTg : intendedTg R L s.name = some (.FunctionType Ts U))
    (hRes : (L.resCode s.name = none → resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s.ret = true) ∧
      (∀ g0, L.resCode s.name = some g0 → s.ret = .IntegerType))
    (hnd : noDataApp R L s.name = true) :
    ∀ j vs' v, Inox.Lowered.dispG O R.program (L.sig R) Inox.Lowered.classCodes
        (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
        (Inox.Lowered.typedDom O R.program (.Env [] []) (intendedTg R L))
        s.name ks k (.IntV j :: vs') = .Ok v →
      (∃ i, v = .IntV i ∧ s.ret = .IntegerType) ∨
        (∃ b, v = .BoolV b ∧ s.ret = .BooleanType) := by
  intro j vs' v hdv
  simp only [Inox.Lowered.dispG] at hdv
  split at hdv
  · next hex =>
    simp only [Inox.Semantics.Result.Ok.injEq] at hdv
    subst hdv
    obtain ⟨B, w, us, fuel, res, hj, hB, hw, hus, hdom, hvk, hf, hvk_v⟩ := hex.choose_spec
    have hAppT := Inox.Lowered.dispCheck_appTyped (env := .Env [] []) hO hTW
      (fun _ => sig_dsorts_mem) (fun _ _ => intendedTg_mem) (fun _ _ _ => sig_apps_mem) hDisp
    have hHasK : Inox.Lowered.Has (L.sig R).kinds
        (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) k res :=
      (hAppT s.name ks k hg w hw us hus hdom fuel res hf).1
    have hKT := Inox.Lowered.appsCheck_kt (fun _ _ _ => sig_apps_mem)
      (by simp only [intendedDispCheck, Inox.Lowered.dispCheck, Bool.and_eq_true] at hDisp; exact hDisp.2)
      s.name ks k hg Ts U hTg
    have hResNoneOfPrim : (k = .int ∨ k = .bool) → L.resCode s.name = none := by
      intro hk
      by_contra hne
      obtain ⟨g0, hg0⟩ := Option.ne_none_iff_exists'.mp hne
      cases ha : L.appTy R s.name <;> simp [Link.sig, hg0, ha] at hg
      rcases hk with hkeq | hkeq <;> simp [hkeq] at hg
    have hk_cases : (∃ i, k = .int ∧ U = .IntegerType ∧ res = .IntV i) ∨
        (∃ b, k = .bool ∧ U = .BooleanType ∧ res = .BoolV b) ∨
        (∃ g0, k = .code g0) := by
      simp only [noDataApp, hg] at hnd
      cases k with
      | int =>
        cases hKT with
        | int => cases hHasK with | int i => exact .inl ⟨i, rfl, rfl, rfl⟩
        | ref _ =>
          have := hRes.1 (hResNoneOfPrim (.inl rfl))
          simp [resOk, wrapTy, tupTyOk, convEq, sbvEq, collRes] at this
      | bool =>
        cases hKT with
        | bool => cases hHasK with | bool b => exact .inr (.inl ⟨b, rfl, rfl, rfl⟩)
        | ref _ =>
          have := hRes.1 (hResNoneOfPrim (.inr rfl))
          simp [resOk, wrapTy, tupTyOk, convEq, sbvEq, collRes] at this
      | code g0 => exact .inr (.inr ⟨g0, rfl⟩)
      | prim | any | data _ | wrap _ | tuple _ | set _ | mset _ | mmap _ _ | map _ _ | bv _ _
      | char | unit | real | sbv _ | fn _ _ | fp _ _ | rm | str => simp at hnd
    rcases hk_cases with ⟨i, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl⟩ | ⟨g0, rfl⟩
    · have hr0 := hRes.1 (hResNoneOfPrim (.inl rfl))
      simp only [resOk, wrapTy, tupTyOk, convEq, sbvEq, collRes, Bool.false_and, Bool.or_false, Bool.and_true, Bool.and_false] at hr0
      have hsret : s.ret = .IntegerType := Inox.Lowered.tyEq_eq _ _ _ hr0
      rw [Inox.Lowered.vr_prim hvk_v rfl]
      exact .inl ⟨_, rfl, hsret⟩
    · have hr0 := hRes.1 (hResNoneOfPrim (.inr rfl))
      simp only [resOk, wrapTy, tupTyOk, convEq, sbvEq, collRes, Bool.false_or, Bool.and_true, Bool.false_and, Bool.or_false, Bool.and_false] at hr0
      have hsret : s.ret = .BooleanType := Inox.Lowered.tyEq_eq _ _ _ hr0
      rw [Inox.Lowered.vr_prim hvk_v rfl]
      exact .inr ⟨_, rfl, hsret⟩
    · have hFT := Inox.Lowered.dispCheck_funTys (fun _ _ => intendedTg_mem) hDisp
      have hcontra : ∀ {k0 : Inox.Lowered.LK} {U0 : Inox.Semantics.Ty},
          k0 = .code g0 →
          Inox.Lowered.KT (intendedTg R L) (fun s => (L.sig R).dsorts s = true) (L.sig R).dtargs k0 U0 →
          resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U0 s.ret = true → False := by
        intro k0 U0 hk0 hkt hrok
        cases hkt with
        | ref _ => simp [resOk, wrapTy, tupTyOk, convEq, sbvEq, collRes] at hrok
        | code hTg0 =>
          obtain ⟨As, B0, hFunT⟩ := hFT _ _ hTg0
          rw [hFunT] at hrok
          simp [resOk, wrapTy, tupTyOk, convEq, sbvEq, collRes] at hrok
        | _ => cases hk0
      have hrc_ne : L.resCode s.name ≠ none := fun hrc => hcontra rfl hKT (hRes.1 hrc)
      obtain ⟨g1, hg1⟩ := Option.ne_none_iff_exists'.mp hrc_ne
      have hsret : s.ret = .IntegerType := hRes.2 g1 hg1
      cases hHasK with
      | code hcd =>
        have hr' : ∃ j0, hex.choose = .IntV j0 := by
          obtain ⟨T0, hTg0, hTy0⟩ := hcd
          obtain ⟨As, B0, rfl⟩ := hFT _ _ hTg0
          obtain ⟨ps, b, e0, hres⟩ := Inox.Joined.fn_of_has_type hO hTW
            (sizeOf (Inox.Semantics.env_types (Inox.Semantics.Env.Env [] [])) +
              sizeOf (Inox.Semantics.Ty.FunctionType As B0) + 1)
            (.FunctionType As B0) (.Env [] []) res (by omega) hTy0.2 (by rw [hO.resolve]; rfl)
          rw [hres] at hvk_v
          have hvr_clo : ∀ {v' : Inox.Semantics.Value},
              Inox.Lowered.VR (L.sig R).ctors Inox.Lowered.classCodes (.ClosureV ps b e0) v' →
              ∃ j0, v' = .IntV j0 := by
            intro v' hv'
            generalize hv0 : (Inox.Semantics.Value.ClosureV ps b e0 : Inox.Semantics.Value) = v0 at hv'
            cases hv' with
            | prim hpr => simp [← hv0, Inox.Encoded.IsPrim] at hpr
            | adt _ _ | tuple _ | prop _ _ _ _ | set _ _ | map _ _ _ _ => cases hv0
            | code _ _ => exact ⟨_, rfl⟩
          exact hvr_clo hvk_v
        obtain ⟨j0, hj0⟩ := hr'
        rw [hj0]
        exact .inl ⟨_, rfl, hsret⟩
  · cases hdv

mutual
private def PlainDispK : Inox.Lowered.LK → Prop
  | .int | .prim | .any | .data _ | .code _ | .bool | .wrap _ | .real | .bv _ _ | .char | .unit
  | .sbv _ | .fp _ _ | .rm | .str | .mset _ => True
  | .tuple ks => PlainDispKs ks
  | _ => False

private def PlainDispKs : List Inox.Lowered.LK → Prop
  | [] => True
  | k :: ks => PlainDispK k ∧ PlainDispKs ks
end

private theorem vk_not_closure {K : Inox.Semantics.Id → Option Inox.Semantics.Id}
    {C : Inox.Lowered.Codes} {k : Inox.Lowered.LK} {x : Inox.Semantics.Value}
    {ps : List Inox.Semantics.Param} {b : Inox.Semantics.Expr} {env : Inox.Semantics.Env}
    (hk : PlainDispK k) (hv : Inox.Lowered.VK K C k x (.ClosureV ps b env)) : False := by
  cases k with
  | int | prim | any | data _ | code _ | bool | real | bv _ _ | str =>
    cases hv with
    | prim hpr => simp [Inox.Encoded.IsPrim] at hpr
  | wrap _ => obtain ⟨_, _, _, h⟩ := hv; cases h
  | char | unit | sbv _ | fp _ _ | rm => simp [Inox.Lowered.VK] at hv
  | tuple _ | mset _ => cases x <;> simp [Inox.Lowered.VK] at hv
  | _ => cases hk

private theorem plainField_plainDispK {S : List Inox.Semantics.Id}
    {A : Inox.Semantics.Id → List Inox.Semantics.Ty}
    {τ : List (Inox.Semantics.Id × Inox.Semantics.Id)} :
    ∀ {T : Inox.Semantics.Ty}, plainField S A T = true → PlainDispK (paramKind0 τ T)
  | .IntegerType, _ => by simp [paramKind0, wrapTy, fieldKindOfTy, PlainDispK]
  | .BooleanType, _ => by simp [paramKind0, wrapTy, PlainDispK]
  | .ADTType _ _, _ => by simp [paramKind0, wrapTy, fieldKindOfTy, PlainDispK]
  | .RefinementType _ T _, h => by
    simp only [plainField] at h
    have ih := plainField_plainDispK (S := S) (A := A) (τ := τ) h
    cases T with
    | IntegerType => simp [paramKind0, wrapTy, fieldKindOfTy, PlainDispK]
    | BooleanType => simp [paramKind0, wrapTy, fieldKindOfTy, PlainDispK]
    | ADTType _ _ => simp [paramKind0, wrapTy, fieldKindOfTy, PlainDispK]
    | RefinementType _ _ _ => simpa [paramKind0, wrapTy, fieldKindOfTy] using ih
    | _ => simp [plainField] at h
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .TypeParameter _, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [plainField] at h

private theorem argL_base_plainDispK {S : List Inox.Semantics.Id}
    {A : Inox.Semantics.Id → List Inox.Semantics.Ty}
    {τ : List (Inox.Semantics.Id × Inox.Semantics.Id)} {T : Inox.Semantics.Ty}
    (h : plainField S A T = true ∨ (wrapTy τ T).isSome = true ∨ primArg T = true) :
    PlainDispK (paramKind0 τ T) := by
  rcases h with h | h | h
  · exact plainField_plainDispK h
  · cases T with
    | TypeParameter a =>
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
      simp [paramKind0, hc, PlainDispK]
    | _ => simp [wrapTy] at h
  · cases T with
    | BVType sg w =>
      cases sg <;> simp_all [primArg, paramKind0, wrapTy, PlainDispK]
    | _ => simp_all [primArg, paramKind0, wrapTy, fieldKindOfTy, PlainDispK]

private theorem plainDispK_paramKind {L : Link} {R : InputRead} {T : Inox.Semantics.Ty}
    (hArg : ArgL (L.plainSorts R) (L.instTargs R) L.τ T ∨
      fnArg L.fg T = true ∨ fnArg (L.cg R) T = true)
    (hFK : Inox.Lowered.FK (paramKind L.τ L.fg (L.cg R) T) = true) :
    PlainDispK (paramKind L.τ L.fg (L.cg R) T) := by
  rcases hArg with hArg | hfg | hcg
  · rcases hArg with h | h | hb | ⟨Us, rfl, hUs⟩ | hs
    · have hp : ∀ {T'}, plainField (L.plainSorts R) (L.instTargs R) T' = true →
          paramKind L.τ L.fg (L.cg R) T' = paramKind0 L.τ T' := by
        intro T' h'
        cases T' <;> simp_all [plainField, paramKind]
      rw [hp h]
      exact plainField_plainDispK h
    · cases T with
      | TypeParameter a =>
        simp only [paramKind]
        exact argL_base_plainDispK (S := L.plainSorts R) (A := L.instTargs R) (.inr (.inl h))
      | _ => simp [wrapTy] at h
    · rw [paramKind_nt (by rintro _ rfl; simp [primArg] at hb)
        (by rintro _ _ rfl; simp [primArg] at hb)]
      exact argL_base_plainDispK (S := L.plainSorts R) (A := L.instTargs R) (.inr (.inr hb))
    · simp only [paramKind, PlainDispK]
      clear hFK
      induction Us with
      | nil => simp [PlainDispKs]
      | cons U Us ih =>
        simp only [List.map_cons, PlainDispKs]
        exact ⟨argL_base_plainDispK (hUs U List.mem_cons_self),
          ih fun V hV => hUs V (List.mem_cons_of_mem _ hV)⟩
    · cases T with
      | SetType E =>
        obtain ⟨p, hp⟩ := setArg_kind (τ := L.τ) (fg := L.fg) (cg := L.cg R) hs
        rw [hp]; trivial
      | MapType A B =>
        obtain ⟨p, q, -, -, hp⟩ := mapArg_kind (τ := L.τ) (fg := L.fg) (cg := L.cg R)
          (by simpa [setArg] using hs)
        rw [hp] at hFK; simp [Inox.Lowered.FK] at hFK
      | _ => simp [setArg, mapArg] at hs
  · cases T with
    | FunctionType As B =>
      simp only [fnArg, Bool.and_eq_true] at hfg
      obtain ⟨h0, hfn⟩ := Option.isSome_iff_exists.mp hfg.1
      simp only [paramKind, hfn] at hFK
      simp [Inox.Lowered.FK] at hFK
    | _ => simp [fnArg] at hfg
  · cases T with
    | FunctionType As B =>
      simp only [fnArg, Bool.and_eq_true] at hcg
      obtain ⟨h0, hcg0⟩ := Option.isSome_iff_exists.mp hcg.1
      simp only [paramKind] at hFK ⊢
      cases hfg0 : fnTyGraph L.fg (.FunctionType As B) with
      | some _ => rw [hfg0] at hFK; simp [Inox.Lowered.FK] at hFK
      | none => simp [hcg0, PlainDispK]
    | _ => simp [fnArg] at hcg

private theorem plainDispKs_map {L : Link} {R : InputRead} :
    ∀ {Ts : List Inox.Semantics.Ty},
      (∀ T ∈ Ts, ArgL (L.plainSorts R) (L.instTargs R) L.τ T ∨
        fnArg L.fg T = true ∨ fnArg (L.cg R) T = true) →
      Inox.Lowered.FKs (Ts.map (paramKind L.τ L.fg (L.cg R))) = true →
      PlainDispKs (Ts.map (paramKind L.τ L.fg (L.cg R)))
  | [], _, _ => by simp [PlainDispKs]
  | T :: Ts, hArg, hFK => by
    simp only [List.map_cons, Inox.Lowered.FKs, Bool.and_eq_true] at hFK
    simp only [List.map_cons, PlainDispKs]
    exact ⟨plainDispK_paramKind (hArg T List.mem_cons_self) hFK.1,
      plainDispKs_map (fun U hU => hArg U (List.mem_cons_of_mem _ hU)) hFK.2⟩

private theorem plainDispKs_mem : ∀ {ks : List Inox.Lowered.LK},
    PlainDispKs ks → ∀ k ∈ ks, PlainDispK k
  | [], _, _, h => by cases h
  | k :: ks, hk, k', h => by
    simp only [PlainDispKs] at hk
    rcases List.mem_cons.mp h with rfl | h
    · exact hk.1
    · exact plainDispKs_mem hk.2 k' h

private structure LinkCheckParts (R : InputRead) (r : Inox.TermSteps) (L : Link) : Prop where
  dataLink : dataLinkCheck R L (linkProgram R r L)
    (if dataLinkCheck R L (linkProgram R r L) L.sortPairs = true then L.sortPairs else []) = true
  free : ∀ p ∈ (Inox.Bridge.freeSigs r).zip (freeBodies R r L),
    (if p.1.fail = true then failSigOk r L p.1
     else if p.1.app = true then appSigOk r L p.1
     else (((((L.sig R).apps p.1.name).isSome || L.υ.any (·.2 == p.1.name)) ||
       L.mg.any (fun m => m.h == p.1.name || m.c == p.1.name)) ||
       L.cs.any (·.1 == p.1.name)) || L.fps.any (·.1 == p.1.name) ||
       (Inox.Bridge.kind (Inox.Bridge.dataOf r) p.1.ret).isSome &&
         (Inox.Bridge.infer (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r) p.1.params p.2 ==
           Inox.Bridge.kind (Inox.Bridge.dataOf r) p.1.ret)) = true
  dataMap : dataMapOk R.ctors R.sorts (L.sig R).ctors (Inox.Bridge.dataOf r) L.μ = true
  ψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true
  ψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true
  υ : unintsCheck R r L = true
  mg : ∀ m ∈ L.mg, mergeCheck R r L m = true
  cs : ∀ c ∈ L.cs, constCheck R r L c = true
  fps : ∀ f ∈ L.fps, fpCheck R r L f = true
  invs : invsBool R.funs R.sorts = true
  lm : ∀ p ∈ L.lm, lamFree R r L p.1 = true
  gt : ∀ p ∈ L.gt, gtCheck R r L p = true
  wa : ∀ p ∈ L.wa, waCheck R r L p = true
  held : heldOk R.funs R.sorts = true

private theorem linkCheckWith_parts {qOk : Inox.Semantics.Expr → Bool} {R : InputRead}
    {r : Inox.TermSteps} {L : Link} (h : linkCheckWith qOk R r L = true) :
    LinkCheckParts R r L := by
  unfold linkCheckWith at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hfr⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hdm⟩, hψ⟩, hψr⟩, hυ⟩, _⟩, _⟩, _⟩, _⟩, hmg⟩,
      ⟨hcs, hfps⟩⟩, hinvs⟩, hlm⟩, hgt⟩, hwa⟩, ⟨hheld, _⟩⟩, _⟩ := h
  exact ⟨hdl, List.all_eq_true.mp hfr, hdm, List.all_eq_true.mp hψ, List.all_eq_true.mp hψr, hυ,
    List.all_eq_true.mp hmg, List.all_eq_true.mp hcs, List.all_eq_true.mp hfps, hinvs,
    List.all_eq_true.mp hlm, List.all_eq_true.mp hgt, List.all_eq_true.mp hwa, hheld⟩

private theorem linkCheckWith_appTy {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hp : LinkCheckParts R r L) (hFnE : L.fnT = []) {g : Inox.Semantics.Id} {T : Inox.Semantics.Ty}
    (hApp : L.appTy R g = some T) :
    (∃ x, L.ψ.find? (·.2 == g) = some (x, g) ∧ (x, g) ∈ L.ψ ∧ appCheck R r L x g = true) ∨
    (∃ x, L.ψr.find? (·.2 == g) = some (x, g) ∧ (x, g) ∈ L.ψr ∧ rappCheck R r L x g = true) ∨
    ((g, T) ∈ L.wa ∧ waCheck R r L (g, T) = true) := by
  unfold Link.appTy at hApp
  cases h1 : L.ψ.find? (·.2 == g) with
  | some p =>
    obtain ⟨x, g'⟩ := p
    have hmem : (x, g') ∈ L.ψ := List.mem_of_find?_eq_some h1
    have hpg : g' = g := by simpa using List.find?_some h1
    subst hpg
    have hChk := hp.ψ (x, g') hmem
    simp only [appCheckL, hFnE, List.lookup_nil, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte] at hChk
    exact .inl ⟨x, rfl, hmem, hChk⟩
  | none =>
    rw [h1] at hApp
    cases h2 : L.ψr.find? (·.2 == g) with
    | some p =>
      obtain ⟨x, g'⟩ := p
      have hmem : (x, g') ∈ L.ψr := List.mem_of_find?_eq_some h2
      have hpg : g' = g := by simpa using List.find?_some h2
      subst hpg
      have hChk := hp.ψr (x, g') hmem
      exact .inr (.inl ⟨x, rfl, hmem, hChk⟩)
    | none =>
      rw [h2] at hApp
      cases h3 : L.gt.lookup g with
      | some T0 =>
        have hmem := mem_of_lookup_eq_some h3
        have hChk := hp.gt (g, T0) hmem
        exfalso
        cases T0 <;> simp [gtCheck, hFnE] at hChk
      | none =>
        rw [h3] at hApp
        simp only at hApp
        have hmem := mem_of_lookup_eq_some hApp
        exact .inr (.inr ⟨hmem, hp.wa (g, T) hmem⟩)

private theorem kind_ty_aux {D : List Inox.Bridge.Data} :
    ∀ (n : ℕ) (T : Inox.Semantics.Ty) (k : Inox.Bridge.K),
      sizeOf T < n → Inox.Bridge.kind D T = some k → k.ty = T
  | 0, T, _, hn, _ => by omega
  | n + 1, T, k, hn, hk => by
    have hls : ∀ (Ts : List Inox.Semantics.Ty) (ks : Inox.Bridge.K),
        sizeOf Ts ≤ n → Inox.Bridge.kinds D Ts = some ks → ks.tys = Ts := by
      intro Ts
      induction Ts with
      | nil =>
        intro ks _ h
        simp only [Inox.Bridge.kinds] at h
        cases h; rfl
      | cons U Us ih =>
        intro ks hsz h
        simp only [Inox.Bridge.kinds] at h
        cases hk1 : Inox.Bridge.kind D U with
        | none => rw [hk1] at h; cases h
        | some k1 =>
          cases hk2 : Inox.Bridge.kinds D Us with
          | none => rw [hk1, hk2] at h; cases h
          | some k2 =>
            rw [hk1, hk2] at h
            cases h
            simp only [List.cons.sizeOf_spec] at hsz
            have ht1 := kind_ty_aux n U k1 (by omega) hk1
            have ht2 := ih k2 (by omega) hk2
            simp [Inox.Bridge.K.tys, ht1, ht2]
    cases T with
    | IntegerType => simp [Inox.Bridge.kind] at hk; cases hk; rfl
    | BooleanType => simp [Inox.Bridge.kind] at hk; cases hk; rfl
    | RealType => simp [Inox.Bridge.kind] at hk; cases hk; rfl
    | BVType s w =>
      simp only [Inox.Bridge.kind] at hk
      split at hk <;> [cases hk; cases hk]; rfl
    | StringType => simp [Inox.Bridge.kind] at hk; cases hk; rfl
    | ADTType s Us =>
      cases Us with
      | nil =>
        simp only [Inox.Bridge.kind] at hk
        split at hk <;> [cases hk; cases hk]; rfl
      | cons _ _ => simp [Inox.Bridge.kind] at hk
    | SetType A =>
      simp only [Inox.Bridge.kind] at hk
      cases hkA : Inox.Bridge.kind D A with
      | none => rw [hkA] at hk; cases hk
      | some kA =>
        rw [hkA] at hk
        by_cases hc : Inox.Bridge.K.isElD (Inox.Bridge.foNames D) kA = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hk
          subst hk
          simp only [Inox.Semantics.Ty.SetType.sizeOf_spec] at hn
          simp [Inox.Bridge.K.ty, kind_ty_aux n A kA (by omega) hkA]
        · simp [hc] at hk
    | MapType A B =>
      simp only [Inox.Bridge.kind] at hk
      cases hkA : Inox.Bridge.kind D A with
      | none => rw [hkA] at hk; cases hk
      | some kA =>
        cases hkB : Inox.Bridge.kind D B with
        | none => rw [hkA, hkB] at hk; cases hk
        | some kB =>
          rw [hkA, hkB] at hk
          by_cases hc : Inox.Bridge.infSort (Inox.Bridge.trT D A) = true ∧
              Inox.Bridge.K.isFoD (Inox.Bridge.foNames D) kA = true ∧
              Inox.Bridge.K.isFoD (Inox.Bridge.foNames D) kB = true
          · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at hk
            subst hk
            simp only [Inox.Semantics.Ty.MapType.sizeOf_spec] at hn
            simp [Inox.Bridge.K.ty, kind_ty_aux n A kA (by omega) hkA,
              kind_ty_aux n B kB (by omega) hkB]
          · simp [hc] at hk
    | FunctionType As B =>
      simp only [Inox.Bridge.kind] at hk
      cases hkAs : Inox.Bridge.kinds D As with
      | none => rw [hkAs] at hk; cases hk
      | some ks =>
        cases hkB : Inox.Bridge.kind D B with
        | none => rw [hkAs, hkB] at hk; cases hk
        | some kB =>
          rw [hkAs, hkB] at hk
          cases hk
          simp only [Inox.Semantics.Ty.FunctionType.sizeOf_spec] at hn
          simp [Inox.Bridge.K.ty, hls As ks (by omega) hkAs, kind_ty_aux n B kB (by omega) hkB]
    | TupleType Ts =>
      simp only [Inox.Bridge.kind] at hk
      cases hkTs : Inox.Bridge.kinds D Ts with
      | none => rw [hkTs] at hk; cases hk
      | some ks =>
        rw [hkTs] at hk
        by_cases hc : (Inox.Bridge.findTuple D (Inox.Bridge.trTs D Ts)).isSome = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hk
          subst hk
          simp only [Inox.Semantics.Ty.TupleType.sizeOf_spec] at hn
          simp [Inox.Bridge.K.ty, hls Ts ks (by omega) hkTs]
        · simp [hc] at hk
    | _ => simp [Inox.Bridge.kind] at hk

private theorem kind_ty {D : List Inox.Bridge.Data} {T : Inox.Semantics.Ty} {k : Inox.Bridge.K}
    (hk : Inox.Bridge.kind D T = some k) : k.ty = T :=
  kind_ty_aux (sizeOf T + 1) T k (Nat.lt_succ_self _) hk

private theorem freeSigs_nodup {D : List Inox.Bridge.Data} {r : Inox.TermSteps}
    (hSig : Inox.Bridge.SigOk D (Inox.Bridge.sigsR r)) :
    ∀ {s1 s2 : Inox.Bridge.Sig}, s1 ∈ Inox.Bridge.freeSigs r → s2 ∈ Inox.Bridge.freeSigs r →
      s1.name = s2.name → s1 = s2 := by
  intro s1 s2 h1 h2 hnm
  have hnd := hSig.nodup
  have hm1 : s1 ∈ Inox.Bridge.sigsR r := List.mem_append_right _ h1
  have hm2 : s2 ∈ Inox.Bridge.sigsR r := List.mem_append_right _ h2
  obtain ⟨k1, hk1, hk1v⟩ := List.getElem_of_mem hm1
  obtain ⟨k2, hk2, hk2v⟩ := List.getElem_of_mem hm2
  have hidx : k1 = k2 := (List.Nodup.getElem_inj_iff hnd (i := k1) (j := k2)
    (hi := by simp [hk1]) (hj := by simp [hk2])).mp (by simp [hk1v, hk2v, hnm])
  subst hidx
  exact hk1v.symm.trans hk2v

private theorem resCode_eq_none_of_not_mem_psi {L : Link} {g : Inox.Semantics.Id}
    (hψ : ∀ p ∈ L.ψ, p.2 ≠ g) : L.resCode g = none := by
  unfold Link.resCode
  rw [List.find?_eq_none.mpr fun p hp he => hψ p hp (by simpa using he)]
  rfl

private theorem hasVs_of_forall₂
    {Hs : List Inox.Semantics.Ty → Inox.Semantics.Ty → Inox.Semantics.Id → Prop}
    {D : List Inox.Bridge.Data} :
    ∀ {vs : List Inox.Semantics.Value} {Ts : List Inox.Semantics.Ty},
      @List.Forall₂ Inox.Semantics.Value Inox.Semantics.Ty
        (@Inox.Bridge.HasV (mkTyping Hs) D) vs Ts →
      @Inox.Bridge.HasVs (mkTyping Hs) D vs Ts
  | [], [], .nil => by
    let : Inox.Bridge.FunTyping := mkTyping Hs
    simp [Inox.Bridge.HasVs]
  | _ :: _, _ :: _, .cons hv hvs => by
    let : Inox.Bridge.FunTyping := mkTyping Hs
    simp only [Inox.Bridge.HasVs]
    exact ⟨hv, hasVs_of_forall₂ hvs⟩

private theorem apps_trV_ext {O : Inox.Semantics.Oracle} {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L L0 : Link}
    (hD : Inox.Bridge.DataOk (Inox.Bridge.dataOf r))
    (hlc : linkCheckWith qOk R r L = true)
    (hDisp : intendedDispCheck R L = true)
    (hfnT : L.fnT.isEmpty = true)
    (hSD : (plainDatas (Inox.Bridge.dataOf r)).all
      (plainData (Inox.Bridge.dataOf r) (plainDatas (Inox.Bridge.dataOf r))) = true)
    (hAppEq : ∀ h, L0.appTy R h = L.appTy R h) :
    ∀ {h : Inox.Semantics.Id} {As : List Inox.Semantics.Ty} {B : Inox.Semantics.Ty},
      linkHs R r L0 As B h →
      (∀ A ∈ As, plainQField (plainDatas (Inox.Bridge.dataOf r)) A = true ∨
        ∃ Ts0 U0, A = .FunctionType Ts0 U0) →
      ∀ {g : List Inox.Semantics.Value → Inox.Semantics.Result Inox.Semantics.Value},
        linkIntendedGraph O R L h = some g →
        ∀ (j : ℤ) (vs vs' : List Inox.Semantics.Value),
          @List.Forall₂ Inox.Semantics.Value Inox.Semantics.Ty
            (@Inox.Bridge.HasV (mkTyping (linkHs R r L0)) (Inox.Bridge.dataOf r)) vs As →
          @List.Forall₂ Inox.Semantics.Value Inox.Semantics.Ty
            (@Inox.Bridge.HasV (mkTyping (linkHs R r L0)) (Inox.Bridge.dataOf r)) vs' As →
          vs.map (Inox.Bridge.trV (Inox.Bridge.dataOf r)) =
            vs'.map (Inox.Bridge.trV (Inox.Bridge.dataOf r)) →
          g (.IntV j :: vs) = g (.IntV j :: vs') := by
  intro h As B ⟨Ts, U, hApp0, _⟩ hAs g hg j vs1 vs2 hvs1 hvs2 htr
  rw [hAppEq] at hApp0
  have hTg : intendedTg R L h = some (.FunctionType Ts U) := by
    simp only [intendedTg, hApp0]
  have hmem : h ∈ intendedGs R L := intendedTg_mem hTg
  obtain ⟨ks, k, happs⟩ : ∃ ks k, (L.sig R).apps h = some (ks, k) ∧
      ks = Ts.map (paramKind L.τ L.fg (L.cg R)) :=
    ⟨Ts.map (paramKind L.τ L.fg (L.cg R)),
      ((L.resCode h).map Inox.Lowered.LK.code).getD (resKind L.τ (L.elemData R) U),
      by simp only [Link.sig, hApp0, Option.bind_some, funKinds, Option.map_some], rfl⟩
  have hg_eq : g = Inox.Lowered.dispG O R.program (L.sig R) Inox.Lowered.classCodes
      (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
      (Inox.Lowered.typedDom O R.program (.Env [] []) (intendedTg R L)) h ks k := by
    have happs1 := happs.1
    simp only [linkIntendedGraph, Inox.Lowered.intendedGraph, happs1] at hg
    exact (Option.some.inj hg).symm
  subst hg_eq
  have hFKs : Inox.Lowered.FKs ks = true := by
    simp only [intendedDispCheck, Inox.Lowered.dispCheck, Inox.Lowered.appsCheck,
      Bool.and_eq_true] at hDisp
    have hAC := List.all_eq_true.mp hDisp.2 h hmem
    simp only [happs.1, hTg, Bool.and_eq_true] at hAC
    exact hAC.1.1
  have hArgs : ∀ T ∈ Ts, ArgL (L.plainSorts R) (L.instTargs R) L.τ T ∨
      fnArg L.fg T = true ∨ fnArg (L.cg R) T = true := by
    have hFnE : L.fnT = [] := List.isEmpty_iff.mp hfnT
    rcases linkCheckWith_appTy (linkCheckWith_parts hlc) hFnE hApp0 with
      ⟨x, _, _, happChk⟩ | ⟨x, _, _, hrappChk⟩ | ⟨_, hwa⟩
    · obtain ⟨Ts', U', _, hEq', _, hArgsL, -⟩ := appCheck_spec happChk
      rw [hApp0] at hEq'; cases hEq'
      rcases hArgsL with hA | ⟨hA, -⟩
      · intro T hT; exact .inl (hA T hT)
      · exact hA
    · obtain ⟨_, Ts', U', _, hEq', _, hTss, -⟩ := rappCheck_spec hrappChk
      rw [hApp0] at hEq'; cases hEq'
      intro T hT
      exact (hTss T hT).imp id .inr
    · obtain ⟨Ts', U', hEq', _, hA, -⟩ := waCheck_spec hwa
      cases hEq'
      intro T hT; exact .inl (hA T hT)
  have hPks : PlainDispKs ks := by
    rw [happs.2]
    exact plainDispKs_map hArgs (by rw [← happs.2]; exact hFKs)
  by_cases hPQ : ∀ A ∈ As, plainQField (plainDatas (Inox.Bridge.dataOf r)) A = true
  · let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
    rw [trVs_inj_plain hD hSD vs1 vs2 As hPQ (hasVs_of_forall₂ hvs1) (hasVs_of_forall₂ hvs2) htr]
  · have hFn : ∃ A ∈ As, ∃ Ts0 U0, A = .FunctionType Ts0 U0 := by
      have ⟨A, hAm, hAf⟩ : ∃ A ∈ As, ¬ (plainQField (plainDatas (Inox.Bridge.dataOf r)) A = true) := by
        by_contra hnone
        exact hPQ fun A hA => by by_contra hf; exact hnone ⟨A, hA, hf⟩
      rcases hAs A hAm with hpt | hft
      · exact absurd hpt hAf
      · exact ⟨A, hAm, hft⟩
    have no_disp' : ∀ (w1 : List Inox.Semantics.Value),
        @List.Forall₂ Inox.Semantics.Value Inox.Semantics.Ty
          (@Inox.Bridge.HasV (mkTyping (linkHs R r L0)) (Inox.Bridge.dataOf r)) w1 As →
        ¬ ∃ r', Inox.Lowered.DispRes O R.program (L.sig R) Inox.Lowered.classCodes
          (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
          (Inox.Lowered.typedDom O R.program (.Env [] []) (intendedTg R L)) h ks k j w1 r' := by
      intro w1 hw1 ⟨r', _, _, xs, _, _, _, _, _, _, _, hvks, _, _⟩
      have hsub : ∀ {ks0 : List Inox.Lowered.LK} {xs0 w0 : List Inox.Semantics.Value}
          {As0 : List Inox.Semantics.Ty},
          PlainDispKs ks0 → (∃ A ∈ As0, ∃ Ts0 U0, A = .FunctionType Ts0 U0) →
          Inox.Lowered.VKs (L.sig R).ctors Inox.Lowered.classCodes ks0 xs0 w0 →
          @List.Forall₂ Inox.Semantics.Value Inox.Semantics.Ty
            (@Inox.Bridge.HasV (mkTyping (linkHs R r L0)) (Inox.Bridge.dataOf r)) w0 As0 → False := by
        intro ks0 xs0 w0 As0 hP0 hFn0 hvk0 hw0
        induction hw0 generalizing ks0 xs0 with
        | nil => obtain ⟨A, hA, _⟩ := hFn0; cases hA
        | @cons v1 A1 w1' As' hv1 hw1' ih =>
          cases ks0 with
          | nil => cases xs0 <;> simp [Inox.Lowered.VKs] at hvk0
          | cons k1 ks' =>
            cases xs0 with
            | nil => simp [Inox.Lowered.VKs] at hvk0
            | cons x1 xs' =>
              simp only [PlainDispKs] at hP0
              simp only [Inox.Lowered.VKs] at hvk0
              have hk1 : PlainDispK k1 := hP0.1
              rcases hFn0 with ⟨B0, hB0, Ts0, U0, rfl⟩
              rcases List.mem_cons.mp hB0 with hEq | hBmem
              · subst hEq
                let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
                obtain ⟨_, _, _, hclo, -⟩ := mkTyping_fun (Hs := linkHs R r L0) hv1
                simp only [Inox.Lowered.mkClo] at hclo
                rw [hclo] at hvk0
                exact vk_not_closure hk1 hvk0.1
              · exact ih hP0.2 ⟨.FunctionType Ts0 U0, hBmem, Ts0, U0, rfl⟩ hvk0.2
      exact hsub hPks hFn hvks hw1
    simp only [Inox.Lowered.dispG]
    split
    · exact absurd ‹_› (no_disp' vs1 hvs1)
    · split
      · exact absurd ‹_› (no_disp' vs2 hvs2)
      · rfl

private theorem has_notColl {T : Id → Option (Id × List Inox.Semantics.Ty × List Inox.Lowered.LK)}
    {Cd : Id → Inox.Semantics.Value → Prop}
    (hCd : ∀ g0 w, Cd g0 w → NotColl w) {k : Inox.Lowered.LK} {x : Inox.Semantics.Value}
    (hk : ArgKind k) (hfk : Inox.Lowered.FK k = true) (h : Inox.Lowered.Has T Cd k x) :
    NotColl x := by
  cases h with
  | prim hp => cases x <;> simp [Inox.Encoded.IsPrim] at hp <;> trivial
  | any _ | mset _ _ _ => simp [Inox.Lowered.FK] at hfk
  | set _ _ _ | map _ _ _ _ _ _ | mmap _ _ _ _ _ _ => exact absurd hk id
  | code hc | fn hc => exact hCd _ _ hc
  | int _ | tupleNil | tupleCons _ _ | data _ _ | wrap _ | bool _ | bv _ | char _ | unit
  | real _ | sbv _ | fp _ _ | rm _ | str _ => trivial

private theorem has_tuple_notColl {T : Id → Option (Id × List Inox.Semantics.Ty × List Inox.Lowered.LK)}
    {Cd : Id → Inox.Semantics.Value → Prop}
    (hCd : ∀ g0 w, Cd g0 w → NotColl w) :
    ∀ {ks : List Inox.Lowered.LK} {vs : List Inox.Semantics.Value},
      (∀ k ∈ ks, ArgKind k) → (∀ k ∈ ks, Inox.Lowered.FK k = true) →
      Inox.Lowered.Has T Cd (.tuple ks) (.TupleV vs) →
      List.Forall₂ (fun k x => (∀ e, k ≠ .mset e) → NotColl x) ks vs := by
  intro ks
  induction ks with
  | nil =>
    intro vs _ _ h
    cases h
    exact .nil
  | cons k ks ih =>
    intro vs hk hfk h
    cases h with
    | tupleCons h1 hr =>
      exact .cons (fun _ => has_notColl hCd (hk k List.mem_cons_self) (hfk k List.mem_cons_self) h1)
        (ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk'))
          (fun k' hk' => hfk k' (List.mem_cons_of_mem _ hk')) hr)

/-- `dispG` answers sets of the same elements alike when its parameter kinds read them by their
members. -/
private theorem dispG_congr_el' {O : Inox.Semantics.Oracle} {Ps : Inox.Semantics.Program}
    {S : Inox.Lowered.LSig} {C : Inox.Lowered.Codes} {Cd : Id → Inox.Semantics.Value → Prop}
    {Dm : Id → List Inox.Semantics.Value → Prop} {g : Id} {ks : List Inox.Lowered.LK}
    {k : Inox.Lowered.LK} (hk : ∀ k ∈ ks, ArgKind k)
    (hfk : ∀ k ∈ ks, Inox.Lowered.FK k = true) (hCd : ∀ g0 w, Cd g0 w → NotColl w) :
    ∀ {vs vs' : List Inox.Semantics.Value}, List.Forall₂ SameEl vs vs' →
      Inox.Lowered.dispG O Ps S C Cd Dm g ks k vs = Inox.Lowered.dispG O Ps S C Cd Dm g ks k vs'
  | [], [], .nil => rfl
  | x :: _, _ :: _, .cons hx hr => by
    rcases hx with rfl | ⟨A, xs, A', ys, rfl, rfl, -⟩ | ⟨A, B, xs, d, A', B', ys, rfl, rfl, -⟩
    · cases x with
      | IntV j =>
        simp only [Inox.Lowered.dispG]
        refine dite_choose_congr (f := fun r => Inox.Semantics.Result.Ok r) ?_ _
        intro r
        constructor
        · rintro ⟨B, w, vs, fuel, r0, h1, h2, h3, h4, h5, h6, h7, h8⟩
          exact ⟨B, w, vs, fuel, r0, h1, h2, h3, h4, h5,
            vks_sameEl hk (has_tuple_notColl hCd hk hfk h4) h6 hr, h7, h8⟩
        · rintro ⟨B, w, vs, fuel, r0, h1, h2, h3, h4, h5, h6, h7, h8⟩
          exact ⟨B, w, vs, fuel, r0, h1, h2, h3, h4, h5,
            vks_sameEl hk (has_tuple_notColl hCd hk hfk h4) h6 (sameEls_symm hr), h7, h8⟩
      | _ => simp [Inox.Lowered.dispG]
    · simp [Inox.Lowered.dispG]
    · simp [Inox.Lowered.dispG]

private theorem dispG_graphTy {O : Inox.Semantics.Oracle} {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hD : Inox.Bridge.DataOk (Inox.Bridge.dataOf r))
    (hSig : Inox.Bridge.SigOk (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r))
    (hlc : linkCheckWith qOk R r L = true)
    (hDisp : intendedDispCheck R L = true)
    (hfnT : L.fnT.isEmpty = true)
    {s : Inox.Bridge.Sig} {ks : List Inox.Lowered.LK} {k : Inox.Lowered.LK}
    (hs : s ∈ Inox.Bridge.freeSigs r)
    (happs : (L.sig R).apps s.name = some (ks, k))
    (hnd : noDataApp R L s.name = true) :
    let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L)
    Inox.Bridge.GraphTy (linkIntendedGraph O R L) (Inox.Bridge.dataOf r) s := by
  let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L)
  have hp := linkCheckWith_parts hlc
  have hFnE : L.fnT = [] := List.isEmpty_iff.mp hfnT
  have hApp0 : ∃ T, L.appTy R s.name = some T := by
    simp only [Link.sig] at happs
    cases hA : L.appTy R s.name with
    | none => rw [hA] at happs; cases happs
    | some T => exact ⟨T, rfl⟩
  obtain ⟨T, hAppT⟩ := hApp0
  have hFunT : ∃ Ts U, T = .FunctionType Ts U := by
    simp only [Link.sig, hAppT, Option.bind_some] at happs
    cases T <;> simp [funKinds] at happs
    exact ⟨_, _, rfl⟩
  obtain ⟨Ts, U, rfl⟩ := hFunT
  obtain ⟨hSD, Ts', hps, hTs', hRes⟩ :
      (plainDatas (Inox.Bridge.dataOf r)).all
        (plainData (Inox.Bridge.dataOf r) (plainDatas (Inox.Bridge.dataOf r))) = true ∧
      ∃ Ts', s.params.map Prod.snd = .IntegerType :: Ts' ∧
        (∀ T ∈ Ts', qArg (plainDatas (Inox.Bridge.dataOf r)) T = true) ∧
      ((L.resCode s.name = none → resOk (Inox.Bridge.dataOf r) L.μ L.τ L.τs (L.elemData R) U s.ret = true) ∧
        (∀ g0, L.resCode s.name = some g0 → s.ret = .IntegerType)) := by
    rcases linkCheckWith_appTy hp hFnE hAppT with
      ⟨x, _, _, happChk⟩ | ⟨x, _, _, hrappChk⟩ | ⟨_, hwa⟩
    · obtain ⟨Ts0, U0, _, hEq, _, _, _, _, hSD, hcase⟩ := appCheck_spec happChk
      rw [hAppT] at hEq; cases hEq
      rcases hcase with ⟨s', hs', hnm, hr1, hr2, Ts', hps, hTs'⟩ | ⟨hne, -⟩
      · cases freeSigs_nodup hSig hs' hs hnm
        exact ⟨hSD, Ts', hps, hTs', hr1, hr2⟩
      · exact absurd rfl (hne s hs)
    · obtain ⟨_, Ts0, U0, _, hEq, _, _, _, _, _, _, hnoψ, hSD, s', hs', hnm, hr1, Ts', hps, hTs'⟩ :=
        rappCheck_spec hrappChk
      rw [hAppT] at hEq; cases hEq
      cases freeSigs_nodup hSig hs' hs hnm
      exact ⟨hSD, Ts', hps, hTs', fun _ => hr1, fun g0 hg0 => by
        rw [resCode_eq_none_of_not_mem_psi hnoψ] at hg0; cases hg0⟩
    · obtain ⟨Ts0, U0, hEq, _, _, _, hFree, hnoψ, -⟩ := waCheck_spec hwa
      cases hEq
      obtain ⟨_, _, hr1, hSD, ⟨Ts', hps, hTs'⟩, _⟩ := waFree_spec (hFree s hs) rfl
      exact ⟨hSD, Ts', hps, fun T hT => by simp [qArg, hTs' T hT], fun _ => hr1, fun g0 hg0 => by
        rw [resCode_eq_none_of_not_mem_psi hnoψ] at hg0; cases hg0⟩
  have hFKs : Inox.Lowered.FKs ks = true := by
    have hAppsChk : Inox.Lowered.appsCheck (L.sig R) (intendedTg R L) (L.sig R).dsorts
        (L.sig R).dtargs (intendedGs R L) = true := by
      unfold intendedDispCheck Inox.Lowered.dispCheck at hDisp
      simp only [Bool.and_eq_true] at hDisp
      exact hDisp.2
    exact (Inox.Lowered.appsCheck_fk (fun _ _ _ => sig_apps_mem) hAppsChk s.name ks k happs).1
  have fk_mem : ∀ {ks : List Inox.Lowered.LK}, Inox.Lowered.FKs ks = true → ∀ k ∈ ks,
      Inox.Lowered.FK k = true := by
    intro ks hks k hk
    induction ks with
    | nil => cases hk
    | cons k0 ks ih =>
      simp only [Inox.Lowered.FKs, Bool.and_eq_true] at hks
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hks.1
      · exact ih hks.2 hk
  have hks : ∀ k ∈ ks, ArgKind k := by
    intro k hk
    have hfk := fk_mem hFKs k hk
    simp only [Link.sig, hAppT, Option.bind_some, funKinds] at happs
    obtain ⟨rfl, -⟩ := happs
    obtain ⟨T, -, rfl⟩ := List.mem_map.mp hk
    by_cases hm : mapArg T = true
    · cases T with
      | MapType A B =>
        obtain ⟨p, q, -, -, hp⟩ := mapArg_kind (τ := L.τ) (fg := L.fg) (cg := L.cg R) hm
        rw [hp] at hfk; simp [Inox.Lowered.FK] at hfk
      | _ => simp [mapArg] at hm
    · exact argKind_paramKind _ _ _ T (by simpa using hm)
  have hFT := Inox.Lowered.dispCheck_funTys (fun _ _ => intendedTg_mem) hDisp
  have hCd : ∀ g0 w, Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L) g0 w →
      NotColl w := by
    intro g0 w ⟨T0, hTg0, hTy0⟩
    obtain ⟨As, B0, rfl⟩ := hFT _ _ hTg0
    obtain ⟨ps, b, e0, rfl⟩ := Inox.Joined.fn_of_has_type hO hTW
      (sizeOf (Inox.Semantics.env_types (Inox.Semantics.Env.Env [] [])) +
        sizeOf (Inox.Semantics.Ty.FunctionType As B0) + 1)
      (.FunctionType As B0) (.Env [] []) w (by omega) hTy0.2 (by rw [hO.resolve]; rfl)
    trivial
  have hTg : intendedTg R L s.name = some (.FunctionType Ts U) := by
    simp only [intendedTg, hAppT]
  refine ⟨Inox.Lowered.dispG O R.program (L.sig R) Inox.Lowered.classCodes
    (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
    (Inox.Lowered.typedDom O R.program (.Env [] []) (intendedTg R L)) s.name ks k,
    by simp only [linkIntendedGraph, Inox.Lowered.intendedGraph, happs], ?_⟩
  intro vs v hvs hgv
  rw [hps] at hvs
  cases vs with
  | nil => cases hvs
  | cons v0 vs'0 =>
    cases hvs with
    | cons hv0 hvs' =>
      have hj : ∃ j, v0 = Inox.Semantics.Value.IntV j := by
        cases v0 <;> simp [Inox.Bridge.HasV] at hv0
        exact ⟨_, rfl⟩
      obtain ⟨j, rfl⟩ := hj
      obtain ⟨i, rfl, hret⟩ | ⟨b, rfl, hret⟩ :=
        dispG_hasV_of_noDataApp hO hTW hDisp happs hTg hRes hnd j vs'0 v hgv
      · refine ⟨by rw [hret]; trivial, fun vs' v' hvs2 htr hgv' => ?_⟩
        have hvs1 : @List.Forall₂ Inox.Semantics.Value Inox.Semantics.Ty
            (@Inox.Bridge.HasV _ (Inox.Bridge.dataOf r))
            (.IntV j :: vs'0) (.IntegerType :: Ts') := .cons hv0 hvs'
        rw [hps] at hvs2
        have hinj := trVs_sameEl hD hSD (.IntV j :: vs'0) vs' (.IntegerType :: Ts') (fun T hT => by
          rcases List.mem_cons.mp hT with rfl | hT
          · simp [qArg, plainQField]
          · exact hTs' T hT) (hasVs_of_forall₂ hvs1) (hasVs_of_forall₂ hvs2) htr
        rw [← dispG_congr_el' hks (fk_mem hFKs) hCd hinj, hgv] at hgv'
        cases hgv'
        rfl
      · refine ⟨by rw [hret]; trivial, fun vs' v' hvs2 htr hgv' => ?_⟩
        have hvs1 : @List.Forall₂ Inox.Semantics.Value Inox.Semantics.Ty
            (@Inox.Bridge.HasV _ (Inox.Bridge.dataOf r))
            (.IntV j :: vs'0) (.IntegerType :: Ts') := .cons hv0 hvs'
        rw [hps] at hvs2
        have hinj := trVs_sameEl hD hSD (.IntV j :: vs'0) vs' (.IntegerType :: Ts') (fun T hT => by
          rcases List.mem_cons.mp hT with rfl | hT
          · simp [qArg, plainQField]
          · exact hTs' T hT) (hasVs_of_forall₂ hvs1) (hasVs_of_forall₂ hvs2) htr
        rw [← dispG_congr_el' hks (fk_mem hFKs) hCd hinj, hgv] at hgv'
        cases hgv'
        rfl

private theorem apps_graphTy_of_mem {O : Inox.Semantics.Oracle} {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L L0 : Link}
    (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hD : Inox.Bridge.DataOk (Inox.Bridge.dataOf r))
    (hFo : Inox.Bridge.FoData (Inox.Bridge.dataOf r))
    (hSig : Inox.Bridge.SigOk (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r))
    (hlc : linkCheckWith qOk R r L = true)
    (hDisp : intendedDispCheck R L = true)
    (hLc : ∀ p ∈ L.lc, lcCheck R r L p = true)
    (hfnT : L.fnT.isEmpty = true)
    (hDispRet : dispFreeRetOk R r L = true)
    (hHs : linkHs R r L0 = linkHs R r L) :
    let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
    ∀ p ∈ (Inox.Bridge.freeSigs r).zip (freeBodies R r L),
      p.1.app = false → p.1.fail = false →
      (linkIntendedGraph O R L p.1.name = none ∧
        Inox.Bridge.HasTy (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
          p.1.params p.2 p.1.ret) ∨
        @Inox.Bridge.GraphTy (mkTyping (linkHs R r L0)) Inox.Bridge.FunCodes.classes
          (linkIntendedGraph O R L) (Inox.Bridge.dataOf r) p.1 := by
  rw [hHs]
  intro _
  let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L)
  have hp := linkCheckWith_parts hlc
  intro p hmem ha hf
  have hs : p.1 ∈ Inox.Bridge.freeSigs r := by
    obtain ⟨s0, b0⟩ := p
    exact (List.of_mem_zip hmem).1
  have hchk := hp.free p hmem
  simp only [ha, hf, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hExt : ((((((L.sig R).apps p.1.name).isSome || L.υ.any (·.2 == p.1.name)) ||
      L.mg.any (fun m => m.h == p.1.name || m.c == p.1.name)) ||
      L.cs.any (·.1 == p.1.name)) || L.fps.any (·.1 == p.1.name)) = true
  · right
    simp only [Bool.or_eq_true, Option.isSome_iff_exists] at hExt
    rcases hExt with ((((⟨⟨ks, k⟩, happs⟩ | hυ) | hmg) | hcs) | hfps)
    · have hnd : noDataApp R L p.1.name = true := by
        simp only [dispFreeRetOk, Bool.and_eq_true] at hDispRet
        have h1 := List.all_eq_true.mp hDispRet.1 p.1 hs
        simp only [ha, hf, Bool.false_or] at h1
        exact h1
      exact dispG_graphTy hO hTW hD hSig hlc hDisp hfnT hs happs hnd
    · obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp hυ
      have hqeq : q.2 = p.1.name := by simpa using hqe
      have hqc : (q.1, p.1.name) ∈ L.υ := by rw [← hqeq]; exact hq
      obtain ⟨_, _, _, _, _, _, _, ⟨s', hs', hnm, hps, hret⟩⟩ :=
        (unintsCheck_spec hp.υ).2 q.1 p.1.name hqc
      cases freeSigs_nodup hSig hs' hs hnm
      have hg := linkIntendedGraph_unint O hlc hfnT hLc hqc
      refine ⟨_, hg, fun vs v hvs hv => ?_⟩
      rw [hv]
      cases hv
      refine ⟨by rw [hret]; trivial, fun vs' v' _ _ hv' => ?_⟩
      cases hv'; rfl
    · obtain ⟨m, hm, hme⟩ := List.any_eq_true.mp hmg
      simp only [Bool.or_eq_true, beq_iff_eq] at hme
      obtain ⟨_, ⟨p1, p2, p3, x, _, _, _, _, _, _, _, hMK, _, ⟨s1, hs1, hnm1, hps1, hret1⟩⟩,
        ⟨s2, hs2, hnm2, hps2, hret2⟩, _⟩ := mergeCheck_spec (hp.mg m hm)
      rcases hme with hm1 | hm2
      · rw [hm1] at hnm1
        cases freeSigs_nodup hSig hs1 hs hnm1
        have hg := linkIntendedGraph_mergeH O hlc hLc hm
        rw [hm1] at hg
        refine ⟨intendedMergeG, hg, fun vs v hvs hv => ?_⟩
        simp only [intendedMergeG] at hv
        split at hv
        · cases hmty : Inox.MergeFn.mergeG_ty (G := fun _ => some Inox.MergeFn.mergeG) hD hMK
              rfl hps1 hret1 with
          | intro g0 hg0 =>
            obtain ⟨hg0_eq, hm_ty⟩ := hg0
            cases hg0_eq
            obtain ⟨hv1, hv2⟩ := hm_ty vs v hvs hv
            refine ⟨hv1, fun vs' v' hvs' htr hv' => ?_⟩
            simp only [intendedMergeG] at hv'
            split at hv'
            · exact hv2 vs' v' hvs' htr hv'
            · cases hv'
        · cases hv
      · rw [hm2] at hnm2
        cases freeSigs_nodup hSig hs2 hs hnm2
        have hg := linkIntendedGraph_mergeC O hlc hLc hm
        rw [hm2] at hg
        refine ⟨_, hg, fun vs v hvs hv => ?_⟩
        cases hv
        refine ⟨by rw [hret2]; trivial, fun vs' v' _ _ hv' => ?_⟩
        cases hv'; rfl
    · obtain ⟨⟨g0, K, V⟩, hcs_mem, hce⟩ := List.any_eq_true.mp hcs
      have hgeq : g0 = p.1.name := by simpa using hce
      subst hgeq
      obtain ⟨⟨s', hs', hnm, hps, hret⟩, hkd, _⟩ := constCheck_spec (hp.cs _ hcs_mem)
      cases freeSigs_nodup hSig hs' hs hnm
      have hfrag : Inox.Bridge.FragTy (Inox.Bridge.dataOf r) (.MapType K V) :=
        Inox.Bridge.fragTy_of_kind hFo hkd
      have hfind : ∃ K' V', L.cs.find? (·.1 == p.1.name) = some (p.1.name, K', V') := by
        cases hf0 : L.cs.find? (·.1 == p.1.name) with
        | none =>
          exfalso
          exact (by simpa using List.find?_eq_none.mp hf0 _ hcs_mem : False)
        | some q =>
          rcases q with ⟨a, K', V'⟩
          have hqeq : a = p.1.name := by simpa using List.find?_some hf0
          subst hqeq
          exact ⟨K', V', rfl⟩
      obtain ⟨K', V', hfind⟩ := hfind
      have hqmem : (p.1.name, K', V') ∈ L.cs := List.mem_of_find?_eq_some hfind
      obtain ⟨⟨s'', hs'', hnm'', hps'', hret''⟩, _, hAppNone, hυno, hmgno, _, _⟩ :=
        constCheck_spec (hp.cs _ hqmem)
      cases freeSigs_nodup hSig hs'' hs hnm''
      rw [hps] at hps''; cases hps''
      rw [hret] at hret''; cases hret''
      have hg : linkIntendedGraph O R L p.1.name = some (Inox.Lowered.constG K V) := by
        have happs_none : (L.sig R).apps p.1.name = none := by
          simp [Link.sig, hAppNone]
        have hlamsC_none : (L.sig R).lamsC p.1.name = none := by
          simp only [Link.sig]
          exact List.lookup_eq_none_iff.mpr fun z hz => by
            have hlchk := hLc z hz
            simp only [lcCheck, Bool.and_eq_true] at hlchk
            exact List.all_eq_true.mp hlchk.1.1.1.1.1.1.1.1.1.1.2 p.1 hs
        have hυ_none : L.υ.find? (·.2 == p.1.name) = none :=
          List.find?_eq_none.mpr fun q hq he => hυno q hq (by simpa using he)
        have hmg1_none : L.mg.find? (·.h == p.1.name) = none :=
          List.find?_eq_none.mpr fun m hm he => (hmgno m hm).1 (by simpa using he)
        have hmg2_none : L.mg.find? (·.c == p.1.name) = none :=
          List.find?_eq_none.mpr fun m hm he => (hmgno m hm).2 (by simpa using he)
        simp only [linkIntendedGraph, Inox.Lowered.intendedGraph, happs_none, hlamsC_none,
          intendedBaseG, hυ_none, hmg1_none, hmg2_none, hfind]
      refine ⟨Inox.Lowered.constG K V, hg, fun vs v hvs hv => ?_⟩
      rw [hps] at hvs
      cases vs with
      | nil => cases hvs
      | cons v0 vs_tail =>
        cases hvs with
        | cons hv0 hvs_nil =>
          cases vs_tail with
          | cons _ _ => cases hvs_nil
          | nil =>
            simp only [Inox.Lowered.constG] at hv
            cases hv
            simp only [Inox.Bridge.FragTy] at hfrag
            have hv_has : Inox.Bridge.HasV (Inox.Bridge.dataOf r)
                (.MapV K V [] v0) (.MapType K V) := by
              simp only [Inox.Bridge.HasV]
              exact ⟨Inox.Bridge.erase_frag hfrag.1, Inox.Bridge.erase_frag hfrag.2.1, hfrag.1, hfrag.2.1, hfrag.2.2, hv0, trivial⟩
            refine ⟨by rw [hret]; exact hv_has, fun vs' v' hvs' htr hv' => ?_⟩
            rw [hps] at hvs'
            cases hvs' with
            | cons hv0' hvs_nil' =>
              cases hvs_nil'
              simp only [Inox.Lowered.constG] at hv'
              cases hv'
              simp only [List.map_cons, List.cons.injEq] at htr
              simp only [Inox.Bridge.trV, Inox.Bridge.trEs, htr.1]
    · obtain ⟨⟨g0, o⟩, hfp_mem, hfe⟩ := List.any_eq_true.mp hfps
      have hgeq : g0 = p.1.name := by simpa using hfe
      subst hgeq
      have hfind : ∃ o', L.fps.find? (·.1 == p.1.name) = some (p.1.name, o') := by
        cases hf0 : L.fps.find? (·.1 == p.1.name) with
        | none =>
          exfalso
          exact (by simpa using List.find?_eq_none.mp hf0 _ hfp_mem : False)
        | some q =>
          rcases q with ⟨a, o'⟩
          have hqeq : a = p.1.name := by simpa using List.find?_some hf0
          subst hqeq
          exact ⟨o', rfl⟩
      obtain ⟨o', hfind⟩ := hfind
      have hqmem : (p.1.name, o') ∈ L.fps := List.mem_of_find?_eq_some hfind
      obtain ⟨⟨s', hs', hnm, _, _, hps, hret⟩, -⟩ := fpCheck_spec (hp.fps _ hqmem)
      cases freeSigs_nodup hSig hs' hs hnm
      have hsig_fp : (L.sig R).fps p.1.name = some o' := by simp [Link.sig, hfind]
      have hg := linkIntendedGraph_fp O hlc hLc hsig_fp
      refine ⟨o'.graph, hg, fun vs v hvs hv => ?_⟩
      refine ⟨by rw [hret]; exact fpFn_ret_ty hv, fun vs' v' hvs' htr hv' => ?_⟩
      have hbv := bv_args_eq (fpFn_params_bv o') (by rwa [← hps]) (by rwa [← hps]) htr
      rw [← hbv, hv] at hv'
      cases hv'
      rfl
  · left
    have hExtF : ((((((L.sig R).apps p.1.name).isSome || L.υ.any (·.2 == p.1.name)) ||
        L.mg.any (fun m => m.h == p.1.name || m.c == p.1.name)) ||
        L.cs.any (·.1 == p.1.name)) || L.fps.any (·.1 == p.1.name)) = false :=
      Bool.eq_false_iff.mpr hExt
    rw [hExtF, Bool.false_or] at hchk
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hchk
    obtain ⟨⟨k0, hk0⟩, hinfer⟩ := hchk
    rw [hk0] at hinfer
    simp only [Bool.or_eq_false_iff] at hExtF
    obtain ⟨⟨⟨⟨happsF, hυF⟩, hmgF⟩, hcsF⟩, hfpsF⟩ := hExtF
    have happs_none : (L.sig R).apps p.1.name = none := by
      cases ha0 : (L.sig R).apps p.1.name <;> simp_all
    have hApp_none : L.appTy R p.1.name = none := by
      cases hA : L.appTy R p.1.name with
      | none => rfl
      | some T =>
        exfalso
        have hFnE : L.fnT = [] := List.isEmpty_iff.mp hfnT
        rcases linkCheckWith_appTy hp hFnE hA with
          ⟨x, _, _, happChk⟩ | ⟨x, _, _, hrappChk⟩ | ⟨_, hwa⟩
        · obtain ⟨Ts0, U0, _, hEq, -⟩ := appCheck_spec happChk
          rw [hA] at hEq; cases hEq
          simp [Link.sig, hA, funKinds] at happs_none
        · obtain ⟨_, Ts0, U0, _, hEq, -⟩ := rappCheck_spec hrappChk
          rw [hA] at hEq; cases hEq
          simp [Link.sig, hA, funKinds] at happs_none
        · obtain ⟨Ts0, U0, hEq, -⟩ := waCheck_spec hwa
          cases hEq
          simp [Link.sig, hA, funKinds] at happs_none
    have hlamsC_none : (L.sig R).lamsC p.1.name = none := by
      simp only [Link.sig]
      exact List.lookup_eq_none_iff.mpr fun z hz => by
        have hlchk := hLc z hz
        simp only [lcCheck, Bool.and_eq_true] at hlchk
        exact List.all_eq_true.mp hlchk.1.1.1.1.1.1.1.1.1.1.2 p.1 hs
    have hυ_none : L.υ.find? (·.2 == p.1.name) = none :=
      List.find?_eq_none.mpr fun q hq he => List.any_eq_false.mp hυF q hq he
    have hmg1_none : L.mg.find? (·.h == p.1.name) = none :=
      List.find?_eq_none.mpr fun m hm he => by
        have h := List.any_eq_false.mp hmgF m hm; simp [he] at h
    have hmg2_none : L.mg.find? (·.c == p.1.name) = none :=
      List.find?_eq_none.mpr fun m hm he => by
        have h := List.any_eq_false.mp hmgF m hm; simp [he] at h
    have hcs_none : L.cs.find? (·.1 == p.1.name) = none :=
      List.find?_eq_none.mpr fun c hc he => List.any_eq_false.mp hcsF c hc he
    have hfps_none : L.fps.find? (·.1 == p.1.name) = none :=
      List.find?_eq_none.mpr fun f hf0 he => List.any_eq_false.mp hfpsF f hf0 he
    have hlm_none : L.lm.find? (·.1 == p.1.name) = none :=
      List.find?_eq_none.mpr fun q hq he => by
        have hqeq : q.1 = p.1.name := by simpa using he
        have hlf := hp.lm q hq
        simp only [lamFree, Bool.and_eq_true] at hlf
        have := List.all_eq_true.mp hlf.1.1.2 p.1 hs
        simp [hqeq] at this
    have hg_none : linkIntendedGraph O R L p.1.name = none := by
      simp only [linkIntendedGraph, Inox.Lowered.intendedGraph, happs_none, hlamsC_none,
        intendedBaseG, hυ_none, hmg1_none, hmg2_none, hcs_none, hfps_none, hlm_none]
    have hty := @Inox.Bridge.infer_sound (mkTyping (linkHs R r L)) Inox.Bridge.FunCodes.classes
      (Inox.Bridge.dataOf r) hD hFo (Inox.Bridge.sigsR r) p.1.params p.2 k0 hinfer
    rw [kind_ty hk0] at hty
    exact ⟨hg_none, hty⟩

private theorem freeBodies_zip_mem {R : InputRead} {r : Inox.TermSteps} {L : Link}
    {s : Inox.Bridge.Sig} (hs : s ∈ Inox.Bridge.freeSigs r) :
    ∃ b, (s, b) ∈ (Inox.Bridge.freeSigs r).zip (freeBodies R r L) := by
  have hall : ∀ (ss : List Inox.Bridge.Sig) (bs : List Inox.Semantics.Expr),
      ss.length = bs.length → s ∈ ss → ∃ b, (s, b) ∈ ss.zip bs := by
    intro ss bs hlen h
    induction ss generalizing bs with
    | nil => cases h
    | cons s0 ss ih =>
      cases bs with
      | nil => cases hlen
      | cons b0 bs =>
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨b0, List.mem_cons_self⟩
        · obtain ⟨b, hb⟩ := ih bs (by simpa using hlen) h
          exact ⟨b, List.mem_cons_of_mem _ hb⟩
  exact hall _ _ (by simp [freeBodies]) hs

private theorem linkIntendedGraph_none_of_app_fail {O : Inox.Semantics.Oracle}
    {qOk : Inox.Semantics.Expr → Bool} {R : InputRead} {r : Inox.TermSteps} {L : Link}
    (hlc : linkCheckWith qOk R r L = true)
    (hLc : ∀ p ∈ L.lc, lcCheck R r L p = true)
    (hfnT : L.fnT.isEmpty = true)
    {s : Inox.Bridge.Sig} (hs : s ∈ Inox.Bridge.freeSigs r) (haf : s.app = true ∨ s.fail = true) :
    linkIntendedGraph O R L s.name = none := by
  have hp := linkCheckWith_parts hlc
  have hFnE : L.fnT = [] := List.isEmpty_iff.mp hfnT
  obtain ⟨b, hzb⟩ := freeBodies_zip_mem (R := R) (r := r) (L := L) hs
  have hchk := hp.free (s, b) hzb
  have ⟨hnoψ, hnoψr, hnoυ, hnomg, hnocs, hnofps⟩ :
      (∀ p ∈ L.ψ, p.2 ≠ s.name) ∧ (∀ p ∈ L.ψr, p.2 ≠ s.name) ∧ (∀ p ∈ L.υ, p.2 ≠ s.name) ∧
      (∀ m ∈ L.mg, m.h ≠ s.name ∧ m.c ≠ s.name) ∧ (∀ c ∈ L.cs, c.1 ≠ s.name) ∧
      (∀ f ∈ L.fps, f.1 ≠ s.name) := by
    rcases haf with ha | hf
    · simp only [ha, ↓reduceIte] at hchk
      by_cases hf : s.fail = true
      · simp only [hf, ↓reduceIte, failSigOk, Bool.and_eq_true, Bool.not_eq_true',
          List.any_eq_false] at hchk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩ := hchk
        exact ⟨fun p hp0 he => by simpa [he] using h1 p hp0,
          fun p hp0 he => by simpa [he] using h2 p hp0,
          fun p hp0 he => by simpa [he] using h3 p hp0,
          fun m hm0 => ⟨fun he => by simpa [he] using h4 m hm0,
            fun he => by simpa [he] using h4 m hm0⟩,
          fun c hc0 he => by simpa [he] using h5 c hc0,
          fun f hf0 he => by simpa [he] using h6 f hf0⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, appSigOk, Bool.and_eq_true,
          Bool.not_eq_true', List.any_eq_false] at hchk
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩ := hchk
        exact ⟨fun p hp0 he => by simpa [he] using h1 p hp0,
          fun p hp0 he => by simpa [he] using h2 p hp0,
          fun p hp0 he => by simpa [he] using h3 p hp0,
          fun m hm0 => ⟨fun he => by simpa [he] using h4 m hm0,
            fun he => by simpa [he] using h4 m hm0⟩,
          fun c hc0 he => by simpa [he] using h5 c hc0,
          fun f hf0 he => by simpa [he] using h6 f hf0⟩
    · simp only [hf, ↓reduceIte, failSigOk, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false] at hchk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩ := hchk
      exact ⟨fun p hp0 he => by simpa [he] using h1 p hp0,
        fun p hp0 he => by simpa [he] using h2 p hp0,
        fun p hp0 he => by simpa [he] using h3 p hp0,
        fun m hm0 => ⟨fun he => by simpa [he] using h4 m hm0,
          fun he => by simpa [he] using h4 m hm0⟩,
        fun c hc0 he => by simpa [he] using h5 c hc0,
        fun f hf0 he => by simpa [he] using h6 f hf0⟩
  have hApp_none : L.appTy R s.name = none := by
    cases hA : L.appTy R s.name with
    | none => rfl
    | some T =>
      exfalso
      rcases linkCheckWith_appTy hp hFnE hA with
        ⟨x, _, hmem, _⟩ | ⟨x, _, hmem, _⟩ | ⟨_, hwa⟩
      · exact hnoψ _ hmem rfl
      · exact hnoψr _ hmem rfl
      · obtain ⟨_, _, _, _, _, _, hFree, -⟩ := waCheck_spec hwa
        obtain ⟨ha0, hf0, _⟩ := waFree_spec (hFree s hs) rfl
        rcases haf with ha | hf <;> simp_all
  have happs_none : (L.sig R).apps s.name = none := by simp [Link.sig, hApp_none]
  have hlamsC_none : (L.sig R).lamsC s.name = none := by
    simp only [Link.sig]
    exact List.lookup_eq_none_iff.mpr fun z hz => by
      have hlchk := hLc z hz
      simp only [lcCheck, Bool.and_eq_true] at hlchk
      exact List.all_eq_true.mp hlchk.1.1.1.1.1.1.1.1.1.1.2 s hs
  have hlm_none : L.lm.find? (·.1 == s.name) = none :=
    List.find?_eq_none.mpr fun q hq he => by
      have hqeq : q.1 = s.name := by simpa using he
      have hlf := hp.lm q hq
      simp only [lamFree, Bool.and_eq_true] at hlf
      have := List.all_eq_true.mp hlf.1.1.2 s hs
      simp [hqeq] at this
  have hυ_none : L.υ.find? (·.2 == s.name) = none :=
    List.find?_eq_none.mpr fun q hq he => hnoυ q hq (by simpa using he)
  have hmg1_none : L.mg.find? (·.h == s.name) = none :=
    List.find?_eq_none.mpr fun m hm he => (hnomg m hm).1 (by simpa using he)
  have hmg2_none : L.mg.find? (·.c == s.name) = none :=
    List.find?_eq_none.mpr fun m hm he => (hnomg m hm).2 (by simpa using he)
  have hcs_none : L.cs.find? (·.1 == s.name) = none :=
    List.find?_eq_none.mpr fun c hc he => hnocs c hc (by simpa using he)
  have hfps_none : L.fps.find? (·.1 == s.name) = none :=
    List.find?_eq_none.mpr fun f hf0 he => hnofps f hf0 (by simpa using he)
  simp only [linkIntendedGraph, Inox.Lowered.intendedGraph, happs_none, hlamsC_none,
    intendedBaseG, hυ_none, hmg1_none, hmg2_none, hcs_none, hfps_none, hlm_none]

private theorem ktCheck_code_not_resOk {D : List Inox.Bridge.Data}
    {M : List (Inox.Semantics.Ty × Inox.Semantics.Id)}
    {τ τs : List (Inox.Semantics.Id × Inox.Semantics.Id)} {ds : Inox.Semantics.Id → Bool}
    {Tg : Inox.Semantics.Id → Option Inox.Semantics.Ty}
    {Ds : Inox.Semantics.Id → Bool} {Ta : Inox.Semantics.Id → List Inox.Semantics.Ty}
    {g0 : Inox.Semantics.Id} {Ts2 : List Inox.Semantics.Ty} {U2 : Inox.Semantics.Ty}
    (hTg : Tg g0 = some (.FunctionType Ts2 U2))
    (U R0 : Inox.Semantics.Ty)
    (hkt : Inox.Lowered.ktCheck Tg Ds Ta (.code g0) U = true)
    (hres : resOk D M τ τs ds U R0 = true) : False := by
  cases U
  all_goals first
    | (simp [resOk, wrapTy, tupTyOk, convEq, sbvEq, collRes] at hres; done)
    | (simp [Inox.Lowered.ktCheck, hTg] at hkt; exact nomatch Inox.Lowered.tyEq_eq _ _ _ hkt)

private theorem freeOk_intended {O : Inox.Semantics.Oracle} {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L L0 : Link}
    (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hD : Inox.Bridge.DataOk (Inox.Bridge.dataOf r))
    (hFo : Inox.Bridge.FoData (Inox.Bridge.dataOf r))
    (hSig : Inox.Bridge.SigOk (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r))
    (hsigChk : Inox.Bridge.sigCheck (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r) = true)
    (hlc : linkCheckWith qOk R r L = true)
    (hDisp : intendedDispCheck R L = true)
    (hLc : ∀ p ∈ L.lc, lcCheck R r L p = true)
    (hfnT : L.fnT.isEmpty = true)
    (hOrds : r.fns.ords = [])
    (hDispRet : dispFreeRetOk R r L = true)
    (hAppEq : ∀ h, L0.appTy R h = L.appTy R h)
    (hResEq : ∀ h, L0.resCode h = L.resCode h)
    (hRefEq : L0.refinements R = L.refinements R)
    (hFreeEq : freeBodies R r L0 = freeBodies R r L)
    (hHs : linkHs R r L0 = linkHs R r L)
    (hμEq : L0.μ = L.μ) (hτEq : L0.τ = L.τ) (hτsEq : L0.τs = L.τs)
    (hedEq : L0.elemData R = L.elemData R) :
    let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
    Inox.Bridge.FreeOk (linkIntendedGraph O R L) O (linkProgram R r L0)
      (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r) (Inox.Bridge.freeSigs r) := by
  intro _
  let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
  have hp := linkCheckWith_parts hlc
  have hProg : linkProgram R r L0 =
      Inox.Bridge.programWithR (Inox.Bridge.dataOf r) (L.refinements R) r.equations
        (Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L)) .NoFunctionEquality := by
    simp only [linkProgram, hRefEq, hFreeEq]
  rw [hProg]
  refine Inox.Bridge.freeOk_of_bodiesApp (L.refinements R) hD hFo hsigChk
    ⟨by simp [freeBodies], ?_⟩ ?_ ?_ (Inox.Bridge.freeSigs_ord hOrds)
  · intro p hmem ha hf
    exact apps_graphTy_of_mem hO hTW hD hFo hSig hlc hDisp hLc hfnT hDispRet hHs p hmem ha hf
  · intro s hs ha
    obtain ⟨b, hzb⟩ := freeBodies_zip_mem (R := R) (r := r) (L := L) hs
    have hchk := hp.free (s, b) hzb
    simp only [ha, ↓reduceIte] at hchk
    have hfail : s.fail = false := by
      cases hf0 : s.fail with
      | false => rfl
      | true =>
        simp only [hf0, ↓reduceIte, failSigOk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
        simp [ha] at hchk
    simp only [hfail, Bool.false_eq_true, ↓reduceIte, appSigOk, Bool.and_eq_true] at hchk
    obtain ⟨_, hSD, hmatch⟩ := hchk
    cases hps : s.params.map Prod.snd with
    | nil => simp [hps] at hmatch
    | cons T0 As' =>
      cases T0 with
      | FunctionType As B =>
        simp only [hps, Bool.and_eq_true] at hmatch
        have hAs : As = As' := Inox.Lowered.tysEqB_eq hmatch.1.1
        subst hAs
        have hB : B = s.ret := Inox.Lowered.tyEq_eq _ _ _ hmatch.1.2
        subst hB
        have hAsOk : ∀ A ∈ As, plainQField (plainDatas (Inox.Bridge.dataOf r)) A = true ∨
            ∃ Ts0 U0, A = .FunctionType Ts0 U0 := by
          intro A hA
          have h1 := List.all_eq_true.mp hmatch.2 A hA
          simp only [Bool.or_eq_true] at h1
          rcases h1 with h1 | h1
          · exact .inl h1
          · right; cases A <;> simp at h1; exact ⟨_, _, rfl⟩
        refine appSig_mk (Hs := linkHs R r L0) hO (by unfold Inox.Bridge.programWithR; rfl) ha
          hps (linkIntendedGraph_none_of_app_fail hlc hLc hfnT hs (.inl ha))
          (Inox.Bridge.noFun_app (L.refinements R) hD hFo (freeBodies R r L) hsigChk hs
            (by simp [ha]) .NoFunctionEquality) ?_ ?_
        · intro h ⟨Ts, U, hApph, hResh⟩
          rw [hAppEq] at hApph
          have hTg : intendedTg R L h = some (.FunctionType Ts U) := by
            simp only [intendedTg, hApph]
          obtain ⟨ks, k, happs⟩ : ∃ ks k, (L.sig R).apps h = some (ks, k) :=
            ⟨Ts.map (paramKind L.τ L.fg (L.cg R)),
              ((L.resCode h).map Inox.Lowered.LK.code).getD (resKind L.τ (L.elemData R) U),
              by simp [Link.sig, hApph, funKinds]⟩
          have hg_eq : linkIntendedGraph O R L h = some (Inox.Lowered.dispG O R.program (L.sig R)
              Inox.Lowered.classCodes
              (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
              (Inox.Lowered.typedDom O R.program (.Env [] []) (intendedTg R L)) h ks k) := by
            simp [linkIntendedGraph, Inox.Lowered.intendedGraph, happs]
          refine ⟨_, hg_eq, fun j vs v hvs hdisp => ?_⟩
          have hAppsNonEmpty : r.fns.apps.isEmpty = false := by
            cases hae : r.fns.apps with
            | nil =>
              exfalso
              have hno := Inox.Bridge.sigsR_app hae s (List.mem_append_right _ hs)
              rw [hno] at ha; cases ha
            | cons _ _ => rfl
          have hnd : noDataApp R L h = true := by
            simp only [dispFreeRetOk, hAppsNonEmpty, Bool.false_or, Bool.and_eq_true] at hDispRet
            rcases linkCheckWith_appTy hp (List.isEmpty_iff.mp hfnT) hApph with
              ⟨x, hfnd, hmemψ, _⟩ | ⟨x, hfnd, hmemψr, _⟩ | ⟨hmemwa, _⟩
            · exact List.all_eq_true.mp hDispRet.2.1.1 (x, h) hmemψ
            · exact List.all_eq_true.mp hDispRet.2.1.2 (x, h) hmemψr
            · exact List.all_eq_true.mp hDispRet.2.2 (h, .FunctionType Ts U) hmemwa
          have hRes' : (L.resCode h = none → resOk (Inox.Bridge.dataOf r) L.μ L.τ L.τs (L.elemData R) U s.ret = true) ∧
              (∀ g0, L.resCode h = some g0 → s.ret = .IntegerType) := by
            rw [← hResEq]
            rw [hμEq, hτEq, hτsEq, hedEq] at hResh
            refine ⟨fun _ => hResh, fun g0 hg0 => ?_⟩
            exfalso
            rw [hResEq] at hg0
            have hrc := hg0
            unfold Link.resCode at hrc
            cases hf2 : L.ψ.find? (·.2 == h) with
            | none => rw [hf2] at hrc; cases hrc
            | some q =>
              rw [hf2] at hrc
              simp only [Option.bind_some] at hrc
              have hmemψr : (q.1, g0) ∈ L.ψr := mem_of_lookup_eq_some hrc
              obtain ⟨_, Ts2, U2, _, hAppg0, -⟩ := rappCheck_spec (hp.ψr (q.1, g0) hmemψr)
              have hTgg0 : intendedTg R L g0 = some (.FunctionType Ts2 U2) := by
                simp only [intendedTg, hAppg0]
              have hk_eq : k = .code g0 := by
                simp [Link.sig, hApph, funKinds, hg0] at happs
                exact happs.2.symm
              have hkt : Inox.Lowered.ktCheck (intendedTg R L) (fun s => (L.sig R).dsorts s = true)
                  (L.sig R).dtargs k U = true := by
                simp only [intendedDispCheck, Inox.Lowered.dispCheck, Inox.Lowered.appsCheck,
                  Bool.and_eq_true] at hDisp
                have hAC := List.all_eq_true.mp hDisp.2 h (intendedTg_mem hTg)
                simp only [happs, hTg, Bool.and_eq_true] at hAC
                exact hAC.2.1
              rw [hk_eq] at hkt
              exact ktCheck_code_not_resOk hTgg0 U s.ret hkt hResh
          obtain ⟨i, rfl, hBt⟩ | ⟨b0, rfl, hBt⟩ :=
            dispG_hasV_of_noDataApp (s := { s with name := h }) hO hTW hDisp happs hTg
              hRes' hnd j vs v hdisp
          · rw [hBt]; trivial
          · rw [hBt]; trivial
        · intro h hh g hg j vs vs' hvs hvs' htr
          exact apps_trV_ext hD hlc hDisp hfnT hSD hAppEq hh hAsOk hg j vs vs' hvs hvs' htr
      | _ => simp [hps] at hmatch
  · intro s hs hf
    obtain ⟨b, hzb⟩ := freeBodies_zip_mem (R := R) (r := r) (L := L) hs
    have hchk := hp.free (s, b) hzb
    simp only [hf, ↓reduceIte, failSigOk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hret, ha⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hSD, hmatch⟩ := hchk
    have hsret : s.ret = .BooleanType := by revert hret; cases s.ret <;> simp
    cases hps : s.params.map Prod.snd with
    | nil => simp [hps] at hmatch
    | cons T0 As' =>
      cases T0 with
      | FunctionType As B =>
        simp only [hps, Bool.and_eq_true] at hmatch
        have hAs : As = As' := Inox.Lowered.tysEqB_eq hmatch.1
        subst hAs
        have hAsOk : ∀ A ∈ As, plainQField (plainDatas (Inox.Bridge.dataOf r)) A = true ∨
            ∃ Ts0 U0, A = .FunctionType Ts0 U0 := by
          intro A hA
          have h1 := List.all_eq_true.mp hmatch.2 A hA
          simp only [Bool.or_eq_true] at h1
          rcases h1 with h1 | h1
          · exact .inl h1
          · right; cases A <;> simp at h1; exact ⟨_, _, rfl⟩
        refine failSig_mk (Hs := linkHs R r L0) hsret
          (linkIntendedGraph_none_of_app_fail hlc hLc hfnT hs (.inr hf))
          (Inox.Bridge.noFun_app (L.refinements R) hD hFo (freeBodies R r L) hsigChk hs
            (by simp [hf]) .NoFunctionEquality) ha hps ?_ ?_
        · intro h ⟨Ts, U, hApph, _⟩
          rw [hAppEq] at hApph
          have happs : ∃ ks k, (L.sig R).apps h = some (ks, k) :=
            ⟨Ts.map (paramKind L.τ L.fg (L.cg R)),
              ((L.resCode h).map Inox.Lowered.LK.code).getD (resKind L.τ (L.elemData R) U),
              by simp [Link.sig, hApph, funKinds]⟩
          obtain ⟨ks, k, happs⟩ := happs
          exact ⟨Inox.Lowered.dispG O R.program (L.sig R) Inox.Lowered.classCodes
            (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
            (Inox.Lowered.typedDom O R.program (.Env [] []) (intendedTg R L)) h ks k,
            by simp [linkIntendedGraph, Inox.Lowered.intendedGraph, happs]⟩
        · intro h hh g hg j vs vs' hvs hvs' htr
          exact apps_trV_ext hD hlc hDisp hfnT hSD hAppEq hh hAsOk hg j vs vs' hvs hvs' htr
      | _ => simp [hps] at hmatch

private theorem lookup_interpretation_mem_intended {is : List Inox.Semantics.Interpretation}
    {f : Inox.Semantics.Id} {ps0 : List Inox.Semantics.Id} {b0 : Inox.Semantics.Expr}
    (hmem : Inox.Semantics.Interpretation.Interpretation f [] ps0 b0 ∈ is) :
    ∃ ps1 b1, Inox.Semantics.lookup_interpretation is f [] =
      .Ok (.Interpretation f [] ps1 b1) ∧
      Inox.Semantics.Interpretation.Interpretation f [] ps1 b1 ∈ is := by
  induction is with
  | nil => cases hmem
  | cons it rest ih =>
    cases it with
    | Interpretation g us ps1 b1 =>
      simp only [Inox.Semantics.lookup_interpretation]
      split
      · next h =>
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨ps1, b1, rfl, List.mem_cons_self⟩
      · next h =>
        rcases List.mem_cons.mp hmem with heq | hmem'
        · cases heq; exact absurd ⟨rfl, rfl⟩ h
        · obtain ⟨ps2, b2, hlkp, hm⟩ := ih hmem'
          exact ⟨ps2, b2, hlkp, List.mem_cons_of_mem _ hm⟩

private theorem same_int_eq {v : Inox.Semantics.Value} {m : ℤ}
    (h : Inox.Classes.Same v (.IntV m)) : v = .IntV m := by
  have aux : ∀ a b, Inox.Classes.Same a b →
      (∀ m, a = .IntV m → b = .IntV m) ∧ (∀ m, b = .IntV m → a = .IntV m) := by
    intro a b h
    induction h with
    | @step x y hev =>
      refine ⟨?_, ?_⟩
      · exact Inox.Equivalent.eqv_elim (motive := fun u w => ∀ m, u = .IntV m → w = .IntV m) x y hev
          (fun _ _ _ h => h) (fun _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
      · exact Inox.Equivalent.eqv_elim (motive := fun u w => ∀ m, w = .IntV m → u = .IntV m) x y hev
          (fun _ _ _ h => h) (fun _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih1 ih2 =>
      exact ⟨fun m hm => ih2.1 m (ih1.1 m hm), fun m hm => ih1.2 m (ih2.2 m hm)⟩
  exact (aux v (.IntV m) h).2 m rfl

private theorem same_bool_eq {v : Inox.Semantics.Value} {m : Bool}
    (h : Inox.Classes.Same v (.BoolV m)) : v = .BoolV m := by
  have aux : ∀ a b, Inox.Classes.Same a b →
      (∀ m, a = .BoolV m → b = .BoolV m) ∧ (∀ m, b = .BoolV m → a = .BoolV m) := by
    intro a b h
    induction h with
    | @step x y hev =>
      refine ⟨?_, ?_⟩
      · exact Inox.Equivalent.eqv_elim (motive := fun u w => ∀ m, u = .BoolV m → w = .BoolV m) x y hev
          (fun _ _ _ h => h) (fun _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
      · exact Inox.Equivalent.eqv_elim (motive := fun u w => ∀ m, w = .BoolV m → u = .BoolV m) x y hev
          (fun _ _ _ h => h) (fun _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih1 ih2 =>
      exact ⟨fun m hm => ih2.1 m (ih1.1 m hm), fun m hm => ih1.2 m (ih2.2 m hm)⟩
  exact (aux v (.BoolV m) h).2 m rfl

private theorem bind_all_lookup_zip :
    ∀ {xs : List Inox.Semantics.Id} {vs : List Inox.Semantics.Value} {bs : List Inox.Semantics.Binding},
      Inox.Semantics.bind_all xs vs = .Ok bs →
      ∀ x w, Inox.Semantics.lookup_var bs x = .Ok w →
        (xs.zip vs).lookup x = some w ∧ x ∈ xs ∧ w ∈ vs
  | [], [], bs, hb, x, w, hl => by
    simp [Inox.Semantics.bind_all] at hb; subst hb
    simp [Inox.Semantics.lookup_var] at hl
  | [], _ :: _, _, hb, _, _, _ | _ :: _, [], _, hb, _, _, _ => by
    simp [Inox.Semantics.bind_all] at hb
  | a :: xs, v :: vs, bs, hb, x, w, hl => by
    simp only [Inox.Semantics.bind_all] at hb
    cases hsub : Inox.Semantics.bind_all xs vs with
    | Stuck => rw [hsub] at hb; cases hb
    | OutOfFuel => rw [hsub] at hb; cases hb
    | Ok bs0 =>
      rw [hsub] at hb; cases hb
      rw [Inox.Semantics.lookup_var] at hl
      split at hl
      · next hxa =>
        subst hxa; cases hl
        refine ⟨by simp, List.mem_cons_self, List.mem_cons_self⟩
      · next hxa =>
        obtain ⟨hlkp, hxmem, hwmem⟩ := bind_all_lookup_zip hsub x w hl
        refine ⟨?_, List.mem_cons_of_mem _ hxmem, List.mem_cons_of_mem _ hwmem⟩
        simp [List.lookup_cons, show (x == a) = false from by simpa using hxa, hlkp]

private theorem param_ids_length : ∀ (ps : List Inox.Semantics.Param),
    (Inox.Semantics.param_ids ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [Inox.Semantics.param_ids, param_ids_length ps]

private theorem rrOk_intended {O : Inox.Semantics.Oracle} {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L L0 : Link}
    (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hIT : InputRead.InterpsTyped O R)
    (hlc : linkCheckWith qOk R r L = true)
    (hDisp : intendedDispCheck R L = true)
    (hLc : ∀ p ∈ L.lc, lcCheck R r L p = true)
    (hfnT : L.fnT.isEmpty = true)
    (_hAppEq : ∀ h, L0.appTy R h = L.appTy R h)
    (hRefEq : L0.resultRefs R r = L.resultRefs R r) :
    let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
    Inox.Bridge.RrOk (linkIntendedGraph O R L) O (linkProgram R r L0)
      (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r) (resultRefsOf R r L0) := by
  intro _
  let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
  have hp := linkCheckWith_parts hlc
  have hFnE : L.fnT = [] := List.isEmpty_iff.mp hfnT
  intro e he
  rw [resultRefsOf, hRefEq] at he
  simp only [Link.resultRefs, List.mem_filterMap] at he
  obtain ⟨⟨f, c⟩, hfc, he⟩ := he
  simp only [Option.isNone_iff_eq_none] at he
  split at he
  · next hθ =>
    cases hg0 : List.lookup f L.ψ with
    | none => rw [hg0] at he; cases he
    | some g =>
      rw [hg0] at he
      simp only [Option.bind_some] at he
      unfold unintRef at he
      split at he
      · next _ ps y B p hUT =>
        split at he <;> [cases he; cases he]
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        obtain ⟨⟨⟨⟨⟨⟨hpi, hB⟩, hpshape⟩, hyNotIn⟩, hCodeNotIn⟩, hCodeNeY⟩, hgs⟩ := hcond
        have hBc : B = .IntegerType ∨ B = .BooleanType := by
          cases B <;> first | exact .inl rfl | exact .inr rfl | simp [intOrBool] at hB
        have hBb : baseTy B = B := by rcases hBc with rfl | rfl <;> rfl
        have hBf : isFunArrow B = false := by rcases hBc with rfl | rfl <;> rfl
        have hfgψ : (f, g) ∈ L.ψ := mem_of_lookup_eq_some hg0
        have happChk := hp.ψ (f, g) hfgψ
        simp only [appCheckL, hFnE, List.lookup_nil, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte] at happChk
        obtain ⟨Ts, U, hxTy, hAppg, -⟩ := appCheck_spec happChk
        have hTg : intendedTg R L g = some (.FunctionType Ts U) := by
          simp only [intendedTg, hAppg]
        have hmem_g : g ∈ intendedGs R L := intendedTg_mem hTg
        obtain ⟨ks, k, happs⟩ : ∃ ks k, (L.sig R).apps g = some (ks, k) ∧
            ks = Ts.map (paramKind L.τ L.fg (L.cg R)) ∧
            k = ((L.resCode g).map Inox.Lowered.LK.code).getD (resKind L.τ (L.elemData R) U) :=
          ⟨_, _, by simp [Link.sig, hAppg, funKinds], rfl, rfl⟩
        have hkt : Inox.Lowered.ktCheck (intendedTg R L) (fun s => (L.sig R).dsorts s = true)
            (L.sig R).dtargs k U = true := by
          simp only [intendedDispCheck, Inox.Lowered.dispCheck, Inox.Lowered.appsCheck,
            Bool.and_eq_true] at hDisp
          have hAC := List.all_eq_true.mp hDisp.2 g hmem_g
          simp only [happs.1, hTg, Bool.and_eq_true] at hAC
          exact hAC.2.1
        have hgg : linkIntendedGraph O R L g = some (Inox.Lowered.dispG O R.program (L.sig R)
            Inox.Lowered.classCodes
            (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
            (Inox.Lowered.typedDom O R.program (.Env [] []) (intendedTg R L)) g ks k) := by
          simp [linkIntendedGraph, Inox.Lowered.intendedGraph, happs.1]
        have hgc : linkIntendedGraph O R L c = some fun _ =>
            .Ok (.IntV (Inox.Classes.classCode (interpAt R f ((L.θs.lookup f).getD [])))) :=
          linkIntendedGraph_unint O hlc hfnT hLc hfc
        rw [hθ] at hgc
        simp only [Option.getD_none] at hgc
        intro s hs hsn n vs v hvs hfcall hlen
        have hs_pars : ∀ pr ∈ s.params, pr.2 = .IntegerType := by
          have h1 := List.all_eq_true.mp hgs s hs
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hsn, not_true_eq_false, false_or,
            List.all_eq_true] at h1
          intro pr hpr
          have h2 := h1 pr hpr
          revert h2; cases pr.2 <;> simp
        have hvs_ints : ∀ w' ∈ vs, ∃ i, w' = .IntV i := by
          have hall : ∀ (Ts : List Inox.Semantics.Ty) (ws : List Inox.Semantics.Value)
              (prs : List (Inox.Semantics.Id × Inox.Semantics.Ty)),
              Ts = prs.map Prod.snd →
              List.Forall₂ (Inox.Bridge.HasV (Inox.Bridge.dataOf r)) ws Ts →
              (∀ pr ∈ prs, pr.2 = .IntegerType) → ∀ w' ∈ ws, ∃ i, w' = .IntV i := by
            intro Ts ws prs hTs hfw hpr
            induction hfw generalizing prs with
            | nil => intro _ hm; cases hm
            | @cons w0 T0 ws0 Ts0 hw0 _ ih =>
              cases prs with
              | nil => simp at hTs
              | cons pr0 prs0 =>
                simp only [List.map_cons, List.cons.injEq] at hTs
                rcases hTs with ⟨rfl, hTs'⟩
                intro w' hw'
                rcases List.mem_cons.mp hw' with rfl | hw'
                · have hpt := hpr pr0 List.mem_cons_self
                  rw [hpt] at hw0
                  cases w' <;> simp [Inox.Bridge.HasV] at hw0
                  exact ⟨_, rfl⟩
                · exact ih prs0 hTs' (fun pr h => hpr pr (List.mem_cons_of_mem _ h)) w' hw'
          exact hall _ vs s.params rfl hvs hs_pars
        have hlen_pi : (Inox.Semantics.param_ids ps).length = ps.length :=
          param_ids_length ps
        have hvs_cons : ∃ j vs', vs = .IntV j :: vs' ∧ vs'.length = ps.length ∧
            ∀ w' ∈ vs', ∃ i, w' = .IntV i := by
          cases vs with
          | nil => simp at hlen
          | cons v0 vs' =>
            obtain ⟨j, rfl⟩ := hvs_ints v0 List.mem_cons_self
            simp only [List.length_cons, hlen_pi, Nat.add_right_cancel_iff] at hlen
            exact ⟨j, vs', rfl, hlen, fun w' hw' => hvs_ints w' (List.mem_cons_of_mem _ hw')⟩
        obtain ⟨j, vs', rfl, hlen', hvs'_ints⟩ := hvs_cons
        refine ⟨⟨1, .IntV (Inox.Classes.classCode (interpAt R f [])), ?_⟩, ?_⟩
        · exact Inox.Bridge.fcall_graph (O := O) (P := linkProgram R r L0) hgc (by omega) [] [] []
        · intro m w hfc_c w' hlu htr
          have hw_eq : w = .IntV (Inox.Classes.classCode (interpAt R f [])) := by
            by_cases hm : m ≤ 0
            · rw [Inox.Bridge.fcall_zero hm] at hfc_c; cases hfc_c
            · rw [Inox.Bridge.fcall_graph hgc hm] at hfc_c; cases hfc_c; rfl
          subst hw_eq
          have hw'_eq : w' = .IntV j := by
            simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hlu
            exact hlu.symm
          subst hw'_eq
          have hj_eq : j = Inox.Classes.classCode (interpAt R f []) := by
            simp only [Inox.Bridge.trV, Smtm.SmtValue.Numeral.injEq] at htr
            exact htr
          subst hj_eq
          have hdn : ¬ n ≤ 0 := fun hn => by rw [Inox.Bridge.fcall_zero hn] at hfcall; cases hfcall
          rw [Inox.Bridge.fcall_graph hgg hdn] at hfcall
          simp only [Inox.Lowered.dispG] at hfcall
          split at hfcall
          · rename_i hDEx
            obtain ⟨_, u, xs, fuel, r_out, hCj, hBu, _, hHas, _, hVKs, hfap, hVK⟩ :=
              hDEx.choose_spec
            have hveq : v = hDEx.choose := by cases hfcall; rfl
            rw [hveq]
            obtain ⟨⟨f', tps0, T0, hfnd, htps0, _⟩, hnoVar, -⟩ := (unintsCheck_spec hp.υ).2 f c hfc
            have htps_nil : tps0 = [] := htps0 hθ
            subst tps0
            have hfeq : f' = f := by simpa using List.find?_some hfnd
            subst f'
            have hT0 : T0 = .PiType ps (.RefinementType y B p) := by
              have := hUT
              simp only [InputRead.unintTy, hfnd, Option.map_some, Option.getD_some] at this
              exact this
            subst T0
            have hmem_ut : (f, [], .PiType ps (.RefinementType y B p)) ∈ R.unintTys :=
              List.mem_of_find?_eq_some hfnd
            have hps_int : ∀ T ∈ Inox.Semantics.param_types ps, T = .IntegerType := by
              intro T hT
              have := List.all_eq_true.mp hpi T hT
              cases T <;> simp at this; rfl
            have hxTy_eq : Ts = Inox.Semantics.param_types ps ∧ U = B := by
              have hfv : R.fvTy f = some (plainTy (.PiType ps (.RefinementType y B p))) := by
                simp [InputRead.fvTy, hnoVar, hfnd]
              have hxf : L.xTy R f = some (plainTy (.PiType ps (.RefinementType y B p))) := by
                simp [Link.xTy, hfv]
              rw [hxf] at hxTy
              simp only [plainTy, baseTy, hBb, hBf, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq, Inox.Semantics.Ty.FunctionType.injEq] at hxTy
              have hbase_all : ∀ ps0 : List Inox.Semantics.Param,
                  (∀ T ∈ Inox.Semantics.param_types ps0, T = .IntegerType) →
                  List.map baseTy (Inox.Semantics.param_types ps0) = Inox.Semantics.param_types ps0 := by
                intro ps0 hpi0
                induction ps0 with
                | nil => rfl
                | cons pr prs ih =>
                  cases pr with | Param _ T =>
                  have hT : T = .IntegerType := hpi0 T (by simp [Inox.Semantics.param_types])
                  subst hT
                  simp only [Inox.Semantics.param_types, List.map_cons, baseTy, List.cons.injEq,
                    true_and]
                  exact ih fun T' hT' => hpi0 T' (by simp [Inox.Semantics.param_types, hT'])
              rw [hbase_all ps hps_int] at hxTy
              exact ⟨hxTy.1.symm, hxTy.2.symm⟩
            obtain ⟨rfl, hUB⟩ := hxTy_eq
            subst U
            have hks_int : ks = List.replicate ps.length .int := by
              rw [happs.2.1]
              have hks_all : ∀ ps0 : List Inox.Semantics.Param,
                  (∀ T ∈ Inox.Semantics.param_types ps0, T = .IntegerType) →
                  List.map (paramKind L.τ L.fg (L.cg R)) (Inox.Semantics.param_types ps0) =
                    List.replicate ps0.length .int := by
                intro ps0 hpi0
                induction ps0 with
                | nil => rfl
                | cons pr prs ih =>
                  cases pr with | Param _ T =>
                  have hT : T = .IntegerType := hpi0 T (by simp [Inox.Semantics.param_types])
                  subst hT
                  simp only [Inox.Semantics.param_types, List.map_cons, List.length_cons,
                    List.replicate_succ, List.cons.injEq]
                  exact ⟨by simp [paramKind, paramKind0, wrapTy, fieldKindOfTy],
                    ih fun T' hT' => hpi0 T' (by simp [Inox.Semantics.param_types, hT'])⟩
              exact hks_all ps hps_int
            have hxs_eq : xs = vs' := by
              have hk_elem : ∀ x y0, Inox.Lowered.Has (L.sig R).kinds
                  (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) .int x →
                  Inox.Lowered.VK (L.sig R).ctors Inox.Lowered.classCodes .int x y0 → x = y0 := by
                intro x y0 hx hy0
                cases hx with
                | int i =>
                  cases hy0 with
                  | prim _ => rfl
              have hall_int : ∀ (n : ℕ) (xs0 vs0 : List Inox.Semantics.Value),
                  Inox.Lowered.Has (L.sig R).kinds
                    (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
                    (.tuple (List.replicate n .int)) (.TupleV xs0) →
                  Inox.Lowered.VKs (L.sig R).ctors Inox.Lowered.classCodes
                    (List.replicate n .int) xs0 vs0 →
                  xs0 = vs0 := by
                intro n0
                induction n0 with
                | zero =>
                  intro xs0 vs0 hH hV
                  cases xs0 <;> cases vs0 <;> simp [Inox.Lowered.VKs] at hV
                  rfl
                | succ n0 ih =>
                  intro xs0 vs0 hH hV
                  cases xs0 with
                  | nil => cases hH
                  | cons x0 xs0 =>
                    cases vs0 with
                    | nil => simp [Inox.Lowered.VKs] at hV
                    | cons v0 vs0 =>
                      cases hH with
                      | tupleCons hx0 hH' =>
                        simp only [List.replicate_succ, Inox.Lowered.VKs] at hV
                        rw [hk_elem x0 v0 hx0 hV.1, ih xs0 vs0 hH' hV.2]
              rw [hks_int] at hHas hVKs
              exact hall_int ps.length xs vs' hHas hVKs
            subst xs
            have hk_int : k = kindOfTy B := by
              have hresNone : L.resCode g = none := by
                cases hrc : L.resCode g with
                | none => rfl
                | some g1 =>
                  exfalso
                  have hrc' := hrc
                  unfold Link.resCode at hrc'
                  cases hfind : L.ψ.find? (·.2 == g) with
                  | none => rw [hfind] at hrc'; cases hrc'
                  | some q =>
                    rw [hfind] at hrc'
                    have hqψr : (q.1, g1) ∈ L.ψr := mem_of_lookup_eq_some hrc'
                    obtain ⟨_, _, _, _, hAppg1, -⟩ := rappCheck_spec (hp.ψr (q.1, g1) hqψr)
                    have hk_code : k = .code g1 := by simp [happs.2.2, hrc]
                    rw [hk_code] at hkt
                    rcases hBc with rfl | rfl <;>
                    (simp only [Inox.Lowered.ktCheck, intendedTg, hAppg1] at hkt
                     cases Inox.Lowered.tyEq_eq _ _ _ hkt)
              rcases hBc with rfl | rfl <;> simp [happs.2.2, hresNone, resKind, wrapTy, resKindOfTy, kindOfTy]
            obtain ⟨ps0, b0, hmem_it⟩ := hIT.1 f (.PiType ps (.RefinementType y B p)) hmem_ut
            obtain ⟨ps1, b1, hlkp_it, hmem_it1⟩ := lookup_interpretation_mem_intended hmem_it
            have hiAt : interpAt R f [] =
                interpClosure (.PiType ps (.RefinementType y B p)) ps1 b1 := by
              simp only [interpAt, hlkp_it, List.zip_nil_right, tyAt_nil, hUT]
            have hFT := hIT.2 f [] (.PiType ps (.RefinementType y B p))
              hmem_ut [] ps1 b1 hmem_it1 rfl |>.1
            simp only [List.zip_nil_right, tyAt_nil] at hFT
            rw [← hiAt] at hFT
            have hBcode : Inox.Classes.classCode u =
                Inox.Classes.classCode (interpAt R f []) := by
              simp only [Inox.Lowered.classCodes] at hCj
              split at hCj
              · cases hCj; exact hBu
              · cases hCj
            have hSame : Inox.Classes.Same u (interpAt R f []) :=
              Inox.Classes.classCode_eq_iff.mp hBcode
            have hap_u : Inox.Semantics.apply O R.program true fuel u vs' = .Ok r_out :=
              Inox.Truth.fapply_sound_guarded hO hTW hfap
            have hSameR : Inox.Classes.SameR (Inox.Semantics.apply O R.program true fuel u vs')
                (Inox.Semantics.apply O R.program true fuel (interpAt R f []) vs') :=
              Inox.Classes.apply_same hRsp fuel hSame (Inox.Classes.Sames.refl vs')
            rw [hap_u] at hSameR
            cases hap_i : Inox.Semantics.apply O R.program true fuel (interpAt R f []) vs' with
            | Stuck | OutOfFuel =>
              have hRR := Inox.Classes.SameR.rr hSameR
              rw [hap_i] at hRR
              simp [Inox.Equivalent.RR] at hRR
            | Ok r1 =>
            have hSame_r : Inox.Classes.Same r_out r1 := by
              simpa [hap_i, Inox.Equivalent.RR] using Inox.Classes.SameR.rr hSameR
            have hArgVs : List.Forall₂ (ArgOf O R) vs' (Inox.Semantics.param_types ps) := by
              have hall_args : ∀ (prs : List Inox.Semantics.Param) (ws : List Inox.Semantics.Value),
                  (∀ T ∈ Inox.Semantics.param_types prs, T = .IntegerType) →
                  ws.length = prs.length →
                  (∀ w' ∈ ws, ∃ i, w' = .IntV i) →
                  List.Forall₂ (ArgOf O R) ws (Inox.Semantics.param_types prs) := by
                intro prs
                induction prs with
                | nil =>
                  intro ws _ hl _
                  cases ws <;> simp_all [Inox.Semantics.param_types]
                | cons pr prs ih =>
                  intro ws hprs hl hws
                  cases ws with
                  | nil => cases hl
                  | cons w0 ws0 =>
                    cases pr with | Param _ T =>
                    have hT : T = .IntegerType := hprs T (by simp [Inox.Semantics.param_types])
                    subst hT
                    obtain ⟨i0, rfl⟩ := hws w0 List.mem_cons_self
                    refine .cons ⟨.int i0, fun h => by cases h⟩
                      (ih ws0 (fun T' hT' => hprs T' (by simp [Inox.Semantics.param_types, hT']))
                        (by simpa using hl) (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')))
              exact hall_args ps vs' hps_int hlen' hvs'_ints
            have hpht : O.params_have_types R.program (.Env [] []) vs' ps = true := by
              have hall : ∀ (E : Inox.Semantics.Env) (ws : List Inox.Semantics.Value)
                  (prs : List Inox.Semantics.Param),
                  (∀ w' ∈ ws, ∃ i, w' = .IntV i) →
                  (∀ T ∈ Inox.Semantics.param_types prs, T = .IntegerType) →
                  ws.length = prs.length →
                  O.params_have_types R.program E ws prs = true := by
                intro E ws prs
                induction prs generalizing E ws with
                | nil =>
                  intro _ _ hl
                  cases ws with
                  | nil => exact Inox.Semantics.Oracle.TypingWF.params_up hTW hO rfl
                  | cons _ _ => cases hl
                | cons pr prs ih =>
                  intro hws hprs hl
                  cases ws with
                  | nil => cases hl
                  | cons w0 ws0 =>
                    cases pr with | Param x0 T =>
                    have hT : T = .IntegerType := hprs T (by simp [Inox.Semantics.param_types])
                    subst hT
                    obtain ⟨i0, rfl⟩ := hws w0 List.mem_cons_self
                    exact hTW.params_cons_up hO hO.int_typed
                      (ih _ ws0 (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw'))
                        (fun T' hT' => hprs T' (by simp [Inox.Semantics.param_types, hT']))
                        (by simpa using hl))
              exact hall (.Env [] []) vs' ps hvs'_ints hps_int hlen'
            have hres_r1 := hFT.2.2 vs' hArgVs O.answer hTW.consistentC fuel r1
              (by simpa [Inox.Semantics.apply_with_answer'] using hap_i)
            obtain ⟨hof, hht_r1⟩ := hres_r1
            obtain ⟨bs, hbs, hty_r1⟩ := hht_r1 hpht
            have hr1_s : SortV (isBoolTy B) r1 := by
              rcases hBc with rfl | rfl <;> simp only [baseTy] at hof <;> cases r1 <;>
                first | exact ⟨_, rfl⟩ | cases hof
            have hrout : r_out = r1 := by
              rcases hBc with rfl | rfl
              · obtain ⟨m0, rfl⟩ := hr1_s; exact same_int_eq hSame_r
              · obtain ⟨m0, rfl⟩ := hr1_s; exact same_bool_eq hSame_r
            have hveq_r1 : hDEx.choose = r1 := by
              generalize hw : hDEx.choose = w_ch at hVK
              subst k
              subst hrout
              rcases hBc with rfl | rfl
              · obtain ⟨m0, rfl⟩ := hr1_s; cases hVK; rfl
              · obtain ⟨m0, rfl⟩ := hr1_s; cases hVK; rfl
            rw [hveq_r1]
            obtain ⟨hw_hrh, hrh⟩ := (refHolds_of_has_type hO hTW _ hty_r1).1
            rw [(hTW.so hO).holds _ _ _ hw_hrh] at hrh
            simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
            obtain ⟨fuel_p, w_p, hev_p, hw_p⟩ := hrh
            have hbs_nil : Inox.Semantics.append_env bs [] = bs := by
              have haux : ∀ (l : List Inox.Semantics.Binding),
                  Inox.Semantics.append_env l [] = l := by
                intro l
                induction l with
                | nil => rfl
                | cons _ _ ih => simp [Inox.Semantics.append_env, ih]
              exact haux bs
            rw [hbs_nil] at hev_p
            refine qSort_holds (env := Inox.Semantics.env_bind (.Env [] bs) y r1)
              (ρ := ("$code" :: Inox.Semantics.param_ids ps).zip
                (.IntV (Inox.Classes.classCode (interpAt R f [])) :: vs') ++ [(y, r1)])
              hO ?_ hpshape hev_p hw_p
            intro x0 s0 hs0
            simp only [uSorts] at hs0
            split at hs0
            · next hxy =>
              subst hxy
              simp only [Option.some.injEq] at hs0
              subst hs0
              refine ⟨r1, ?_, hr1_s, ?_⟩
              · have hnotmem : x0 ∉ "$code" :: Inox.Semantics.param_ids ps := by
                  simp [hCodeNeY.symm, hyNotIn]
                have hnone : ((("$code" :: Inox.Semantics.param_ids ps).zip
                    (.IntV (Inox.Classes.classCode (interpAt R f [])) :: vs')).lookup x0) = none := by
                  rw [List.lookup_eq_none_iff]
                  intro p0 hp0
                  have hm1 : p0.1 ∈ "$code" :: Inox.Semantics.param_ids ps := (List.of_mem_zip hp0).1
                  exact bne_iff_ne.mpr fun heq => hnotmem (heq ▸ hm1)
                simp only [List.lookup_append, hnone, Option.none_or, List.lookup_cons,
                  beq_self_eq_true]
              · simp [Inox.Semantics.env_bind, Inox.Semantics.env_vars, Inox.Semantics.lookup_var]
            · next hxy =>
              split at hs0
              · next hxp =>
                simp only [Option.some.injEq] at hs0
                subst hs0
                obtain ⟨w0, hlu0⟩ := bind_all_mem hbs hxp
                obtain ⟨hlkp_bs, hx0mem, hw0mem⟩ := bind_all_lookup_zip hbs x0 w0 hlu0
                have hxne : x0 ≠ "$code" := fun h => hCodeNotIn (h ▸ hx0mem)
                refine ⟨w0, ?_, hvs'_ints w0 hw0mem, ?_⟩
                · simp only [List.zip_cons_cons, List.lookup_append, List.lookup_cons,
                    show (x0 == "$code") = false from by simpa using hxne, hlkp_bs, Option.some_or]
                · simp only [Inox.Semantics.env_bind, Inox.Semantics.env_vars,
                    Inox.Semantics.lookup_var]
                  simpa [hxy] using hlu0
              · cases hs0
          · cases hfcall
      · cases he
  · cases he

private theorem raOk_intended {G : Inox.Semantics.Graph} {O : Inox.Semantics.Oracle}
    {R : InputRead} {r : Inox.TermSteps} {L0 : Link}
    (hRa : (appRefsOf R r L0).isEmpty = true) :
    let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
    Inox.Bridge.RaOk G O (linkProgram R r L0) (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      env (appRefsOf R r L0) := by
  let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
  rw [List.isEmpty_iff.mp hRa]
  exact Inox.Bridge.raOk_nil _ _ _ _ _ _

private theorem intendedPlain_domHyps {O : Inox.Semantics.Oracle} (hO : O.Sound)
    {R : InputRead} {L : Link} (h : intendedDispPlainCheck R L = true) :
    IntendedDomHyps O R L := by
  unfold intendedDispPlainCheck Inox.Lowered.dispPlainCheck at h
  simp only [Bool.and_eq_true] at h
  intro g ks k hg vs hvs
  obtain ⟨As, U, hT, hktas⟩ :=
    Inox.Lowered.appsPlainCheck_sound (fun _ _ _ => sig_apps_mem) h.2 g ks k hg
  exact ⟨As, U, hT, hO.det (Inox.Lowered.have_typed hO
    (Inox.Lowered.dataArgsCheck_sound (fun _ _ _ _ => sig_kinds_mem) h.1.2) hktas hvs)⟩

private theorem lm_nil_of_fnT_empty {qOk : Inox.Semantics.Expr → Bool} {R : InputRead}
    {r : Inox.TermSteps} {L : Link}
    (hlink : linkCheckWith qOk R r L = true) (hfn : L.fnT.isEmpty = true) : L.lm = [] := by
  have hL := linkChecks_of hlink
  have hFnE : L.fnT = [] := List.isEmpty_iff.mp hfn
  cases hlm : L.lm with
  | nil => rfl
  | cons p ps =>
    obtain ⟨c, ps0, b0, h0⟩ := p
    have hlf := hL.lm (c, ps0, b0, h0) (by simp [hlm])
    obtain ⟨⟨As, B, hΓ⟩, hpre, hnw, -⟩ := lamFree_spec hlf
    have hm := Inox.Lowered.mem_of_lookup hΓ
    have hγ := List.all_eq_true.mp hL.γt (c, .FunctionType As B) hm
    have hLk : ((c, ps0, b0, h0) :: ps).lookup c = some (ps0, b0, h0) := by
      simp [List.lookup]
    simp only [hpre, hnw, Link.lamVar, hFnE] at hγ
    rw [hlm, hLk] at hγ
    simp at hγ

private theorem inl_intended {R : InputRead} {L : Link} :
    ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, Inox.Encoded.FunIn f tparams ps b R.program ∧
        ∀ ts, (L.sig R).inlT f = some ts → ts = tparams := by
  intro f ps b h
  simp only [Link.sig] at h
  cases hl : Inox.Semantics.lookup_fun R.funs f with
  | Ok d =>
    cases d with
    | FunDef f0 tps ps0 _ _ b0 =>
      simp only [hl] at h
      split at h
      · next heq =>
        cases h
        subst heq
        refine ⟨tps, ⟨_, _, by simpa [InputRead.program] using hl⟩,
          fun ts hts => ?_⟩
        simp only [Link.sig, hl, ite_true, Option.some.injEq] at hts
        exact hts.symm
      · cases h
  | Stuck => simp [hl] at h
  | OutOfFuel => simp [hl] at h

private theorem urefs_intended {O : Inox.Semantics.Oracle} (hO : O.Sound)
    {R : InputRead} (hTW : O.TypingWF R.program) {r : Inox.TermSteps} {L : Link}
    (hIT : InputRead.InterpsTyped O R) (hHeld : heldOk R.funs R.sorts = true)
    (hυ : unintsCheck R r L = true) (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hUr : L.ur = [] ∨ L.ur = L.refsOf R) (hFun : IntendedFunHyps O R L) :
    ∀ f xs y pred, (L.sig R).urefs.lookup f = some (xs, y, pred) → ∀ c g ks k,
      (L.sig R).unints f = some (c, g) → (L.sig R).apps g = some (ks, k) → ∀ fuel vs v,
      Inox.Lowered.Has (L.sig R).kinds
        (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) (.tuple ks) (.TupleV vs) →
      Inox.Lowered.unintEval O R.program fuel f vs = .Ok v →
        ∃ fuel0 bs, Inox.Semantics.bind_all xs vs = .Ok bs ∧
          feval Inox.Semantics.noGraph O R.program fuel0
            (.Env [] (.Binding y v :: bs)) pred = .Ok (.BoolV true) ∧
          ∀ t, (L.sig R).rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
            ∃ gt, linkIntendedGraph O R L t = some gt ∧ gt [v] = .Ok (.BoolV true) := by
  intro f xs y pred hr c g ks k hu hg fuel vs v hHas hv
  rcases hUr with h0 | hrr
  · simp [Link.sig, h0] at hr
  · rw [Link.sig, hrr] at hr
    obtain ⟨fuel0, bs, hbs, hp, -⟩ := Inox.Joined.ref_holds hO hTW (refsHeld_of_heldOk hHeld)
      hIT hυ hψ f xs y pred hr c g ks k hu hg fuel vs v hHas hv
    exact ⟨fuel0, bs, hbs, hp, hFun.unints_rtyp f c g hu fuel vs v hv⟩

private theorem invLow_intended {O : Inox.Semantics.Oracle} (hO : O.Sound)
    (hRsp : O.Respects) {qOk : Inox.Semantics.Expr → Bool} {R : InputRead}
    (hTW : O.TypingWF R.program) (hIT : InputRead.InterpsTyped O R)
    {r : Inox.TermSteps} {L0 L : Link}
    (hD : Inox.Bridge.DataOk (Inox.Bridge.dataOf r))
    (hFo : Inox.Bridge.FoData (Inox.Bridge.dataOf r))
    (hsigChk : Inox.Bridge.sigCheck (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r) = true)
    (hlink : linkCheckWith qOk R r L = true)
    (hDisp : intendedDispCheck R L = true)
    (hLamsC : intendedLamsCCheck R L = true)
    (hfnT : fnTCheck R r L = true)
    (hfn : L.fnT.isEmpty = true)
    (hDom : IntendedDomHyps O R L ∨ intendedDispPlainCheck R L = true)
    (hFun : IntendedFunHyps O R L)
    (hUr : L.ur = [] ∨ L.ur = L.refsOf R)
    (hRC : Inox.Joined.RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (Inox.Bridge.dataOf r)
      (L.refinements R) (invLowFn R r L0) L.μ)
    (hEq : ∀ e ∈ Inox.Bridge.funEqs r,
      Inox.Bridge.EqBody (linkIntendedGraph O R L) (linkProgram R r L0)
        (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r) e)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (_hRefEq : L0.refinements R = L.refinements R)
    (_hFreeEq : freeBodies R r L0 = freeBodies R r L)
    (hInvEq : invLowFn R r L0 = invLowFn R r L) :
    Inox.Joined.InvLow Inox.Classes.classCodeT O R.program (linkProgram R r L0)
      (L.sig R).ctors (invLowFn R r L0) := by
  have hLink := linkChecks_of hlink
  have hlc : ∀ p ∈ L.lc, lcCheck R r L p = true := by
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at hfnT
    exact hfnT.1.1.2
  have hDom' : IntendedDomHyps O R L := by
    rcases hDom with hdom | hpl
    · exact hdom
    · exact intendedPlain_domHyps hO hpl
  have hF := funs_intended hlink
  have hC := ctors_intended hlink
  have hGf : ∀ f g ks k, (L.sig R).funs f = some (g, ks, k) → linkIntendedGraph O R L g = none :=
    fun f g ks k hf =>
      have hnone := linkIntendedGraph_fun_none hlink hfn hlc f g ks k hf
      Inox.Lowered.intendedGraph_eq_none hnone.1 hnone.2.1 hnone.2.2
  have hApp := hApp_intended hO hRsp hTW hDisp (.inl hDom')
  have hLam : ∀ c ps b h n caps, (L.sig R).lams c = some (ps, b, h, n, caps) → ∀ env,
      Inox.Semantics.env_types env = [] → Inox.Semantics.capture env (.Lambda ps b) = env →
      (∀ p ∈ caps, ∃ w fuel, fcall (linkIntendedGraph O R L) O
          (linkProgram R r L0) fuel p.2 [] [] [] = .Ok w ∧
        Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p.1 = .Ok w ∧
          ∃ i, w = .IntV i) ((L.sig R).lamArgs c) vs →
        Inox.Lowered.Has (L.sig R).kinds
            (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
            (.fn h n) (.ClosureV ps b env) ∧
          ∃ j B ps', Inox.Lowered.classCodes j = some B ∧ B (.ClosureV ps b env) ∧
            (Inox.Semantics.param_ids ps').Nodup ∧ (Inox.Semantics.param_ids ps').length = n ∧
            ∃ gc, linkIntendedGraph O R L c = some gc ∧ gc vs = .Ok (Inox.Lowered.mkClo h ps' j) :=
    fun c ps b h n caps hl => hFun.lams_eval (linkProgram R r L0) c ps b h n caps hl
  have hLamC := hLamC_intended hO hDisp hLamsC hFun
  have hRef := urefs_intended hO hTW hIT hLink.held hLink.unints hLink.ψ hUr hFun
  have hMerge := mapsOk_intended hO hTW hlink hfnT hfn hLink hLp0
  have hBase : (L.sig R).urefs ≠ [] → Inox.Lowered.BaseSound (linkIntendedGraph O R L) O R.program
      (linkProgram R r L0) Inox.Lowered.classCodes
      (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) (L.sig R) :=
    fun _ => baseSound_intended hO hRsp hTW hlink hDisp hLamsC hfnT hfn (.inl hDom') hFun hLp0
  have hNT := noTP_intended hfnT
  have hInv : Inox.Joined.InvLow Inox.Classes.classCodeT O R.program (linkProgram R r L)
      (L.sig R).ctors (invLowFn R r L) := by
    have hEq' : ∀ e ∈ Inox.Bridge.funEqs r,
        Inox.Bridge.EqBody (linkIntendedGraph O R L) (linkProgram R r L)
          (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r) e := by
      rw [← hLp0]; exact hEq
    have hLam' : ∀ c ps b h n caps, (L.sig R).lams c = some (ps, b, h, n, caps) → ∀ env,
        Inox.Semantics.env_types env = [] → Inox.Semantics.capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall (linkIntendedGraph O R L) O
            (linkProgram R r L) fuel p.2 [] [] [] = .Ok w ∧
          Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p.1 = .Ok w) →
        ∀ vs, List.Forall₂ (fun p w => Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p.1 = .Ok w ∧
            ∃ i, w = .IntV i) ((L.sig R).lamArgs c) vs →
          Inox.Lowered.Has (L.sig R).kinds
              (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
              (.fn h n) (.ClosureV ps b env) ∧
            ∃ j B ps', Inox.Lowered.classCodes j = some B ∧ B (.ClosureV ps b env) ∧
              (Inox.Semantics.param_ids ps').Nodup ∧ (Inox.Semantics.param_ids ps').length = n ∧
              ∃ gc, linkIntendedGraph O R L c = some gc ∧ gc vs = .Ok (Inox.Lowered.mkClo h ps' j) := by
      rw [← hLp0]; exact hLam
    have hMerge' : Inox.Lowered.MapsOk (linkIntendedGraph O R L) O (linkProgram R r L) (L.sig R) := by
      rw [← hLp0]; exact hMerge
    have hBase' : (L.sig R).urefs ≠ [] → Inox.Lowered.BaseSound (linkIntendedGraph O R L) O R.program
        (linkProgram R r L) Inox.Lowered.classCodes
        (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) (L.sig R) := by
      rw [← hLp0]; exact hBase
    have hRC' : Inox.Joined.RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (Inox.Bridge.dataOf r)
        (L.refinements R) (invLowFn R r L) L.μ := by
      rw [← hInvEq]; exact hRC
    exact Inox.Joined.invLow_sound (C := Inox.Lowered.classCodes) (CT := Inox.Lowered.DCodes.all)
      (Cd := Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
      (cd := Inox.Classes.classCodeT) (I := invLowFn R r L) hO hTW
      (invsBool_sound (cs := R.ctors) (is := R.interps)
        (eqs := if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
        (ft := if R.total then .TotalFunctions else .PartialFunctions) hO hLink.invs)
      (invsHeld_of_heldOk hLink.held)
      (by simpa only [linkProgram] using hF)
      (by simpa only [linkProgram] using hC)
      hGf hApp hFun.unints_eval hFun.unintsT_eval hFun.gfuns_eval
      (by simpa only [linkProgram, Inox.Lowered.codesAt_plain (CT := Inox.Lowered.DCodes.all) rfl] using hLam') hLamC inl_intended hRef
      (by simpa only [linkProgram] using hMerge')
      (fun hne => by simpa only [linkProgram] using hBase' hne)
      hNT (fun h => nomatch h) rfl (Inox.Bridge.sigOk_of_check hD hFo hsigChk)
      (by simpa only [linkProgram] using hEq') hLink.dataMap
      hRC' (fun _ => classCodes_hit)
      (fun _ _ _ _ hd hta ht _ => .inr (.noClo (dsorts_noClo hO hTW hd hta ht)))
      (fun _ _ _ hd hta ht => dsorts_has hO hTW hd (by simpa using hta.symm) rfl ht)
  rwa [← hLp0, ← hInvEq] at hInv

private theorem intended_env {O : Inox.Semantics.Oracle} {G : Inox.Semantics.Graph}
    {qOk : Inox.Semantics.Expr → Bool} {R : InputRead} {r : Inox.TermSteps} {L0 L : Link}
    {vs : List Inox.Semantics.Value} {bs bs' : List Inox.Semantics.Binding}
    {g : Inox.Semantics.Id → Inox.Semantics.Value}
    (hlink : linkCheckWith qOk R r L = true)
    (hfn : L.fnT.isEmpty = true)
    (_hLp0 : linkProgram R r L0 = linkProgram R r L)
    (_hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hbs : Inox.Semantics.bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hff : List.Forall₂ (fun v T => FieldFns O R T v) vs (R.vars.map Prod.snd))
    (hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, Inox.Semantics.lookup_var bs x = .Ok v ∧
        ((Inox.Simplified.OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        g y = if isFunTy T then L.fnVal x (Inox.Classes.classCode v)
          else lowerQ R.ctors R.sorts Inox.Classes.classCodeT (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v)
    (hl' : ∀ y ∈ (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r)
        r.query).map Prod.fst, Inox.Semantics.lookup_var bs' y = .Ok (g y))
    (hDH : DataHas Inox.Classes.classCode (L.sig R).kinds (CodeTy O R L) (L.sig R).ctors
      Inox.Lowered.classCodes R.ctors R.sorts (L.elemData R))
    (hpd : ∀ x T, R.vars.lookup x = some T → isFunTy T = false →
      smKind L.τ (L.elemData R) T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true) :
    Inox.Lowered.EnvOk G O (linkProgram R r L0) (L.sig R).ctors Inox.Lowered.classCodes
      (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (.Env [] bs) (.Env [] bs') := by
  have hL := linkChecks_of hlink
  have hFnE : L.fnT = [] := List.isEmpty_iff.mp hfn
  have hρ := hL.ρ
  have hψ := hL.ψ
  have hdm := hL.dataMap
  have hC := hL.ctors
  have hcsh := classCodes_hit
  have hdk : ∀ (s : Inox.Semantics.Id), L.dataKind R s = true →
      L.dataSorts R = [] → False := fun _ h _ => by simp_all [Link.dataKind]
  intro x e k hx
  simp only [Link.ctx] at hx
  split at hx
  · next y T hy hT =>
    have hm := Inox.Lowered.mem_of_lookup hy
    have hρy := hρ (x, y) hm
    simp only [Link.ctx, hy, hT] at hρy
    split at hx
    · next hf =>
      simp only [hf, ite_true] at hρy
      simp only [Option.map_eq_some_iff] at hx
      obtain ⟨g0, hg0, he⟩ := hx
      simp only [hFnE, List.lookup_nil] at he
      cases he
      simp only [hg0, hFnE, List.lookup_nil, ctxVar, Bool.and_eq_true, beq_iff_eq,
        List.any_eq_true] at hρy
      obtain ⟨hpre, ⟨y1, T1⟩, hy0, heq0⟩ := hρy
      simp only at heq0
      subst y1
      obtain ⟨v, hv1, hv2, hgy⟩ := hg x T y hT hpre
      have hv2FE := funTyped_ofE hv2 hf
      have hv2F := hv2FE.1
      have hlv : Inox.Semantics.lookup_var bs' y = .Ok (.IntV (Inox.Classes.classCode v)) := by
        simp only [hl' y (List.mem_map.mpr ⟨_, hy0, rfl⟩), hgy, hf, ite_true, Link.fnVal, hg0,
          hFnE, List.lookup_nil]
      obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ (x, g0) (Inox.Lowered.mem_of_lookup hg0))
      rw [xTy_fv (fvTy_var hT)] at hxT
      cases hxT
      have hcd0 : CodeTy O R L g0 v := ⟨_, hgT, hv2FE⟩
      obtain ⟨-, ⟨ps, b, e, rfl, -⟩, -⟩ := hv2F
      obtain ⟨B, hj, hB⟩ := hcsh (.ClosureV ps b e)
      exact ⟨_, hv1, .code hcd0, .IntV (Inox.Classes.classCode (.ClosureV ps b e)),
        .code (by simpa using hj) hB,
        fun _ _ => by simp only [Inox.Semantics.fevalA, Inox.Semantics.env_vars, hlv]⟩
    · next hf =>
      have hfnf : isFunTy T = false := Bool.eq_false_iff.mpr hf
      simp only [hfnf, Bool.false_eq_true, ite_false] at hρy
      split at hx
      · next k0 hk0 =>
        cases hx
        simp only [hk0, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hρy
        obtain ⟨hpre, ⟨y1, T1⟩, hy0, heq0⟩ := hρy
        simp only at heq0
        subst y1
        obtain ⟨v, hv1, hv2, hgy⟩ := hg x T y hT hpre
        obtain ⟨hh, hvk⟩ := sm_env (cdT := Inox.Classes.classCodeT) (τs := L.τs) (M := L.μ) (CT := Inox.Lowered.DCodes.all) hDH
          (fun _ hd _ hx => .inr (.noClo (elemData_noClo hd hx))) hk0
          (typed_of_sm (hv2.imp_right And.left) (Option.isSome_iff_exists.mpr ⟨_, hk0⟩))
        have hlv : Inox.Semantics.lookup_var bs' y =
            .Ok (lowerQ R.ctors R.sorts Inox.Classes.classCodeT (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v) := by
          simp only [hl' y (List.mem_map.mpr ⟨_, hy0, rfl⟩), hgy, hfnf, Bool.false_eq_true,
            ite_false]
        exact ⟨v, hv1, hh, _, hvk,
          fun _ _ => by simp only [Inox.Semantics.fevalA, Inox.Semantics.env_vars, hlv]⟩
      · next hk0 =>
        split at hx
        · next c0 hc0 =>
          cases hx
          simp only [hk0, hc0, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hρy
          obtain ⟨hpre, ⟨y1, T1⟩, hy0, heq0⟩ := hρy
          simp only at heq0
          subst y1
          obtain ⟨v, hv1, hv2, hgy⟩ := hg x T y hT hpre
          obtain ⟨a, ha, rfl⟩ : ∃ a, L.τ.lookup a = some c0 ∧ T = .TypeParameter a := by
            revert hc0; cases T <;> simp [wrapTy]
          have hv2T : Inox.Simplified.OfTy R.ctors R.sorts (.TypeParameter a) v := by
            rcases hv2 with h2 | h2
            · exact h2.1
            · cases isFnTy_of_funPlain h2.1
          cases hv2T with
          | tparam _ i =>
            have hlv : Inox.Semantics.lookup_var bs' y = .Ok (.ADTV c0 [] [.IntV i]) := by
              simp only [hl' y (List.mem_map.mpr ⟨_, hy0, rfl⟩), hgy, isFunTy, Bool.false_eq_true,
                ite_false]
              rw [lowerQ_none rfl]
              simp only [lowerIn, hc0]
            exact ⟨.IntV i, hv1, .wrap i, .ADTV c0 [] [.IntV i], ⟨i, [], rfl, rfl⟩,
              fun _ _ => by simp only [Inox.Semantics.fevalA, Inox.Semantics.env_vars, hlv]⟩
        · next hc0 =>
          have hyk : L.ctxD R y T = (e, k) := Option.some.inj hx
          simp only [hk0, hc0, ctxVar_ctxD L R y T, Bool.and_eq_true, beq_iff_eq,
            List.any_eq_true] at hρy
          obtain ⟨hpre, ⟨y1, T1⟩, hy1, heq0⟩ := hρy
          simp only at heq0
          subst y1
          obtain ⟨v, hv1, hv2, hgy⟩ := hg x T y hT hpre
          have hv2O := typed_of_not_fun' (hv2.imp_right And.left) (hpd x T hT hfnf hk0)
          have hlv : Inox.Semantics.lookup_var bs' y =
              .Ok (lowerV Inox.Classes.classCode (L.sig R).ctors v) := by
            simp only [hl' y (List.mem_map.mpr ⟨_, hy1, rfl⟩), hgy, hfnf, Bool.false_eq_true,
              ite_false, lowerQ_none hk0, lowerIn_none hc0, lowerT_classCodeT]
          have hc' := List.all_eq_true.mp hL.γt (y, T1) hy1
          simp only [hpre, hT, Bool.and_eq_true, Bool.or_eq_true] at hc'
          have hk := has_of_typed (K := (L.sig R).kinds) (Cd := CodeTy O R L) hv2O
            (nfn_of_prim' (hpd x T hT hfnf hk0))
          have hvr : isSignedTy T = false → isConvTy T = false →
              Inox.Lowered.VR (L.sig R).ctors Inox.Lowered.classCodes v
                (lowerV Inox.Classes.classCode (L.sig R).ctors v) := by
            intro hs hcf
            rcases hc'.1 with (((((hp | hd) | ⟨hft', _⟩) | hwr) | hsm) | htu) | hcv
            · have hTp := primEq_prim hp
              have hu : lowerV Inox.Classes.classCode (L.sig R).ctors v = v := by
                rw [lowerV_prim hTp hv2O]
                cases hv2O <;>
                  first | rfl | (simp [isSignedTy] at hs; subst hs; rfl) | simp [isPrimTy] at hTp
              rw [hu]
              exact .prim (prim_of_kind hTp hk)
            · exact (lower_ty hdm hcsh hv2O hd).1
            · simp [hfnf] at hft'
            · split at hwr
              · simp [wrapTy] at hc0
                next a c0 hc' _ => simp_all [wrapTy]
              · cases hwr
            · simp [smTyOk, hk0] at hsm
            · exact (lower_tup hdm hcsh hv2O htu).1
            · simp [convEq_conv hcv] at hcf
          rcases ctxD_cases L R y T with he | ⟨s, Us, rfl, hdkS, htp, he⟩ | ⟨Ts, ks, rfl, hks, he⟩
          · rw [he] at hyk
            unfold ctxOf at hyk
            split at hyk
            · next hs =>
              cases hyk
              cases hv2O <;> simp [isSignedTy] at hs
              subst hs
              rename_i hbits
              refine ⟨_, hv1, .bv hbits, _, .prim rfl, fun _ _ => ?_⟩
              simp only [Inox.Semantics.fevalA, Inox.Semantics.env_vars, hlv, lowerV]
            · next hs =>
              cases hyk
              refine ⟨_, hv1, has_var_of_typed hv2O (nfn_of_prim' (hpd x T hT hfnf hk0)),
                lowerV Inox.Classes.classCode (L.sig R).ctors v, ?_,
                fun _ _ => by simp only [Inox.Semantics.fevalA, Inox.Semantics.env_vars, hlv]⟩
              cases hcf : isConvTy T
              · exact Inox.Lowered.vk_of_vr (varKindOfTy_plain hcf) (hvr (by simpa using hs) hcf)
              · cases hv2O <;> simp [isConvTy] at hcf
                · exact ⟨_, rfl, rfl⟩
                · exact ⟨rfl, rfl⟩
                · exact ⟨_, rfl, rfl⟩
                · exact ⟨_, rfl, rfl⟩
          · rw [he] at hyk
            cases hyk
            rcases Bool.or_eq_true_iff.mp hdkS with hdkS | hfnS
            swap
            · obtain ⟨v', hv1', hF⟩ := bind_lookup_typed R.vars vs bs hbs hff x _ hT
              rw [hv1] at hv1'
              cases hv1'
              exact ⟨_, hv1, has_fnSort hψ hfnS htp hv2O hF,
                lowerV Inox.Classes.classCode (L.sig R).ctors v,
                Inox.Lowered.vk_of_vr rfl (hvr rfl rfl),
                fun _ _ => by simp only [Inox.Semantics.fevalA, Inox.Semantics.env_vars, hlv]⟩
            simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdkS
            obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdkS
            have hK : ∀ c s fs, Inox.Semantics.lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
                s ∈ L.dataSorts R → (L.sig R).kinds c =
                  some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
                    fieldKindOf) := by
              intro c s fs hc hs'
              have := hκc _ (lookup_ctor_mem hc).2
              simp [hs', Option.isSome_iff_exists] at this
              obtain ⟨c', hc'0⟩ := this
              exact sig_kinds hc (by simp [hc'0]) (plain_noFn (hS s hs') hc)
            have hd := has_data_of_ofTy (Cd := CodeTy O R L) (List.all_eq_true.mpr hS) hK hv2O
              ⟨by simpa using hsS, tysEqB_eq htp⟩
            exact ⟨_, hv1, hd, lowerV Inox.Classes.classCode (L.sig R).ctors v,
              Inox.Lowered.vk_of_vr rfl (hvr rfl rfl),
              fun _ _ => by simp only [Inox.Semantics.fevalA, Inox.Semantics.env_vars, hlv]⟩
          · rw [he] at hyk
            cases hyk
            obtain ⟨hh, hvk⟩ := comp_has_vk (L := L) (R := R) (Cd := CodeTy O R L)
              (T := .TupleType Ts) hv2O (by simp only [compKind, hks]; rfl) (hvr rfl rfl)
            exact ⟨_, hv1, hh, lowerV Inox.Classes.classCode (L.sig R).ctors v, hvk,
              fun _ _ => by simp only [Inox.Semantics.fevalA, Inox.Semantics.env_vars, hlv]⟩
  · cases hx

private theorem intended_hasV {O : Inox.Semantics.Oracle} {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L0 L : Link}
    {bs : List Inox.Semantics.Binding} {AW : List (Inox.Semantics.Id × Inox.Semantics.Value)}
    {WD : Inox.Semantics.Id → Option Bool} {sk : Inox.Semantics.Id → ℤ}
    (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hsrc : Inox.Bridge.sourceCheck r = true)
    (hlink : linkCheckWith qOk R r L = true)
    (hfn : L.fnT.isEmpty = true)
    (hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, Inox.Semantics.lookup_var bs x = .Ok v ∧
        ((Inox.Simplified.OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        queryVal Inox.Classes.classCodeT R r L bs AW [] WD sk y =
          if isFunTy T then L.fnVal x (Inox.Classes.classCode v)
          else lowerQ R.ctors R.sorts Inox.Classes.classCodeT (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v)
    (hpd : ∀ x T, R.vars.lookup x = some T → isFunTy T = false →
      smKind L.τ (L.elemData R) T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true)
    {I : Inox.Semantics.Id → Option Inox.Semantics.Id}
    (hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (Inox.Bridge.dataOf r)
      (L.refinements R) I L.μ)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW) :
    let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
    List.Forall₂ (Inox.Bridge.HasV (Inox.Bridge.dataOf r))
      (((Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r)
        r.query).map Prod.fst).map
        (queryVal Inox.Classes.classCodeT R r L bs AW [] WD sk))
      ((Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r)
        r.query).map Prod.snd) := by
  intro _
  let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
  have hL := linkChecks_of hlink
  have hFnE : L.fnT = [] := List.isEmpty_iff.mp hfn
  have hlmE : L.lm = [] := lm_nil_of_fnT_empty hlink hfn
  have hsrc' := hsrc
  simp only [Inox.Bridge.sourceCheck, Bool.and_eq_true] at hsrc'
  have hFo := Inox.Bridge.foData_of_check hsrc'.1.1.1.1
  have hdm := hL.dataMap
  have hnd' := hL.wNodup
  have hcsh := classCodes_hit
  have hvars := List.all_eq_true.mp hL.γt
  have hD : ∀ s, L.elemData R s = true → ∀ x, Inox.Simplified.OfTy R.ctors R.sorts (.ADTType s []) x →
      Inox.Bridge.HasV (Inox.Bridge.dataOf r)
        (lowerV Inox.Classes.classCode (L.sig R).ctors x) (.ADTType (lowData L.μ s) []) := by
    intro s hs x hx
    exact (lower_ty hdm hcsh hx (elemData_spec hs).2.2).2
  have hloop : ∀ l : List (Inox.Semantics.Id × Inox.Semantics.Ty),
      (∀ p ∈ l, p ∈ Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns)
        (Inox.Bridge.sigsR r) r.query) →
      List.Forall₂ (Inox.Bridge.HasV (Inox.Bridge.dataOf r))
        ((l.map Prod.fst).map (queryVal Inox.Classes.classCodeT R r L bs AW [] WD sk))
        (l.map Prod.snd) := by
    intro l hl
    induction l with
    | nil => exact .nil
    | cons p l ih =>
      refine .cons ?_ (ih fun q hq => hl q (.tail _ hq))
      obtain ⟨y, T⟩ := p
      have hp := hl (y, T) (.head _)
      have hc := hvars (y, T) hp
      cases hpre : L.pre y with
      | some x =>
        rw [hpre] at hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hc1, _⟩ := hc
        cases hx : R.vars.lookup x with
        | none => simp [hx] at hc1
        | some T' =>
          rw [hx] at hc1
          obtain ⟨v, -, hv, hgv⟩ := hg x T' y hx hpre
          rw [hgv]
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hc1
          rcases hc1 with (((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT
          · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
            have hnf := not_fun_of_prim hpT
            simp only [hnf, Bool.false_eq_true, ite_false]
            have hvo := typed_of_not_fun (hv.imp_right And.left) hpT
            have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
            rw [lowerQ_none (by cases T' <;> first | rfl | simp [primEq] at hT),
              lowerIn_none hw, lowerT_classCodeT, lowerV_prim (primEq_prim hT) hvo]
            exact hasV_query hT hvo
          · simp only [not_fun_of_field hT, Bool.false_eq_true, ite_false]
            have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
            rw [lowerQ_none (by cases T' <;> first | rfl | simp [fieldTyOk] at hT),
              lowerIn_none hw, lowerT_classCodeT]
            have hvo := typed_of_not_fun' (hv.imp_right And.left) (hpd x T' hx (not_fun_of_field hT)
              (by cases T' <;> first | rfl | simp [fieldTyOk] at hT))
            exact (lower_ty hdm hcsh hvo hT).2
          · simp only [hft, ite_true]
            rcases hT with ⟨hT, hfc⟩ | hTy
            · rw [fnVal_code hfc]
              cases T <;> simp at hT
              simp [Inox.Bridge.HasV]
            · exfalso
              obtain ⟨-, _, _, _, -, -, -, _, hn, -⟩ := typedVar_spec hTy
              simp [hFnE] at hn
          · cases hw : wrapTy L.τ T' with
            | none => rw [hw] at hT; cases hT
            | some c =>
              rw [hw] at hT
              cases T with
              | ADTType s Us =>
                cases Us with
                | nil =>
                  cases T' <;> simp [wrapTy] at hw
                  next a =>
                  have hpT : (isPrimTy (.TypeParameter a) || isDataTy (.TypeParameter a)) = true := rfl
                  simp only [not_fun_of_prim hpT, Bool.false_eq_true, ite_false]
                  cases typed_of_not_fun (hv.imp_right And.left) hpT with
                  | tparam _ i =>
                    rw [lowerQ_none rfl]
                    simp only [lowerIn, wrapTy, hw]
                    exact wrapOk_hasV hT i
                | cons _ _ => cases hT
              | _ => cases hT
          · have hsk : (smKind L.τ (L.elemData R) T').isSome = true := by
              simp only [smTyOk, Bool.and_eq_true] at hT; exact hT.1.1
            have hnf : isFunTy T' = false := by
              revert hsk; cases T' <;> simp [smKind, isFunTy]
            simp only [hnf, Bool.false_eq_true, ite_false]
            exact sm_hasV hFo hD hT (typed_of_sm (hv.imp_right And.left) hsk)
          · simp only [not_fun_of_tup hT, Bool.false_eq_true, ite_false]
            rw [lowerQ_none (smKind_tup hT), lowerIn_none (wrapTy_tup hT), lowerT_classCodeT]
            exact (lower_tup hdm hcsh (typed_of_not_fun' (hv.imp_right And.left) (tup_of_tupTyOk hT)) hT).2
          · have hcT := convEq_conv hT
            have hnf : isFunTy T' = false := by
              revert hcT; cases T' <;> simp [isConvTy, isFunTy]
            simp only [hnf, Bool.false_eq_true, ite_false]
            rw [lowerQ_none (by revert hcT; cases T' <;> simp [isConvTy, smKind]),
              lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy]), lowerT_classCodeT]
            exact conv_hasV hdm hcsh (typed_of_not_fun' (hv.imp_right And.left) (by simp [hcT])) hT
      | none =>
        rw [hpre] at hc
        cases hA : AW.lookup y with
        | some v =>
          have hmemA := Inox.Lowered.mem_of_lookup hA
          obtain ⟨T', hT', hw⟩ := hAWty (y, v) hmemA
          have hW : (L.wkeys R).lookup y = some T' := lookup_nodup hnd' hT'
          rw [hW] at hc
          simp only [queryVal, hpre, hA]
          exact (awit_vh hO hTW hdm hRCw hcsh hw hc).2.1
        | none =>
          cases hW : (L.wkeys R).lookup y with
          | none =>
            rw [hW] at hc
            simp only [hlmE, List.lookup_nil, Option.isSome_none, Bool.false_eq_true,
              ite_false] at hc
            simp only [queryVal, hpre, hA, hW]
            split at hc
            · next hΓ =>
              have hT : T = .IntegerType := by revert hc; cases T <;> simp
              subst hT
              simp only [hΓ]
              split
              · simp [Inox.Bridge.HasV]
              · obtain ⟨i, hi⟩ := sdElem_getD L bs y (sk y)
                rw [hi]; simp [Inox.Bridge.HasV]
            · next hΓ =>
              have hT : T = .SetType .IntegerType := by
                simp only [Bool.and_eq_true] at hc; revert hc; cases T <;> simp
                next A => cases A <;> simp
              subst hT
              simp only [hΓ]
              obtain ⟨is, -, hi⟩ := sdRest_getD L bs y
              rw [hi]
              refine ⟨rfl, ⟨trivial, .inl ⟨trivial, .inl trivial⟩⟩, hasVall_iff.mpr fun v hv => ?_⟩
              obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
              simp [Inox.Bridge.HasV]
            · next hΓ hΓs =>
              have hT : T = .BooleanType := by revert hc; cases T <;> simp
              subst hT
              split
              · exact absurd ‹_› hΓ
              · exact absurd ‹_› hΓs
              · rw [hlmE, List.lookup_nil]; exact trivial
              · exact trivial
          | some T' =>
            rw [hW] at hc
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
            simp only [queryVal, hpre, hA, hW]
            rcases hc with ((hc | ⟨-, hok⟩) | hc) | hc
            · obtain ⟨rfl, hT | hT⟩ := witTyEq_eq hc <;> subst hT <;>
                simp [Inox.Bridge.HasV, witFnKind]
            · obtain ⟨v, hv⟩ := hAWadt y hok
              obtain ⟨b, hb, -⟩ := Inox.Joined.lookup_of_mem hv
              simp only [hA] at hb
              cases hb
            · obtain ⟨rfl, Ts, rfl, hT, hf⟩ := witTupOk_spec hc
              simp only [dfltT]
              exact tup_hasV hT hf (tup_dflt hT)
            · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hc
              obtain ⟨hT, k, hk⟩ := hc
              have hT : T = .IntegerType := by revert hT; cases T <;> simp
              subst hT
              obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk <;>
                simp [hk, Inox.Bridge.HasV]
  exact hloop _ fun _ h => h

private theorem intended_typed {O : Inox.Semantics.Oracle} {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L0 L : Link}
    {bs : List Inox.Semantics.Binding} {AW : List (Inox.Semantics.Id × Inox.Semantics.Value)}
    {WD : Inox.Semantics.Id → Option Bool} {sk : Inox.Semantics.Id → ℤ}
    (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (htyped : typedCheck R r L0 = true)
    (hlink : linkCheckWith qOk R r L = true)
    (hfn : L.fnT.isEmpty = true)
    (hLc : (L0.sig R).ctors = (L.sig R).ctors)
    (hLrefs : L0.refinements R = L.refinements R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ)
    (hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, Inox.Semantics.lookup_var bs x = .Ok v ∧
        ((Inox.Simplified.OfTy R.ctors R.sorts T v ∧ O.has_type R.program (.Env [] []) v T = true ∧
          isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        queryVal Inox.Classes.classCodeT R r L bs AW [] WD sk y =
          if isFunTy T then L.fnVal x (Inox.Classes.classCode v)
          else lowerQ R.ctors R.sorts Inox.Classes.classCodeT (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v)
    (hDH : DataHas Inox.Classes.classCode (L.sig R).kinds (CodeTy O R L) (L.sig R).ctors
      Inox.Lowered.classCodes R.ctors R.sorts (L.elemData R))
    (hC : Inox.Lowered.Ctors R.program (linkProgram R r L0) (L.sig R))
    (hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (Inox.Bridge.dataOf r)
      (L.refinements R) (invLowFn R r L0) L.μ)
    (hIL : InvLow Inox.Classes.classCodeT O R.program
      (Inox.Bridge.programWithR (Inox.Bridge.dataOf r) (L.refinements R) r.equations
        (Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L0)) .NoFunctionEquality)
      (L.sig R).ctors (invLowFn R r L0))
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW) :
    List.Forall₂ (fun v T => O.has_type (linkProgram R r L0) (.Env [] []) v T = true)
      (((Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r)
        r.query).map Prod.fst).map
        (queryVal Inox.Classes.classCodeT R r L bs AW [] WD sk))
      ((Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r)
        r.query).map Prod.snd) := by
  have hL := linkChecks_of hlink
  have hFnE : L.fnT = [] := List.isEmpty_iff.mp hfn
  have hlmE : L.lm = [] := lm_nil_of_fnT_empty hlink hfn
  have hdm := hL.dataMap
  have hnd' := hL.wNodup
  have hcsh := classCodes_hit
  have hvars := List.all_eq_true.mp hL.γt
  have ht := htyped
  simp only [typedCheck, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨hrc, hwr⟩ := ht
  rw [hLc, hLrefs, hLμ] at hrc
  rw [hLτ, hLrefs] at hwr
  have hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (Inox.Bridge.dataOf r)
      (L.refinements R) (invLowFn R r L0) L.μ := refCtors_of hrc
  have hwr'' : ∀ a c, (a, c) ∈ L.τ → (L.refinements R).all (·.1 != c) = true := by
    intro a c hm
    exact List.all_eq_true.mpr (hwr (a, c) hm)
  have hTQm : O.TypingWF (Inox.Bridge.programWithR (Inox.Bridge.dataOf r) (L.refinements R)
      r.equations (Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L0))
      .NoFunctionEquality) := by
    have : linkProgram R r L0 = Inox.Bridge.programWithR (Inox.Bridge.dataOf r) (L.refinements R)
        r.equations (Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L0))
        .NoFunctionEquality := by
      unfold linkProgram; rw [hLrefs]
    rw [← this]; exact hTQ
  have hloop : ∀ l : List (Inox.Semantics.Id × Inox.Semantics.Ty),
      (∀ p ∈ l, p ∈ Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns)
        (Inox.Bridge.sigsR r) r.query) →
      List.Forall₂ (fun v T => O.has_type (linkProgram R r L0) (.Env [] []) v T = true)
        ((l.map Prod.fst).map (queryVal Inox.Classes.classCodeT R r L bs AW [] WD sk))
        (l.map Prod.snd) := by
    intro l hl
    induction l with
    | nil => exact .nil
    | cons p l ih =>
      refine .cons ?_ (ih fun q hq => hl q (.tail _ hq))
      obtain ⟨y, T⟩ := p
      have hp := hl (y, T) (.head _)
      have hc := hvars (y, T) hp
      cases hpre : L.pre y with
      | some x =>
        rw [hpre] at hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hc1, _⟩ := hc
        cases hx : R.vars.lookup x with
        | none => simp [hx] at hc1
        | some T' =>
          rw [hx] at hc1
          obtain ⟨v, -, hv, hgv⟩ := hg2 x T' y hx hpre
          rw [hgv]
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hc1
          rcases hc1 with (((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT
          · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
            simp only [not_fun_of_prim hpT, Bool.false_eq_true, ite_false]
            have hvo := typed_of_not_fun ((hv.imp_left (And.imp_right And.right)).imp_right And.left) hpT
            have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
            rw [lowerQ_none (by cases T' <;> first | rfl | simp [primEq] at hT),
              lowerIn_none hw, lowerT_classCodeT, lowerV_prim (primEq_prim hT) hvo]
            exact prim_has_type hO hT hvo
          · simp only [not_fun_of_field hT, Bool.false_eq_true, ite_false]
            have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
            rw [lowerQ_none (by cases T' <;> first | rfl | simp [fieldTyOk] at hT),
              lowerIn_none hw, lowerT_classCodeT]
            rcases hv with ⟨-, ht, -⟩ | hf
            · show O.has_type (Inox.Bridge.programWithR (Inox.Bridge.dataOf r) (L0.refinements R)
                  r.equations (Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L0))
                  .NoFunctionEquality) _ _ _ = true
              rw [hLrefs]
              exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC hIL
                (sizeOf v + 1) v (by omega)
                (sizeOf (Inox.Semantics.env_types (.Env [] [])) + sizeOf T' + 1)
                T' T (.Env [] []) (.Env [] []) (by omega) ht
                (by rw [show Inox.Semantics.env_types (.Env [] []) = [] from rfl,
                  resolve_nil hO]; exact hT) _ (by first | exact lowerV_low _ _ .UnitType _)
            · cases T' <;> simp [FunPlain] at hf <;> simp [fieldTyOk] at hT
          · simp only [hft, ite_true]
            rcases hT with ⟨hT, hfc⟩ | hTy
            · rw [fnVal_code hfc]
              cases T <;> simp at hT
              rw [(hTW.so hO).has_type] <;> (first | twf | rfl)
            · exfalso
              obtain ⟨-, _, _, _, -, -, -, _, hn, -⟩ := typedVar_spec hTy
              simp [hFnE] at hn
          · cases hw : wrapTy L.τ T' with
            | none => rw [hw] at hT; cases hT
            | some c =>
              rw [hw] at hT
              cases T with
              | ADTType s Us =>
                cases Us with
                | nil =>
                  cases T' <;> simp [wrapTy] at hw
                  next a =>
                  have hpT : (isPrimTy (.TypeParameter a) || isDataTy (.TypeParameter a)) = true := rfl
                  simp only [not_fun_of_prim hpT, Bool.false_eq_true, ite_false]
                  cases typed_of_not_fun ((hv.imp_left (And.imp_right And.right)).imp_right And.left) hpT with
                  | tparam _ i =>
                    rw [lowerQ_none rfl]
                    simp only [lowerIn, wrapTy, hw]
                    show O.has_type (Inox.Bridge.programWithR (Inox.Bridge.dataOf r) (L0.refinements R)
                      r.equations (Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L0))
                      .NoFunctionEquality) _ _ _ = true
                    rw [hLrefs]
                    exact wrap_has_type hO hTQm hT (hwr'' _ _ (Inox.Lowered.mem_of_lookup hw)) i _
                | cons _ _ => cases hT
              | _ => cases hT
          · have hsk : (smKind L.τ (L.elemData R) T').isSome = true := by
              simp only [smTyOk, Bool.and_eq_true] at hT; exact hT.1.1
            have hnf : isFunTy T' = false := by
              revert hsk; cases T' <;> simp [smKind, isFunTy]
            simp only [hnf, Bool.false_eq_true, ite_false]
            rcases hv with ⟨ho, ht, -⟩ | hf
            · show O.has_type (Inox.Bridge.programWithR (Inox.Bridge.dataOf r) (L0.refinements R)
                  r.equations (Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L0))
                  .NoFunctionEquality) _ _ _ = true
              have hP : linkProgram R r L0 = Inox.Bridge.programWithR (Inox.Bridge.dataOf r)
                  (L.refinements R) r.equations (Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r)
                  (freeBodies R r L0)) .NoFunctionEquality := by
                unfold linkProgram; rw [hLrefs]
              rw [hLrefs]
              refine sm_has_type hO hTW hTQm hwr'' hDH (E := (L.sig R).eqSorts) ?_
                (fun h => hP ▸ Inox.Lowered.vh_eq hO hC.ctorInj hC.eqKinds hC.eqSrc hC.noEq h)
                (fun h => Inox.Lowered.vh_no_closure hC.eqKinds h)
                (fun s hs => (elemData_spec hs).2.1) hT ho ht
              intro s hs x hx htx
              exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC hIL
                (sizeOf x + 1) x (by omega)
                (sizeOf (Inox.Semantics.env_types (.Env [] [])) + sizeOf (Inox.Semantics.Ty.ADTType s []) + 1)
                (.ADTType s []) _ (.Env [] []) (.Env [] []) (by omega) htx
                (by rw [show Inox.Semantics.env_types (.Env [] []) = [] from rfl,
                  resolve_nil hO]; exact (elemData_spec hs).2.2) _ (by first | exact lowerV_low _ _ .UnitType _)
            · revert hsk hf; cases T' <;> simp [smKind, FunPlain]
          · simp only [not_fun_of_tup hT, Bool.false_eq_true, ite_false]
            rw [lowerQ_none (smKind_tup hT), lowerIn_none (wrapTy_tup hT), lowerT_classCodeT]
            rcases hv with ⟨ho, ht, -⟩ | hf
            · show O.has_type (Inox.Bridge.programWithR (Inox.Bridge.dataOf r) (L0.refinements R)
                  r.equations (Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L0))
                  .NoFunctionEquality) _ _ _ = true
              rw [hLrefs]
              exact lower_tup_typed hO hTW hTQm hdm hRC hIL ho ht hT (by first | exact lowerV_low _ _ .UnitType _)
            · obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup hT; simp [FunPlain] at hf
          · have hcT := convEq_conv hT
            have hnf : isFunTy T' = false := by
              revert hcT; cases T' <;> simp [isConvTy, isFunTy]
            simp only [hnf, Bool.false_eq_true, ite_false]
            rw [lowerQ_none (by revert hcT; cases T' <;> simp [isConvTy, smKind]),
              lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy]), lowerT_classCodeT]
            rcases hv with ⟨ho, -, -⟩ | hf
            · show O.has_type (Inox.Bridge.programWithR (Inox.Bridge.dataOf r) (L0.refinements R)
                  r.equations (Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L0))
                  .NoFunctionEquality) _ _ _ = true
              rw [hLrefs]
              exact conv_typed hO hTQm hdm hRC ho hT
            · revert hcT hf; cases T' <;> simp [isConvTy, FunPlain]
      | none =>
        rw [hpre] at hc
        cases hA : AW.lookup y with
        | some v =>
          have hmemA := Inox.Lowered.mem_of_lookup hA
          obtain ⟨T', hT', hw⟩ := hAWty (y, v) hmemA
          have hW : (L.wkeys R).lookup y = some T' := lookup_nodup hnd' hT'
          rw [hW] at hc
          simp only [queryVal, hpre, hA]
          obtain ⟨-, -, hft⟩ := awit_vh hO hTW hdm hRCw hcsh hw hc
          rcases hft with hft | ⟨rfl, hw', hlv⟩ | ⟨rfl, ps, b, e, rfl⟩
          · obtain ⟨E, ht⟩ := awit_has hO hTW hw
            show O.has_type (Inox.Bridge.programWithR (Inox.Bridge.dataOf r) (L0.refinements R)
                r.equations (Inox.Bridge.freeDefs (Inox.Bridge.freeSigs r) (freeBodies R r L0))
                .NoFunctionEquality) _ _ _ = true
            rw [hLrefs]
            exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC hIL
              (sizeOf v + 1) v (by omega)
              (sizeOf (Inox.Semantics.env_types E) + sizeOf T' + 1) T' T E (.Env [] []) (by omega) ht
              (by rw [resolve_awit hO _ hw (fun Ts h => by subst h; simp [fieldTyOk] at hft)
                    (by rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp [fieldTyOk] at hft)]
                  exact hft) _ (by first | exact lowerV_low _ _ .UnitType _)
          · show O.has_type _ _ (lowerV Inox.Classes.classCode (L.sig R).ctors v) _ = true
            rw [hlv]
            exact witV_has_type hO hTQ hw'
          · simp only [lowerV]
            rw [(hTQ.so hO).has_type] <;> (first | twf | rfl)
        | none =>
          cases hW : (L.wkeys R).lookup y with
          | none =>
            rw [hW] at hc
            simp only [hlmE, List.lookup_nil, Option.isSome_none, Bool.false_eq_true,
              ite_false] at hc
            simp only [queryVal, hpre, hA, hW]
            split at hc
            · next hΓ =>
              have hT : T = .IntegerType := by revert hc; cases T <;> simp
              subst hT
              simp only [hΓ]
              split
              · rw [(hTQ.so hO).has_type] <;> (first | twf | rfl)
              · obtain ⟨i, hi⟩ := sdElem_getD L bs y (sk y)
                rw [hi]
                rw [(hTQ.so hO).has_type] <;> (first | twf | rfl)
            · next hΓ =>
              have hT : T = .SetType .IntegerType := by
                simp only [Bool.and_eq_true] at hc; revert hc; cases T <;> simp
                next A => cases A <;> simp
              subst hT
              simp only [hΓ]
              obtain ⟨is, hn, hi⟩ := sdRest_getD L bs y
              rw [hi]
              exact has_type_intSet hO hTQ _ hn
            · next hΓ hΓs =>
              have hT : T = .BooleanType := by revert hc; cases T <;> simp
              subst hT
              split
              · exact absurd ‹_› hΓ
              · exact absurd ‹_› hΓs
              · rw [hlmE, List.lookup_nil]
                rw [(hTQ.so hO).has_type] <;> (first | twf | rfl)
              · rw [(hTQ.so hO).has_type] <;> (first | twf | rfl)
          | some T' =>
            rw [hW] at hc
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
            simp only [queryVal, hpre, hA, hW]
            rcases hc with ((hc | ⟨-, hok⟩) | hc) | hc
            · rcases witTyEq_eq hc with ⟨rfl, rfl | rfl⟩ <;>
                (rw [(hTQ.so hO).has_type] <;> (first | twf | rfl))
            · obtain ⟨v, hv⟩ := hAWadt y hok
              obtain ⟨b, hb, -⟩ := Inox.Joined.lookup_of_mem hv
              simp only [hA] at hb
              cases hb
            · obtain ⟨rfl, Ts, rfl, hT, hf⟩ := witTupOk_spec hc
              simp only [dfltT]
              exact witV_has hO hTQ (show WitV (.TupleV (Ts.map dflt)) (.TupleType Ts) from tup_dflt hT)
            · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hc
              obtain ⟨hT, k, hk⟩ := hc
              have hT : T = .IntegerType := by revert hT; cases T <;> simp
              subst hT
              obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk <;>
                (simp [hk]; rw [(hTQ.so hO).has_type] <;> (first | twf | rfl))
  exact hloop _ fun _ h => h

private theorem intended_lc_graph {O : Inox.Semantics.Oracle} {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L : Link}
    {bs : List Inox.Semantics.Binding} {AW : List (Inox.Semantics.Id × Inox.Semantics.Value)}
    (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hlink : linkCheckWith qOk R r L = true)
    (hDisp : intendedDispCheck R L = true)
    (hLamsC : intendedLamsCCheck R L = true)
    (hfnT : fnTCheck R r L = true)
    (hFun : IntendedFunHyps O R L)
    (hCode : IntendedCodeHyps O R L)
    {I : Inox.Semantics.Id → Option Inox.Semantics.Id}
    (hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (Inox.Bridge.dataOf r)
      (L.refinements R) I L.μ)
    (hbs : ∀ x T, R.vars.lookup x = some T → ∃ v, Inox.Semantics.lookup_var bs x = .Ok v ∧
      ((Inox.Simplified.OfTy R.ctors R.sorts T v ∧ O.has_type R.program (.Env [] []) v T = true ∧
        isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)))
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T)
    {c' : Inox.Semantics.Id} {ps : List Inox.Semantics.Param} {b : Inox.Semantics.Expr}
    {h : Inox.Semantics.Id} (hlk : L.lc.lookup c' = some (ps, b, h))
    (hNoWg : ∀ p ∈ (L.la.lookup c').getD [], ∀ q ∈ L.ωg, q.2 ≠ p.2)
    (hFreeL : ∀ p ∈ (L.la.lookup c').getD [], Inox.Semantics.occurs_free p.1 (.Lambda ps b) = true) :
    let as := (L.la.lookup c').getD []
    let ws := as.map fun p => laVal Inox.Classes.classCodeT R L bs AW p
    ∃ gc, linkIntendedGraph O R L c' = some gc ∧
      gc ws = .Ok (.IntV (Inox.Classes.classCode (.ClosureV ps b (.Env []
        (capEnv ps b (as.map Prod.fst)
          (decArgs Inox.Classes.classCodeT (L.laFlags as) ws)))))) := by
  intro as ws
  have hL := linkChecks_of hlink
  have hlc : ∀ p ∈ L.lc, lcCheck R r L p = true := by
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at hfnT
    exact hfnT.1.1.2
  have hc := lcCheck_spec (hlc _ (Inox.Lowered.mem_of_lookup hlk))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hLa, hnd, hpi, hsc, -⟩ := hc
  have hPi : (Inox.Semantics.param_types ps).all intOrBool = true := List.all_eq_true.mpr hpi
  have hS_lamC : (L.sig R).lamsC c' = some (ps, b, h) := by simpa [Link.sig] using hlk
  have hItem : ∀ p ∈ as, ∃ w,
      ((L.ψ.lookup p.1 = none →
          laVal Inox.Classes.classCodeT R L bs AW p = w ∧
          decArgs Inox.Classes.classCodeT [false] [laVal Inox.Classes.classCodeT R L bs AW p] = [w] ∧
          Inox.Lowered.LamArgV (L.sig R) Inox.Lowered.classCodes
            (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) c' p.1 w
            (laVal Inox.Classes.classCodeT R L bs AW p) ∧
          Inox.Classes.Same w w) ∧
        (∀ g, L.ψ.lookup p.1 = some g →
          laVal Inox.Classes.classCodeT R L bs AW p = .IntV (Inox.Classes.classCode w) ∧
          decArgs Inox.Classes.classCodeT [true] [laVal Inox.Classes.classCodeT R L bs AW p] =
            [decodeT Inox.Classes.classCodeT (Inox.Classes.classCode w)] ∧
          Inox.Lowered.LamArgV (L.sig R) Inox.Lowered.classCodes
            (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) c' p.1 w
            (laVal Inox.Classes.classCodeT R L bs AW p) ∧
          Inox.Classes.Same w (decodeT Inox.Classes.classCodeT (Inox.Classes.classCode w)))) := by
    intro p hp
    rcases hLa p hp with ⟨hψ, hno⟩ | ⟨g, Ts, U, hψ, happ, _, _, _, _, _, ⟨T, hT, hfnT0⟩, _⟩
    · have hInt : ∃ i, laVal Inox.Classes.classCodeT R L bs AW p = .IntV i := by
        rcases hno with ⟨hpq, hno⟩ | ⟨hpq, hTk, -⟩
        swap
        · obtain ⟨v, hv1, hv2⟩ := hbs p.1 .IntegerType hTk
          rcases hv2 with ⟨hv2, -⟩ | ⟨hv2, -⟩
          · cases hv2 with
            | int i => exact ⟨i, by simp [laVal, hψ, hpq, hTk, hv1, isFunTy, lowerQ, smKind,
                lowerIn, wrapTy, lowerV]⟩
          · exact hv2.2.elim
        rw [laVal_none hψ hpq]
        cases hA : AW.lookup p.2 with
        | none => exact ⟨0, by simp [awVal, hA]⟩
        | some v =>
          obtain ⟨T0, hT0, hwv⟩ := hAWty (p.2, v) (Inox.Lowered.mem_of_lookup hA)
          rcases hno with ⟨-, hW, _⟩ | ⟨⟨q, hq, hqe⟩, -⟩
          · have hW' := lookup_nodup hL.wNodup hT0
            rw [hW] at hW'
            cases hW'
            have hhv := (awit_vh hO hTW hL.dataMap hRCw classCodes_hit hwv
              (show (witTyEq .IntegerType .IntegerType ||
                fieldTyOk L.μ .IntegerType .IntegerType && adtWitOk R L p.2 ||
                witTupOk (Inox.Bridge.dataOf r) .IntegerType .IntegerType ||
                witFnTyOk (L.wg R) .IntegerType .IntegerType) = true by simp [witTyEq])).2.1
            simp only [awVal, hA]
            cases hval : lowerV Inox.Classes.classCode (L.sig R).ctors v with
            | IntV i => exact ⟨i, rfl⟩
            | BoolV _ | RealV _ _ | BVV _ _ _ | CharV _ | UnitV | FPV _ _ _ | RoundingModeV _
            | StringV _ | ADTV _ _ _ | SetV _ _ | BagV _ _ | MapV _ _ _ _ | ClosureV _ _ _
            | PropV _ _ | TupleV _ =>
              simp [hval, Inox.Bridge.HasV] at hhv
          · exact absurd hqe (hNoWg p hp q hq)
      obtain ⟨i, hi⟩ := hInt
      refine ⟨.IntV i, ?_, ?_⟩
      · intro _
        have hlv : laVal Inox.Classes.classCodeT R L bs AW p = .IntV i := hi
        refine ⟨hlv, by simp [decArgs, hlv], .inl ⟨by simp [Link.sig, hψ], ⟨i, rfl⟩, hlv⟩,
          Inox.Classes.Same.refl _⟩
      · intro g hg; rw [hψ] at hg; cases hg
    · obtain ⟨v, hv1, hv2⟩ := hbs p.1 T hT
      have hv2FE := funTyped_ofE (hv2.imp_left (And.imp_right And.right)) hfnT0
      have hv2F := hv2FE.1
      refine ⟨v, ?_, ?_⟩
      · intro hn; rw [hψ] at hn; cases hn
      · intro g0 hg0
        rw [hψ] at hg0
        cases hg0
        have hlv : laVal Inox.Classes.classCodeT R L bs AW p = .IntV (Inox.Classes.classCode v) := by
          simp [laVal, hψ, hv1]
        obtain ⟨Ts0, U0, hxT, hgT, -⟩ :=
          appCheckL_spec (hL.ψ (p.1, g) (Inox.Lowered.mem_of_lookup hψ))
        rw [xTy_fv (fvTy_var hT)] at hxT
        cases hxT
        have hcd : Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L) g v :=
          hCode g v ⟨_, hgT, hv2FE⟩
        obtain ⟨-, ⟨ps0, b0, e0, rfl, -⟩, -⟩ := hv2F
        obtain ⟨B, hj, hB⟩ := classCodes_hit (.ClosureV ps0 b0 e0)
        have hvr : Inox.Lowered.VR (L.sig R).ctors Inox.Lowered.classCodes (.ClosureV ps0 b0 e0)
            (laVal Inox.Classes.classCodeT R L bs AW p) := by
          rw [hlv]; exact .code (by simpa using hj) hB
        refine ⟨hlv, by simp [decArgs, hlv], .inr ⟨g, by simp [Link.sig, hψ], hcd, hvr⟩,
          Inox.Classes.classCode_eq_iff.mp
            (cd_decodeT Inox.Classes.classCodeT .UnitType (.ClosureV ps0 b0 e0)).choose_spec.symm⟩
  have hBuild : ∀ l : List (Inox.Semantics.Id × Inox.Semantics.Id), (∀ p ∈ l, p ∈ as) →
      ∃ wsA : List Inox.Semantics.Value,
        List.Forall₂ (fun p w =>
          Inox.Lowered.LamArgV (L.sig R) Inox.Lowered.classCodes
            (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) c' p.1 w
            (laVal Inox.Classes.classCodeT R L bs AW p)) l wsA ∧
        List.Forall₂ Inox.Classes.Same wsA
          (decArgs Inox.Classes.classCodeT (L.laFlags l)
            (l.map fun p => laVal Inox.Classes.classCodeT R L bs AW p)) := by
    intro l hl
    induction l with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons p l ih =>
      obtain ⟨wsA, hFA, hFS⟩ := ih fun q hq => hl q (.tail _ hq)
      obtain ⟨w, hnone, hsome⟩ := hItem p (hl p (.head _))
      cases hψp : L.ψ.lookup p.1 with
      | none =>
        obtain ⟨hlv, hdec, harg, hsm⟩ := hnone hψp
        refine ⟨w :: wsA, .cons harg hFA, ?_⟩
        simp only [Link.laFlags, List.map_cons, hψp, Option.isSome_none, decArgs, hlv] at hdec ⊢
        exact .cons hsm hFS
      | some g =>
        obtain ⟨hlv, hdec, harg, hsm⟩ := hsome g hψp
        refine ⟨w :: wsA, .cons harg hFA, ?_⟩
        simp only [Link.laFlags, List.map_cons, hψp, Option.isSome_some, decArgs, hlv] at hdec ⊢
        exact .cons hsm hFS
  obtain ⟨wsA, hFA, hFS⟩ := hBuild as fun _ h => h
  let envA := Inox.Semantics.Env.Env [] (capEnv ps b (as.map Prod.fst) wsA)
  have hEnvTy : Inox.Semantics.env_types envA = [] := rfl
  have hLookupFA : ∀ p ∈ as, ∃ w,
      Inox.Semantics.lookup_var (Inox.Semantics.env_vars envA) p.1 = .Ok w ∧
      Inox.Lowered.LamArgV (L.sig R) Inox.Lowered.classCodes
        (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) c' p.1 w
        (laVal Inox.Classes.classCodeT R L bs AW p) := by
    have hLook := fun p hp => lookup_zipB hFA hnd p hp
    intro p hp
    obtain ⟨w, hw, hzl⟩ := hLook p hp
    refine ⟨w, ?_, hw⟩
    simpa only [envA, Inox.Semantics.env_vars, capEnv,
      Inox.Canon.lookup_sort_trim (hFreeL p hp)] using hzl
  have hCap : Inox.Semantics.capture envA (.Lambda ps b) = envA := by
    simp only [envA, Inox.Semantics.capture, capEnv]
    congr 1
    refine Inox.Canon.sort_trim_eq fun z hz => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (free_lam_scoped hPi hsc hz)
    exact Inox.Canon.lookup_sort_trim (hFreeL p hp) _
  have hFA' : List.Forall₂ (fun p v => ∃ w,
      Inox.Semantics.lookup_var (Inox.Semantics.env_vars envA) p.1 = .Ok w ∧
      Inox.Lowered.LamArgV (L.sig R) Inox.Lowered.classCodes
        (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) c' p.1 w v)
      ((L.sig R).lamArgs c') ws := by
    change List.Forall₂ (fun p v => ∃ w,
      Inox.Semantics.lookup_var (Inox.Semantics.env_vars envA) p.1 = .Ok w ∧
      Inox.Lowered.LamArgV (L.sig R) Inox.Lowered.classCodes
        (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) c' p.1 w v)
      as (as.map fun p => laVal Inox.Classes.classCodeT R L bs AW p)
    have : ∀ l : List (Inox.Semantics.Id × Inox.Semantics.Id), (∀ p ∈ l, p ∈ as) →
        List.Forall₂ (fun p v => ∃ w,
          Inox.Semantics.lookup_var (Inox.Semantics.env_vars envA) p.1 = .Ok w ∧
          Inox.Lowered.LamArgV (L.sig R) Inox.Lowered.classCodes
            (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) c' p.1 w v)
          l (l.map fun p => laVal Inox.Classes.classCodeT R L bs AW p) := by
      intro l hl
      induction l with
      | nil => exact .nil
      | cons p l ih =>
        obtain ⟨w, hw1, hw2⟩ := hLookupFA p (hl p (.head _))
        exact .cons ⟨w, hw1, hw2⟩ (ih fun q hq => hl q (.tail _ hq))
    exact this as fun _ h => h
  obtain ⟨-, j, B, hj, hB, gc, hgc, hev⟩ :=
    hLamC_intended hO hDisp hLamsC hFun c' ps b h hS_lamC envA hEnvTy hCap ws hFA'
      (hFA'.imp fun _ _ _ _ _ _ _ => .inl rfl)
  have hSameClo : Inox.Classes.Same (.ClosureV ps b envA)
      (.ClosureV ps b (.Env [] (capEnv ps b (as.map Prod.fst)
        (decArgs Inox.Classes.classCodeT (L.laFlags as) ws)))) := by
    simp only [envA, capEnv]
    exact Inox.Classes.same_closure_zip ps b [] (as.map Prod.fst) [] hFS
  have hjEq : j = Inox.Classes.classCode (.ClosureV ps b (.Env [] (capEnv ps b (as.map Prod.fst)
      (decArgs Inox.Classes.classCodeT (L.laFlags as) ws)))) := by
    have hbA : Inox.Classes.classCode (.ClosureV ps b envA) = j := by
      simp only [Inox.Lowered.codesAt, Inox.Lowered.DCodes.all, Bool.true_or, ite_true,
        Inox.Lowered.classCodes] at hj
      split at hj
      · cases hj; exact hB
      · cases hj
    exact hbA.symm.trans (Inox.Classes.classCode_eq_iff.mpr hSameClo)
  exact ⟨gc, hgc, by rw [← hjEq]; exact hev⟩

private theorem hσ_intended {O : Inox.Semantics.Oracle} {qOk : Inox.Semantics.Expr → Bool}
    {R : InputRead} {r : Inox.TermSteps} {L0 L : Link}
    {bs : List Inox.Semantics.Binding} {AW : List (Inox.Semantics.Id × Inox.Semantics.Value)}
    {WD : Inox.Semantics.Id → Option Bool} {sk : Inox.Semantics.Id → ℤ}
    (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hlink : linkCheckWith qOk R r L = true)
    (hDisp : intendedDispCheck R L = true)
    (hLamsC : intendedLamsCCheck R L = true)
    (hfnT : fnTCheck R r L = true)
    (hfn : L.fnT.isEmpty = true)
    (hFun : IntendedFunHyps O R L)
    (hCode : IntendedCodeHyps O R L)
    {I : Inox.Semantics.Id → Option Inox.Semantics.Id}
    (hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (Inox.Bridge.dataOf r)
      (L.refinements R) I L.μ)
    (hbs : ∀ x T, R.vars.lookup x = some T → ∃ v, Inox.Semantics.lookup_var bs x = .Ok v ∧
      ((Inox.Simplified.OfTy R.ctors R.sorts T v ∧ O.has_type R.program (.Env [] []) v T = true ∧
        isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)))
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T)
    (hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none)
    (hLcFree : ∀ c ps b h, (c, ps, b, h) ∈ L.lc → ∀ p ∈ (L.la.lookup c).getD [],
      Inox.Semantics.occurs_free p.1 (.Lambda ps b) = true)
    (bsX : List Inox.Semantics.Binding)
    (hl' : ∀ y ∈ (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r)
        r.query).map Prod.fst, Inox.Semantics.lookup_var bsX y =
      .Ok (queryVal Inox.Classes.classCodeT R r L bs AW [] WD sk y)) :
    ∀ e' m v, 1 ≤ m →
      feval (linkIntendedGraph O R L) O (linkProgram R r L0) m (.Env [] bsX)
        (lamSub L e') = .Ok v →
      feval (linkIntendedGraph O R L) O (linkProgram R r L0) m (.Env [] bsX) e' =
        .Ok v := by
  have hL := linkChecks_of hlink
  have hlmE : L.lm = [] := lm_nil_of_fnT_empty hlink hfn
  have hlc : ∀ p ∈ L.lc, lcCheck R r L p = true := by
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at hfnT
    exact hfnT.1.1.2
  intro e' m v hm1 h1
  unfold lamSub at h1
  split at h1
  · next hsc =>
    refine (Inox.Subst.feval_substC (by omega) hsc ?_ _).2 h1
    intro c hc
    obtain ⟨⟨c', ps', b', h'⟩, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hp, hng⟩ := List.mem_filter.mp hp
    simp only [List.all_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hng
    have hF : ∀ (fv : Inox.Semantics.Id × Inox.Semantics.Id → Inox.Semantics.Value)
        (l : List (Inox.Semantics.Id × Inox.Semantics.Id)),
        (∀ q ∈ l, Inox.Semantics.lookup_var bsX q.2 = .Ok (fv q)) →
        List.Forall₂ (fun a u => Inox.Semantics.lookup_var bsX a = .Ok u) (l.map Prod.snd)
          (l.map fv) := by
      intro fv l hl
      induction l with
      | nil => exact .nil
      | cons q l ih => exact .cons (hl q (.head _)) (ih fun q' h => hl q' (.tail _ h))
    rw [hlmE, List.nil_append] at hp
    obtain ⟨⟨ps, b, h⟩, hlk, hmemLc⟩ := lookup_of_mem hp
    simp only at hlk hmemLc
    have hcs := lcCheck_spec (hlc _ hmemLc)
    obtain ⟨hΓ, hpre, hnw, -, -, -, -, -, -, -, -, -, hLa, -⟩ := hcs
    have hNoWg : ∀ p ∈ (L.la.lookup c').getD [], ∀ q ∈ L.ωg, q.2 ≠ p.2 :=
      fun p hp q hq => hng p hp q hq
    have hgv : ∀ q ∈ (L.la.lookup c').getD [],
        Inox.Semantics.lookup_var bsX q.2 = .Ok (laVal Inox.Classes.classCodeT R L bs AW q) := by
      intro q hq
      rcases hLa q hq with ⟨hψq, ⟨-, ⟨hpq, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, -⟩⟩ |
          ⟨hpq, hTk, T, hTq⟩⟩ |
        ⟨g0, -, -, hψq, -, -, -, hfT0, -, hpq, ⟨T, hT, hfT⟩, T', hTq⟩
      · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
        rw [hl, laVal_none hψq hpq]
        cases hA : AW.lookup q.2 with
        | some v => simp [queryVal, hpq, awVal, hA]
        | none => simp [queryVal, hpq, awVal, hA, hwq]
      · exact absurd hqe (hng q hq q' hq')
      · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
        rw [hl]
        simp only [queryVal, laVal, hψq, hpq, Option.isSome_none, Bool.false_eq_true, ite_false]
      · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
        obtain ⟨v', hv1, -⟩ := hbs q.1 T hT
        rw [hl]
        simp only [queryVal, hpq, hT, hv1, hfT, ite_true, Link.fnVal, hψq, hfT0, laVal,
          Option.isSome_some]
    obtain ⟨gc, hgc, hev⟩ := intended_lc_graph hO hTW hlink hDisp hLamsC hfnT hFun hCode hRCw hbs
      hAWty hlk hNoWg (hLcFree c' ps b h hmemLc)
    have hl := hl' c' (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
    simp only [queryVal, hpre, hAWnone c' hnw, hnw, hΓ, hlk, List.append_nil] at hl
    exact ⟨_, _, _, hgc, hF (laVal Inox.Classes.classCodeT R L bs AW) _ hgv, hev, hl⟩
  · exact h1

private theorem intended_solutionQ {O : Inox.Semantics.Oracle} (hO : O.Sound)
    (hRsp : O.Respects) {qOk : Inox.Semantics.Expr → Bool} {r : Inox.TermSteps}
    (_hty : Inox.Extend.LogosTyping) (hsrc : Inox.Bridge.sourceCheck r = true)
    {R : InputRead} {L0 L : Link}
    (_hplain : Inox.Bridge.plainCheck r = true)
    (hlink : linkCheckWith qOk R r L = true)
    (hqArms : ∀ q ∈ Inox.Bridge.queryOf r.tuples (Inox.Bridge.appIds r) r.query,
      lowerExLit R r L q = true)
    (hDisp : intendedDispCheck R L = true)
    (hLamsC : intendedLamsCCheck R L = true)
    (hDispRet : dispFreeRetOk R r L = true)
    (hLcFree : ∀ c ps b h, (c, ps, b, h) ∈ L.lc → ∀ p ∈ (L.la.lookup c).getD [],
      Inox.Semantics.occurs_free p.1 (.Lambda ps b) = true)
    (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hfn : L.fnT.isEmpty = true) (hRa : (appRefsOf R r L0).isEmpty = true)
    (hwf0 : witFlag R r L0 = false)
    (hUr : L.ur = [] ∨ L.ur = L.refsOf R)
    (hDom : IntendedDomHyps O R L ∨ intendedDispPlainCheck R L = true)
    (hFun : IntendedFunHyps O R L)
    (hCode : IntendedCodeHyps O R L)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFreeEq : freeBodies R r L0 = freeBodies R r L)
    (hLc : (L0.sig R).ctors = (L.sig R).ctors)
    (hLrefs : L0.refinements R = L.refinements R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ) (_hLfnT : L0.fnT = L.fnT)
    (hLrr : L0.resultRefs R r = L.resultRefs R r)
    (hLap : ∀ h, L0.appTy R h = L.appTy R h)
    (hLres : ∀ h, L0.resCode h = L.resCode h)
    (hLhs : linkHs R r L0 = linkHs R r L)
    (hInvEq : invLowFn R r L0 = invLowFn R r L)
    (hLτs : L0.τs = L.τs) (hLed : L0.elemData R = L.elemData R)
    (hit : InputRead.InterpsTyped O R) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, InputSolution O R vs →
      let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
      ∃ vs' : List Inox.Semantics.Value,
        (∀ e ∈ r.equations, linkIntendedGraph O R L (Inox.Bridge.sigOf e).name = none) ∧
        Inox.Bridge.FreeOk (linkIntendedGraph O R L) O (linkProgram R r L0)
          (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r) (Inox.Bridge.freeSigs r) ∧
        Inox.Bridge.RrOk (linkIntendedGraph O R L) O (linkProgram R r L0)
          (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r) (resultRefsOf R r L0) ∧
        ((resultRefsOf R r L0 ≠ [] ∨ ([] : List Inox.Equation) ≠ []) →
          Inox.Bridge.NoApp (Inox.Bridge.sigsR r)) ∧
        (L0.fnT.isEmpty = true → List.Forall₂ (fun v T => O.DetC Inox.QEquiv.SQ (.has_type
            (linkProgram R r L0) (.Env [] []) v T) true) vs'
            ((Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r)
              r.query).map Prod.snd)) ∧
        (∀ bs, Inox.Semantics.bind_all
            ((Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r)
              r.query).map Prod.fst) vs' = .Ok bs →
          Inox.Bridge.RaOk (linkIntendedGraph O R L) O (linkProgram R r L0)
            (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r) (.Env [] bs) (appRefsOf R r L0)) ∧
        (∀ bs, Inox.Semantics.bind_all
            ((Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r)
              r.query).map Prod.fst) vs' = .Ok bs → witFlag R r L0 = true →
          Inox.Bridge.WitsV (linkIntendedGraph O R L) O (linkProgram R r L0)
            (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
            (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
            (.Env [] bs) r) ∧
        Inox.Bridge.SolutionQ (linkIntendedGraph O R L) O (linkProgram R r L0)
          (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
          (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
          (Inox.Bridge.queryOf r.tuples (Inox.Bridge.appIds r) r.query) vs' := by
  intro vs ⟨hvsT, hff, bs, hbs, hsol⟩
  let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
  have hL := linkChecks_of hlink
  have hsrc' := hsrc
  simp only [Inox.Bridge.sourceCheck, Bool.and_eq_true] at hsrc'
  have hD := Inox.Bridge.dataOk_of_check hsrc'.1.1.1.1
  have hFo := Inox.Bridge.foData_of_check hsrc'.1.1.1.1
  have hSig := Inox.Bridge.sigOk_of_check hD hFo hsrc'.1.1.1.2
  have hfnTL : fnTCheck R r L = true := hfnT
  have hlc : ∀ p ∈ L.lc, lcCheck R r L p = true := by
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at hfnTL
    exact hfnTL.1.1.2
  have hDom' : IntendedDomHyps O R L := by
    rcases hDom with hdom | hpl
    · exact hdom
    · exact intendedPlain_domHyps hO hpl
  have hOrds : r.fns.ords = [] := by
    have hfo := hfnTL
    simp only [fnTCheck, Bool.and_eq_true, List.isEmpty_iff] at hfo
    exact hfo.1.2
  have hNA : (resultRefsOf R r L0 ≠ [] ∨ ([] : List Inox.Equation) ≠ []) →
      Inox.Bridge.NoApp (Inox.Bridge.sigsR r) := by
    intro hne
    have hfo := hfnTL
    simp only [fnTCheck, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hfo
    rcases hfo.2 with ⟨-, ha⟩ | ⟨ha, hr0⟩
    · exact Inox.Bridge.sigsR_app ha
    · exfalso
      rcases hne with hne | hne
      · apply hne
        rw [resultRefsOf, hLrr]
        exact hr0
      · exact hne rfl
  have hEqNone : ∀ e ∈ r.equations,
      linkIntendedGraph O R L (Inox.Bridge.sigOf e).name = none :=
    fun e he => linkIntendedGraph_eq_none O hlink hfn hlc he
  have hEq : ∀ e ∈ Inox.Bridge.funEqs r,
      Inox.Bridge.EqBody (linkIntendedGraph O R L) (linkProgram R r L0)
        (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r) e := by
    intro e he
    obtain ⟨he', hp⟩ := List.mem_filter.mp he
    simp only [Bool.not_eq_true'] at hp
    rw [hLp0]
    exact Inox.Bridge.eqBody_of_checkR (L.refinements R) (U := Inox.Bridge.freeSigs r)
      hD hFo hsrc'.1.1.1.2 he' (Inox.Bridge.eqCheck_of_P (List.all_eq_true.mp hsrc'.1.1.2 e he') hp)
      (hEqNone e he')
  have hFree := freeOk_intended hO hTW hD hFo hSig hsrc'.1.1.1.2 hlink hDisp hlc hfn hOrds hDispRet
    hLap hLres hLrefs hFreeEq hLhs hLμ hLτ hLτs hLed
  have hRr := rrOk_intended hO hRsp hTW hit hlink hDisp hlc hfn hLap hLrr
  have hvsE := erased_vars (E0 := fun _ => R.bindsOf vs) hO hTW hft R.vars vs (fun _ h => h) hvsT
  replace hvsT := closed_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  replace hvsT := funTyped_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hvsI0 := typed_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hvsI := typed_vars_erased hvsI0 hvsE
  have hvs := hvsI.imp fun {_ _} h => h.imp_left (And.imp_right And.right)
  have hBI := invsBool_sound (cs := R.ctors) (is := R.interps)
    (eqs := if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
    (ft := if R.total then .TotalFunctions else .PartialFunctions) hO hL.invs
  have hIH := invsHeld_of_heldOk (O := O) (cs := R.ctors) (is := R.interps)
    (eqs := if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
    (ft := if R.total then .TotalFunctions else .PartialFunctions) hL.held
  have hRH := refsHeld_of_heldOk (O := O) (cs := R.ctors) (is := R.interps)
    (eqs := if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
    (ft := if R.total then .TotalFunctions else .PartialFunctions) hL.held
  have hpd : ∀ x T, R.vars.lookup x = some T → isFunTy T = false →
      smKind L.τ (L.elemData R) T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := by
    intro x T hx hf hs
    have := List.all_eq_true.mp hL.vars _ (Inox.Lowered.mem_of_lookup hx)
    simp only [hf, hs, Bool.or_false, Option.isSome_none] at this
    exact this
  have hfacts' : ∀ n : ℤ, ∀ f ∈ R.facts, f.Holds O R.program n (.Env [] bs) := by
    intro n f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
      obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
      split at hpf
      · cases hpf
      · next hft =>
        cases hpf
        obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
        refine ⟨v, hv1, ?_⟩
        change Inox.Simplified.OfTy R.ctors R.sorts T v
        cases hsk : smKind L.τ (L.elemData R) T with
        | some _ =>
          exact typed_of_sm (τ := L.τ) (ds := L.elemData R) (hv2.imp_right And.left) (Option.isSome_iff_exists.mpr ⟨_, hsk⟩)
        | none =>
          exact typed_of_not_fun' (hv2.imp_right And.left) (hpd p.1 T hT (by simpa using hft) hsk)
    · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
      obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
      split at hpf
      · next hpT =>
        cases hpf
        obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
        exact ⟨v, hv1, primValue_of_typed hpT (typed_of_not_fun (hv2.imp_right And.left) (by simp [hpT]))⟩
      · cases hpf
  have hFin : ∀ e ∈ R.final, ∃ m,
      ftruth Inox.Semantics.noGraph O R.program m (.Env [] bs) e = .Ok true := by
    intro e he
    obtain ⟨e0, he0, hfe⟩ := List.mem_map.mp he
    obtain ⟨n1, hn1⟩ := hsol e0 he0
    have := finalOf_refines hO hTW R e0 _ _ _ (hfacts' n1) hn1
    rwa [hfe] at this
  have hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (Inox.Bridge.dataOf r)
      (L.refinements R) (invLowFn R r L0) L.μ := by
    have ht := htyped
    simp only [typedCheck, Bool.and_eq_true, List.all_eq_true] at ht
    rw [hLc, hLrefs, hLμ] at ht
    exact refCtors_of ht.1
  have hDH := dataHas_intended (Cd := CodeTy O R L) hL.dataMap
  let AW := (Link.exs R).flatMap (witsC O R.program (L.wg R) L.ω (.Env [] bs))
  let WD := witVal R L (L.wkeys R)
    (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
    (Inox.Bridge.queryOf r.tuples (Inox.Bridge.appIds r) r.query) O bs
  let g := queryVal Inox.Classes.classCodeT R r L bs AW [] WD (fun _ => 0)
  have hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW := by
    intro y hy
    simp only [adtWitOk, List.any_eq_true] at hy
    obtain ⟨q, hq, e, he, hqy⟩ := hy
    obtain ⟨N, hN⟩ := hFin _ hq
    obtain ⟨ps, body, rfl, hF⟩ := conjNegs_false hN he
    obtain ⟨hp, -⟩ := witness_spec hO (forall_false hO hF)
    simp only [List.any_eq_true, beq_iff_eq] at hqy
    obtain ⟨⟨y', T⟩, hm, rfl⟩ := hqy
    obtain ⟨v, hv⟩ := named_of_keys hO hTW (L.wg R) L.ω hp (List.mem_map.mpr ⟨_, hm, rfl⟩)
    refine ⟨v, List.mem_flatMap.mpr ⟨.Forall ps body, ?_, ?_⟩⟩
    · exact List.mem_flatMap.mpr ⟨_, hq, conjNegs_topEx he⟩
    · simp only [witsC, wits, List.mem_append]
      exact .inl hv
  have hAWsub : List.Sublist (AW.map Prod.fst) ((L.wkeys R).map Prod.fst) :=
    flatMap_sub fun e _ => witsC_sub O (L.wg R) L.ω _ e
  have hAWnd : (AW.map Prod.fst).Nodup := hAWsub.nodup hL.wNodup
  have hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T := by
    intro p hp
    obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW (L.wg R) L.ω _ e rfl p hp
    exact ⟨T, List.mem_flatMap.mpr ⟨e, he, hT⟩, hw⟩
  have hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
    intro y hy
    cases hA : AW.lookup y with
    | none => rfl
    | some v =>
      have hm : y ∈ (L.wkeys R).map Prod.fst :=
        hAWsub.subset (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
      obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
      simp only at hy'
      subst hy'
      obtain ⟨b, hb, _⟩ := Inox.Joined.lookup_of_mem hm'
      rw [hy] at hb
      cases hb
  have hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, Inox.Semantics.lookup_var bs x = .Ok v ∧
        ((Inox.Simplified.OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        g y = if isFunTy T then L.fnVal x (Inox.Classes.classCode v)
          else lowerQ R.ctors R.sorts Inox.Classes.classCodeT (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v := by
    intro x T y hx hy
    obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hx
    exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
  have hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, Inox.Semantics.lookup_var bs x = .Ok v ∧
        ((Inox.Simplified.OfTy R.ctors R.sorts T v ∧ O.has_type R.program (.Env [] []) v T = true ∧
          isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        g y = if isFunTy T then L.fnVal x (Inox.Classes.classCode v)
          else lowerQ R.ctors R.sorts Inox.Classes.classCodeT (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v := by
    intro x T y hx hy
    obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsI x T hx
    exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
  have hIL := invLow_intended hO hRsp hTW hit hD hFo hsrc'.1.1.1.2 hlink hDisp hLamsC hfnTL hfn
    (.inl hDom') hFun hUr hRCw hEq hLp0 hLrefs hFreeEq hInvEq
  have hC : Inox.Lowered.Ctors R.program (linkProgram R r L0) (L.sig R) := by
    rw [hLp0]; exact ctors_intended hlink
  have hvsT' := intended_typed hO hTW hTQ htyped hlink hfn hLc hLrefs hLμ hLτ hg2 hDH hC hRCw
    (by simpa only [linkProgram, ← hLrefs] using hIL) hAWty hAWadt
  obtain ⟨bs', hbs', hl'⟩ := bind_map g
    ((Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r)
      r.query).map Prod.fst)
  have hEnv0 := intended_env (G := linkIntendedGraph O R L) hlink hfn hLp0 hFreeEq hbs hff hg hl'
    hDH hpd
  have hEnv := envOk_cd_mono hCode hEnv0
  have hF : Inox.Lowered.Funs R.program (linkProgram R r L0) (L.sig R) := by
    rw [hLp0]; exact funs_intended hlink
  have hGf : ∀ f g0 ks k, (L.sig R).funs f = some (g0, ks, k) →
      linkIntendedGraph O R L g0 = none := fun f g0 ks k hf =>
    have hnone := linkIntendedGraph_fun_none hlink hfn hlc f g0 ks k hf
    Inox.Lowered.intendedGraph_eq_none hnone.1 hnone.2.1 hnone.2.2
  have hApp := hApp_intended hO hRsp hTW hDisp (.inl hDom')
  have hLam : ∀ c ps b h n caps, (L.sig R).lams c = some (ps, b, h, n, caps) → ∀ env,
      Inox.Semantics.env_types env = [] → Inox.Semantics.capture env (.Lambda ps b) = env →
      (∀ p ∈ caps, ∃ w fuel, fcall (linkIntendedGraph O R L) O
          (linkProgram R r L0) fuel p.2 [] [] [] = .Ok w ∧
        Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => Inox.Semantics.lookup_var (Inox.Semantics.env_vars env) p.1 = .Ok w ∧
          ∃ i, w = .IntV i) ((L.sig R).lamArgs c) vs →
        Inox.Lowered.Has (L.sig R).kinds
            (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L))
            (.fn h n) (.ClosureV ps b env) ∧
          ∃ j B ps', Inox.Lowered.classCodes j = some B ∧ B (.ClosureV ps b env) ∧
            (Inox.Semantics.param_ids ps').Nodup ∧ (Inox.Semantics.param_ids ps').length = n ∧
            ∃ gc, linkIntendedGraph O R L c = some gc ∧ gc vs = .Ok (Inox.Lowered.mkClo h ps' j) :=
    fun c ps b h n caps hl => hFun.lams_eval (linkProgram R r L0) c ps b h n caps hl
  have hLamC := hLamC_intended hO hDisp hLamsC hFun
  have hRef := urefs_intended hO hTW hit hL.held hL.unints hL.ψ hUr hFun
  have hMerge := mapsOk_intended hO hTW hlink hfnTL hfn hL hLp0
  have hBase : (L.sig R).urefs ≠ [] → Inox.Lowered.BaseSound (linkIntendedGraph O R L) O R.program
      (linkProgram R r L0) Inox.Lowered.classCodes
      (Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L)) (L.sig R) :=
    fun _ => baseSound_intended hO hRsp hTW hlink hDisp hLamsC hfnTL hfn (.inl hDom') hFun hLp0
  have hNT := noTP_intended hfnTL
  have hUp := upOk_intended hO hTW hTQ hlink hL hfnTL hfn hLp0
  have hCgW : ∀ U g0, witFnKind (L.wg R) U = some (.code g0) → ∀ vars v,
      O.has_type R.program (.Env [] vars) v U = true →
      Inox.Lowered.TypedCd O R.program (.Env [] []) (intendedTg R L) g0 v := by
    intro U g0 hk vars v ht
    obtain ⟨hs, -, g', hg', hf⟩ := witFnKind_shape hk
    cases hg'
    obtain ⟨Ts, W, happ, he, hTs, hW, hWF, hP, -⟩ := fnTyGraph_wg hf
    exact hCode g0 v ⟨_, happ, funPlain_of_has_type hO hTW hs he hTs hW (fun r0 => by
      cases W with
      | FunctionType As W' => exact absurd rfl (hWF As W')
      | _ => trivial) ht, fun E => by rw [he]; exact has_type_erase_fn hO hTW hs (fun h => by rw [hP] at h; cases h) ht E⟩
  have hW : ∀ e ∈ Link.exs R, ∀ p ∈ witsC O R.program (L.wg R) L.ω (.Env [] bs) e,
      WitL (L.sig R).ctors Inox.Lowered.classCodes (.Env [] bs') p (L.wg R) L.ω := by
    intro e he p hp
    have hpA : p ∈ AW := List.mem_flatMap.mpr ⟨e, he, hp⟩
    obtain ⟨T, hT, hwv⟩ := hAWty p hpA
    have hk := hL.wMem p.1 T hT
    simp only [beq_iff_eq, List.any_eq_true] at hk
    obtain ⟨hpre, ⟨y, Tq⟩, hy1, hy⟩ := hk
    have hl := hl' p.1 (List.mem_map.mpr ⟨(y, Tq), hy1, hy⟩)
    simp only at hy
    subst hy
    simp only [g, queryVal, hpre, lookup_nodup hAWnd hpA] at hl
    have hc := List.all_eq_true.mp hL.γt (p.1, Tq) hy1
    simp only [hpre, lookup_nodup hL.wNodup hT] at hc
    exact ⟨_, by simpa only [Inox.Semantics.env_vars] using hl,
      (awit_vh hO hTW hL.dataMap hRCw classCodes_hit hwv hc).1, .inl rfl⟩
  have hσ := hσ_intended (L0 := L0) hO hTW hlink hDisp hLamsC hfnTL hfn hFun hCode hRCw
    (fun x T hx => bind_lookup_typed R.vars vs bs hbs hvsI x T hx) hAWty hAWnone hLcFree bs' hl'
  have hLS : ∀ e', (∃ B' : ℤ, ∀ f, B' ≤ f → feval (linkIntendedGraph O R L) O
      (linkProgram R r L0) f (.Env [] bs') (lamSub L e') = .Ok (.BoolV true)) →
      ∃ N : ℤ, ∀ m, N ≤ m → feval (linkIntendedGraph O R L) O
        (linkProgram R r L0) m (.Env [] bs') e' = .Ok (.BoolV true) := by
    intro e' ⟨B', hB'⟩
    exact ⟨max B' 1, fun m hm => hσ e' m _ (le_trans (le_max_right _ _) hm)
      (hB' m (le_trans (le_max_left _ _) hm))⟩
  obtain ⟨Nt0, hNt0⟩ := fuel_all _ (typings_hold hO hTW hBI hIH hbs hvsI0)
  have hNt : ∀ e ∈ typings R ++ R.final, ∃ m,
      ftruth Inox.Semantics.noGraph O R.program m (.Env [] bs) e = .Ok true := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ⟨Nt0, Inox.FMono.ftruth_of_bool (hNt0 e he Nt0 (Int.le_refl _))⟩
    · exact hFin e he
  have hLow : Inox.Lowered.LowSound (L.sig R) (L.ctx R) O R.program (.Env [] bs)
      (linkIntendedGraph O R L) (linkProgram R r L0) (.Env [] bs') := by
    intro e e' h fuel b hv
    obtain ⟨-, v', hvk, B', -, hev⟩ := Inox.Lowered.lowers_eval0 (CT := Inox.Lowered.DCodes.all) (C := Inox.Lowered.classCodes) hO hTW hF hC hGf hApp
      hFun.unints_eval hFun.unintsT_eval hFun.gfuns_eval hLam hLamC inl_intended hRef hMerge hBase hNT (fun h => nomatch h) rfl
      fuel.toNat h _ _ _ hEnv (.inl rfl) fuel (Int.self_le_toNat fuel) _ hv
    rw [show v' = .BoolV b from Inox.Lowered.vr_bool hvk] at hev
    exact ⟨max fuel B', hev⟩
  have hCS := Inox.Lowered.truthSound_of_truth (CT := Inox.Lowered.DCodes.all) (C := Inox.Lowered.classCodes) hO hTW hF hC hGf hApp hFun.unints_eval
    hFun.unintsT_eval hFun.gfuns_eval hLam hLamC inl_intended hRef hMerge hBase hNT (fun h => nomatch h) hEnv ⟨tyOk_nil _ _, .inl rfl⟩
  have hbl : ∀ e, boolExpr R.funs e = true → ∀ fuel,
      ftruth Inox.Semantics.noGraph O R.program fuel (.Env [] bs) e = .Ok true →
      feval Inox.Semantics.noGraph O R.program fuel (.Env [] bs) e =
        .Ok (.BoolV true) :=
    fun e he _ hf0 => Inox.FMono.ftruth_bool hf0 fun v hv =>
      boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv)
  have hFS := falseSound_of (CT := Inox.Lowered.DCodes.all) (C := Inox.Lowered.classCodes) hO hTW hF hC hGf hApp hFun.unints_eval hFun.unintsT_eval hFun.gfuns_eval
    hLam hLamC inl_intended hRef hMerge hBase hNT (fun h => nomatch h) rfl hCgW (X := Link.exs R) rfl hEnv hW (fun _ _ => .inl rfl)
  have hDS := dataTruthSound_of (CT := Inox.Lowered.DCodes.all) (C := Inox.Lowered.classCodes) hO hTW hF hC hGf hApp hFun.unints_eval hFun.unintsT_eval hFun.gfuns_eval
    hLam hLamC inl_intended hRef hMerge hBase hNT (fun h => nomatch h) rfl
    (upOk_sub hUp (M' := lowM R r L) fun m hm => by
      unfold lowM at hm
      rw [← hLp0] at hm
      exact (List.mem_filter.mp hm).1)
    (fun s Ts s' hm => qdOf_wf hO hD hLrefs s'
      (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
    (wraps_wf hO (progData_programWithR _ _ _ _ _) (hLp0 ▸ hL.wrap))
    rfl hEnv
  have hRS : ∀ {lc n}, RefTruthSound (lowerForallR (L.sig R) lc n) (L.ctx R) O
      R.program (.Env [] bs) (linkIntendedGraph O R L) (linkProgram R r L0) (.Env [] bs') :=
    fun {_ _} => refTruthSound_of (CT := Inox.Lowered.DCodes.all) (C := Inox.Lowered.classCodes) hO hTW hF hC hGf hApp hFun.unints_eval hFun.unintsT_eval hFun.gfuns_eval
      hLam hLamC inl_intended hRef hMerge hBase hNT (fun h => nomatch h) rfl hEnv
  have hIn : ∀ f tps es ps qs b tparams fuel, (L.sig R).inl f = some (ps, .Forall qs b) →
      (L.sig R).inlT f = some tparams → TysAt (L.sig R).tenv tps tps →
      ftruth Inox.Semantics.noGraph O R.program fuel (.Env [] bs) (.FunctionInvocation f tps es) = .Ok true →
      ∃ E m, ftruth Inox.Semantics.noGraph O R.program m E (.Forall qs b) = .Ok true ∧
        Inox.Lowered.TruthSound ((L.sig R).at (tparams.zip tps)) (inlineCtx (L.ctx R) ps es) O
          R.program E (linkIntendedGraph O R L) (linkProgram R r L0) (.Env [] bs') ∧
        (((L.sig R).at (tparams.zip tps)).tenv = [] →
          Inox.Lowered.DataTruthSound ((L.sig R).at (tparams.zip tps)) (lowM R r L)
            (inlineCtx (L.ctx R) ps es) O R.program E (linkIntendedGraph O R L) (linkProgram R r L0) (.Env [] bs') ∧
          Inox.Lowered.RefTruthSound (lowerForallR ((L.sig R).at (tparams.zip tps)) L.lamCode 1000)
            (inlineCtx (L.ctx R) ps es) O R.program E (linkIntendedGraph O R L) (linkProgram R r L0) (.Env [] bs')) ∧
        Inox.Lowered.LowSound ((L.sig R).at (tparams.zip tps)) (inlineCtx (L.ctx R) ps es) O
          R.program E (linkIntendedGraph O R L) (linkProgram R r L0) (.Env [] bs') ∧
        (∀ e, boolExpr R.funs e = true → ∀ fuel,
          ftruth Inox.Semantics.noGraph O R.program fuel E e = .Ok true →
          feval Inox.Semantics.noGraph O R.program fuel E e = .Ok (.BoolV true)) := by
    intro f tps es ps qs b tparams fuel hf ht hθ he
    obtain ⟨bs2, m, hE2, hTy2, hb⟩ := Inox.Lowered.inline_env inl_intended hO hNT hf ht hθ
      (by simp [Inox.FMono.propForm]) hEnv (tyOk_nil _ _) he
    refine ⟨_, m, hb, ?_, ?_, ?_, ?_⟩
    · exact Inox.Lowered.truthSound_at (CT := Inox.Lowered.DCodes.all) (C := Inox.Lowered.classCodes) hO hTW hF hC hGf hApp hFun.unints_eval hFun.unintsT_eval hFun.gfuns_eval hLam hLamC
        inl_intended hRef hMerge hBase hNT (fun h => nomatch h) hE2 hTy2
    · intro hz
      have hz' : tparams.zip tps = [] := hz
      have hbt : bind_types tparams tps (env_types (.Env [] bs)) = [] := by
        cases tparams with
        | nil => simp [bind_types]
        | cons _ _ => cases tps with
          | nil => simp [bind_types]
          | cons _ _ => simp at hz'
      rw [hbt] at hE2 ⊢
      rw [hz', Inox.Lowered.LSig.at_self _ rfl]
      refine ⟨?_, ?_⟩
      · have hUp' := (upOk_sub hUp (M' := lowM R r L) fun m hm => by
            unfold lowM at hm
            rw [← hLp0] at hm
            exact (List.mem_filter.mp hm).1)
        have hQd : ∀ s Ts s', (s, Ts, s') ∈ lowM R r L → ∀ E v,
                  O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])) := (fun s Ts s' hm => qdOf_wf hO hD hLrefs s'
            (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
        exact dataTruthSound_of (CT := Inox.Lowered.DCodes.all) (C := Inox.Lowered.classCodes) hO hTW hF hC hGf hApp hFun.unints_eval hFun.unintsT_eval hFun.gfuns_eval hLam hLamC
          inl_intended hRef hMerge hBase hNT (fun h => nomatch h) rfl hUp' hQd
          (wraps_wf hO (progData_programWithR _ _ _ _ _) (hLp0 ▸ hL.wrap)) rfl hE2
      · exact refTruthSound_of (CT := Inox.Lowered.DCodes.all) (C := Inox.Lowered.classCodes) hO hTW hF hC hGf hApp hFun.unints_eval hFun.unintsT_eval hFun.gfuns_eval hLam hLamC
          inl_intended hRef hMerge hBase hNT (fun h => nomatch h) rfl hE2
    · intro e e' h fuel b0 hv
      obtain ⟨-, v', hvk, B', -, hev⟩ := Inox.Lowered.lowers_eval (CT := Inox.Lowered.DCodes.all) (C := Inox.Lowered.classCodes) hO hTW hF hC hGf hApp hFun.unints_eval
        hFun.unintsT_eval hFun.gfuns_eval hLam hLamC inl_intended hRef hMerge hBase hNT (fun h => nomatch h) fuel.toNat h _ _ _ hE2 hTy2
        fuel (Int.self_le_toNat fuel) _ hv
      rw [show v' = .BoolV b0 from Inox.Lowered.vr_bool hvk] at hev
      exact ⟨max fuel B', hev⟩
    · exact fun e he _ hf0 => Inox.FMono.ftruth_bool hf0 fun v hv =>
        boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv)
  have hSol : ∀ q' ∈ Inox.Bridge.queryOf r.tuples (Inox.Bridge.appIds r) r.query,
      ∃ N : ℤ, ftruth (linkIntendedGraph O R L) O (linkProgram R r L0) N
        (.Env [] bs') q' = .Ok true ∨
      feval (linkIntendedGraph O R L) O (linkProgram R r L0) N
        (.Env [] bs') q' = .Ok (.BoolV true) := by
    intro q' hq'
    have hqa := hqArms q' hq'
    unfold lowerExLit at hqa
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hqa
    rcases hqa with (hlowC | ⟨hph, hlowEx⟩) | hlit
    · simp only [lowerOk] at hlowC
      split at hlowC
      · next c' hc' =>
        cases Inox.Lowered.exprEq_eq _ _ _ hlowC
        refine (fun ⟨N, hN⟩ => ⟨N, .inl (Inox.FMono.ftruth_of_bool (hN N (le_refl _)))⟩)
          (hLS q' ?_)
        have hX : ∀ c ∈ (lowerInputs R).head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) →
            Inox.Lowered.NegIn (Link.exs R) e := by
          intro c hc e he
          rw [lowerInputs_head] at hc
          have hcR := List.mem_of_mem_head? hc
          refine ⟨fun qs b h => ?_, fun f tps es h => ?_⟩ <;>
          · subst h
            refine List.mem_flatMap.mpr ⟨c, hcR, ?_⟩
            rcases he with rfl | ⟨es, rfl, he⟩
            · simp [topEx]
            · simp only [topEx, List.mem_flatMap]
              exact ⟨_, he, by simp [topEx]⟩
        exact Inox.Lowered.lowerC_eval hO hLow hCS hDS (Inox.Lowered.splitRf_sound hO hCS (fun _ => hDS) hRS hLow hTW hbl)
          (Inox.Lowered.callRc_sound hO hTW hIn)
          hbl hFS hX hc'
          (fun p hp => hFin p (List.mem_of_mem_head? (by rwa [lowerInputs_head] at hp))) fun p hp => by
          rcases List.mem_append.mp hp with hp | hp
          · exact ⟨Nt0, hNt0 p hp Nt0 (Int.le_refl _)⟩
          · obtain ⟨hpt, hpb⟩ := lowerInputs_tail hp
            obtain ⟨f0, hf0⟩ := hFin p (List.mem_of_mem_tail hpt)
            exact ⟨f0, hbl p hpb f0 hf0⟩
      · cases hlowC
    · simp only [lowerExOk] at hlowEx
      split at hlowEx
      · next c' hc' =>
        cases Inox.Lowered.exprEq_eq _ _ _ hlowEx
        refine (fun ⟨N, hN⟩ => ⟨N, .inl (Inox.FMono.ftruth_of_bool (hN N (le_refl _)))⟩)
          (hLS q' ?_)
        exact Inox.Lowered.lowerCEx_eval hO hLow hCS hDS (Inox.Lowered.splitRf_sound hO hCS (fun _ => hDS) hRS hLow hTW hbl)
          (Inox.Lowered.callRc_sound hO hTW hIn)
          hbl hFS (by rw [lowerInputs_head]; exact propInHeadCheck_sound hph) hc'
          (fun p hp => hFin p (List.mem_of_mem_head? (by rwa [lowerInputs_head] at hp))) fun p hp => by
          rcases List.mem_append.mp hp with hp | hp
          · exact ⟨Nt0, hNt0 p hp Nt0 (Int.le_refl _)⟩
          · obtain ⟨hpt, hpb⟩ := lowerInputs_tail hp
            obtain ⟨f0, hf0⟩ := hFin p (List.mem_of_mem_tail hpt)
            exact ⟨f0, hbl p hpb f0 hf0⟩
      · cases hlowEx
    · have hlv : ∀ y, (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns)
          (Inox.Bridge.sigsR r) r.query).any (·.1 == y) = true →
          L.pre y = none → (L.wkeys R).lookup y = none →
          (match (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns)
              (Inox.Bridge.sigsR r) r.query).lookup y with
            | some .BooleanType => true | _ => false) = true →
          (.Variable y ∈ Inox.Bridge.queryOf r.tuples (Inox.Bridge.appIds r) r.query ∨
            .Not (.Variable y) ∈ Inox.Bridge.queryOf r.tuples (Inox.Bridge.appIds r) r.query) →
          Inox.Semantics.lookup_var (Inox.Semantics.env_vars (.Env [] bs')) y =
            .Ok (.BoolV (!negated (Inox.Bridge.queryOf r.tuples (Inox.Bridge.appIds r) r.query) y)) := by
        intro y hy hpre hnw hyb hyq
        have hWD : WD y = none := witVal_lit hyq
        have hyI : (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns)
            (Inox.Bridge.sigsR r) r.query).lookup y = some .BooleanType := by
          revert hyb
          cases (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns)
            (Inox.Bridge.sigsR r) r.query).lookup y with
          | none => simp
          | some T => cases T <;> simp
        obtain ⟨⟨y1, T1⟩, hy1, heqy⟩ := List.any_eq_true.mp hy
        simp only [beq_iff_eq] at heqy
        subst heqy
        have hl := hl' y1 (List.mem_map.mpr ⟨(y1, T1), hy1, rfl⟩)
        have hWy := hAWnone y1 hnw
        simp only [g, queryVal, hpre, hWy, hnw, hyI, hWD, Option.getD_none] at hl
        simp only [Inox.Semantics.env_vars, hl]
      unfold litOk at hlit
      split at hlit
      · exact ⟨0, .inr (by simp only [Inox.Semantics.fevalA])⟩
      · next y =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          Option.isNone_iff_eq_none] at hlit
        obtain ⟨⟨⟨⟨hpre, hnw⟩, hy⟩, hn⟩, hyb⟩ := hlit
        exact ⟨0, .inr (by simp only [Inox.Semantics.fevalA, hlv y hy hpre hnw hyb (.inl hq'),
          hn, Bool.not_false])⟩
      · next y =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hlit
        obtain ⟨⟨⟨hpre, hnw⟩, hy⟩, hyb⟩ := hlit
        have hn : negated (Inox.Bridge.queryOf r.tuples (Inox.Bridge.appIds r) r.query) y = true :=
          List.any_eq_true.mpr ⟨_, hq', by simp⟩
        exact ⟨0, .inr (by simp only [Inox.Semantics.fevalA, Inox.Semantics.feval_boolA,
          hlv y hy hpre hnw hyb (.inr hq'), hn, Bool.not_true, Bool.not_false])⟩
      · next y y' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hlit
        obtain ⟨⟨rfl, _⟩, hyT⟩ := hlit
        have hyI : (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns)
            (Inox.Bridge.sigsR r) r.query).lookup y = some .IntegerType := by
          revert hyT
          cases (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns)
            (Inox.Bridge.sigsR r) r.query).lookup y with
          | none => simp
          | some T => cases T <;> simp
        have hvs' := intended_hasV (L0 := L0) hO hTW hsrc hlink hfn hg hpd hRCw hAWty hAWadt
        obtain ⟨jv, hjv, hHasInt⟩ := bind_lookup_typed _ _ bs' hbs' hvs' y .IntegerType hyI
        obtain ⟨j, rfl⟩ : ∃ j : ℤ, jv = .IntV j := by
          cases jv <;> simp [Inox.Bridge.HasV] at hHasInt
          exact ⟨_, rfl⟩
        have hly : feval (linkIntendedGraph O R L) O (linkProgram R r L0) 0 (.Env [] bs')
            (.Variable y) = .Ok (.IntV j) := by
          simp only [Inox.Semantics.fevalA, Inox.Semantics.env_vars, hjv]
        refine ⟨0, .inr ?_⟩
        rw [feval_equals_ok hly hly]
        have hveq : O.value_eq (linkProgram R r L0) 0 (.IntV j) (.IntV j) = .Ok true := by
          rw [hO.value_eq]; simp
        rw [hveq]
      · cases hlit
  have hvs' := intended_hasV (L0 := L0) hO hTW hsrc hlink hfn hg hpd hRCw hAWty hAWadt
  exact ⟨_, hEqNone, hFree, hRr, hNA,
    fun _ => List.Forall₂.imp (fun _ _ ht => hTQ.det hO (q := .has_type _ _ _ _) ht) hvsT',
    fun bs0 hbs0 => by
      rw [List.isEmpty_iff.mp hRa]
      exact Inox.Bridge.raOk_nil _ _ _ _ _ _,
    fun _ _ hwf => absurd hwf (by simp [hwf0]),
    hvs', bs', hbs', fun q hq => by
      obtain ⟨N, hN⟩ := hSol q hq
      exact ⟨N, .inl (hN.elim id fun hev => Inox.FMono.ftruth_of_bool hev)⟩⟩

end IntendedLinkSemantics

/-! ## Section 4: `IntendedLinkModelBase`, `IntendedLinkModel`, and top-level `no_input_solution_intended_link` -/

section IntendedLinkModel

open Inox.Semantics Inox.Bridge Inox.FEquivalent

section Interps

theorem intendedTg_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    intendedTg { R with interps := is } L = intendedTg R L := rfl

theorem intendedDispCheck_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    intendedDispCheck { R with interps := is } L = intendedDispCheck R L := by
  cases R; rfl

theorem intendedDispPlainCheck_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    intendedDispPlainCheck { R with interps := is } L = intendedDispPlainCheck R L := by
  cases R; rfl

theorem intendedLamsCCheck_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    intendedLamsCCheck { R with interps := is } L = intendedLamsCCheck R L := rfl

theorem dispFreeRetOk_interps (R : InputRead) (is : List Interpretation) (r : Inox.TermSteps)
    (L : Link) :
    dispFreeRetOk { R with interps := is } r L = dispFreeRetOk R r L := rfl

theorem propInHeadCheck_interps (R : InputRead) (is : List Interpretation) :
    propInHeadCheck { R with interps := is } = propInHeadCheck R := rfl

theorem lowerExOk_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (M : List (Id × List Ty × Id)) (q' : Expr) :
    lowerExOk { R with interps := is } L M q' = lowerExOk R L M q' := by
  simp only [lowerExOk, final_interps, sig_interps, ctx_interps, typings_interps]; rfl

theorem lowerExLit_interps (R : InputRead) (is : List Interpretation) (r : Inox.TermSteps)
    (L : Link) (q' : Expr) :
    lowerExLit { R with interps := is } r L q' = lowerExLit R r L q' := by
  unfold lowerExLit
  simp only [lowerOk, wkeys_interps, final_interps, sig_interps, ctx_interps,
    typings_interps, propInHeadCheck_interps, lowerExOk_interps]
  rfl

theorem intendedLinkCheckWith_interps (plain : Bool) (R : InputRead) (is : List Interpretation)
    (r : Inox.TermSteps) (L : Link) :
    intendedLinkCheckWith plain (lowerExLit { R with interps := is } r L)
        { R with interps := is } r L =
      intendedLinkCheckWith plain (lowerExLit R r L) R r L := by
  have hQ : lowerExLit { R with interps := is } r L = lowerExLit R r L := by
    funext q; exact lowerExLit_interps R is r L q
  rw [hQ]
  unfold intendedLinkCheckWith
  have hL : linkCheckWith (lowerExLit R r L) { R with interps := is } r L =
      linkCheckWith (lowerExLit R r L) R r L := by
    unfold linkCheckWith
    simp only [sig_interps, ctx_interps, wkeys_interps, dlc_interps, lp_interps, fb_interps,
      refs_interps, app_interps, instFields_interps, unints_interps, fieldKind_interps]
    rfl
  rw [hL]
  simp only [intendedDispPlainCheck_interps, intendedDispCheck_interps,
    intendedLamsCCheck_interps, dispFreeRetOk_interps, witFlag_interps]
  rfl

theorem intendedLinkCheckAt_interps (R : InputRead) (is : List Interpretation)
    (r : Inox.TermSteps) (L : Link) :
    intendedLinkCheckAt { R with interps := is } r L = intendedLinkCheckAt R r L :=
  intendedLinkCheckWith_interps true R is r L

theorem intendedLinkCheckDomAt_interps (R : InputRead) (is : List Interpretation)
    (r : Inox.TermSteps) (L : Link) :
    intendedLinkCheckDomAt { R with interps := is } r L = intendedLinkCheckDomAt R r L :=
  intendedLinkCheckWith_interps false R is r L

theorem intendedLinkCheck_interps (R : InputRead) (is : List Interpretation)
    (r : Inox.TermSteps) (L : Link) :
    intendedLinkCheck { R with interps := is } r L = intendedLinkCheck R r L := by
  unfold intendedLinkCheck
  simp only [witFlag_interps, withRefs_interps, refsOf_interps, intendedLinkCheckAt_interps]

theorem intendedLinkCheckDom_interps (R : InputRead) (is : List Interpretation)
    (r : Inox.TermSteps) (L : Link) :
    intendedLinkCheckDom { R with interps := is } r L = intendedLinkCheckDom R r L := by
  unfold intendedLinkCheckDom
  simp only [witFlag_interps, withRefs_interps, refsOf_interps, intendedLinkCheckDomAt_interps]

end Interps

/-- Base query-model bundle built over `linkIntendedGraph O R L` with `FRespects` and `AppInj`
discharged automatically. -/
def IntendedLinkModelBaseWith (plain : Bool) (O : Oracle) (R : InputRead) (r : Inox.TermSteps)
    (L0 : Link) (G : Graph) (vs : List Value) : Prop :=
  let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
  Inox.FEquivalent.FRespects G O (linkProgram R r L0) ∧
  (∀ s : Inox.Bridge.Sig, Inox.Rules.AppInj G O (linkProgram R r L0) (dataOf r) s) ∧
  (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
  FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
  RrOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (resultRefsOf R r L0) ∧
  ((resultRefsOf R r L0 ≠ [] ∨ ([] : List Inox.Equation) ≠ []) → NoApp (sigsR r)) ∧
  (L0.fnT.isEmpty = true → List.Forall₂ (fun v T => O.DetC Inox.QEquiv.SQ (.has_type
      (linkProgram R r L0) (Env.Env [] []) v T) true) vs
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    RaOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L0)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
      witFlag R r L0 = true →
    WitsV G O (linkProgram R r L0) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) ∧
  (∃ L, intendedLinkCheckWith plain (lowerExLit R r L) R r L = true ∧
    G = linkIntendedGraph O R L) ∧
  SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (queryOf r.tuples (appIds r) r.query) vs

/-- Plain-domain alias of `IntendedLinkModelBaseWith`. -/
abbrev IntendedLinkModelBase (O : Oracle) (R : InputRead) (r : Inox.TermSteps)
    (L0 : Link) (G : Graph) (vs : List Value) : Prop :=
  IntendedLinkModelBaseWith true O R r L0 G vs

/-- General-domain alias of `IntendedLinkModelBaseWith`. -/
abbrev IntendedLinkModelBaseDom (O : Oracle) (R : InputRead) (r : Inox.TermSteps)
    (L0 : Link) (G : Graph) (vs : List Value) : Prop :=
  IntendedLinkModelBaseWith false O R r L0 G vs

/-- Trusted reached-rules hypothesis parameterized over `intendedLinkCheckWith`. -/
def IntendedInputTrustedWith (plain : Bool) (O : Oracle) (R : InputRead) (r : Inox.TermSteps)
    (L0 : Link) : Prop :=
  let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
  ∀ L, intendedLinkCheckWith plain (lowerExLit R r L) R r L = true →
    TrustedFacts (linkIntendedGraph O R L) O (linkProgram R r L0) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
      (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0)
        L0.fnT.isEmpty (appRefsOf R r L0) [] [] (witFlag R r L0)))

/-- Plain-domain alias of `IntendedInputTrustedWith`. -/
abbrev IntendedInputTrusted (O : Oracle) (R : InputRead) (r : Inox.TermSteps)
    (L0 : Link) : Prop :=
  IntendedInputTrustedWith true O R r L0

/-- General-domain alias of `IntendedInputTrustedWith`. -/
abbrev IntendedInputTrustedDom (O : Oracle) (R : InputRead) (r : Inox.TermSteps)
    (L0 : Link) : Prop :=
  IntendedInputTrustedWith false O R r L0

private theorem factsHoldExcept_true_mono {G2} {cov} :
    ∀ {a ts}, Inox.FactsHoldExcept (fun _ => True) cov a ts →
      Inox.FactsHoldExcept G2 cov a ts
  | _, [], _ => trivial
  | _, _ :: _, ⟨h1, h2⟩ =>
    ⟨h1.elim .inl (fun h => .inr fun M _ hsat => h M trivial hsat), factsHoldExcept_true_mono h2⟩

theorem intendedInputTrusted_of_trusted {plain : Bool} {O : Oracle} {R : InputRead}
    {r : Inox.TermSteps} {L0 : Link}
    (h : ∀ L, intendedLinkCheckWith plain (lowerExLit R r L) R r L = true →
      FactsHoldExcept (fun _ => True)
        (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0)
          L0.fnT.isEmpty (appRefsOf R r L0) [] [] (witFlag R r L0)))
        (Inox.Extend.extend r.base r.fresh) r.facts) :
    IntendedInputTrustedWith plain O R r L0 :=
  fun L hL _ => factsHoldExcept_true_mono (h L hL)

/-- Full intended-model query bundle (including `FactsHoldExcept` for `no_solutionQ_of_reachedTrAt`). -/
def IntendedLinkModel (O : Oracle) (R : InputRead) (r : Inox.TermSteps)
    (L0 : Link) (G : Graph) (vs : List Value) : Prop :=
  let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
  Inox.FEquivalent.FRespects G O (linkProgram R r L0) ∧
  (∀ s : Inox.Bridge.Sig, Inox.Rules.AppInj G O (linkProgram R r L0) (dataOf r) s) ∧
  (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
  FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
  RrOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (resultRefsOf R r L0) ∧
  ((resultRefsOf R r L0 ≠ [] ∨ ([] : List Inox.Equation) ≠ []) → NoApp (sigsR r)) ∧
  (L0.fnT.isEmpty = true → List.Forall₂ (fun v T => O.DetC Inox.QEquiv.SQ (.has_type
      (linkProgram R r L0) (Env.Env [] []) v T) true) vs
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    RaOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L0)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
      witFlag R r L0 = true →
    WitsV G O (linkProgram R r L0) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    FactsHoldExcept (Inox.Rules.RulesGood G O (linkProgram R r L0) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
      (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0)
        L0.fnT.isEmpty (appRefsOf R r L0) [] [] (witFlag R r L0)))
      (Inox.Extend.extend r.base r.fresh) r.facts) ∧
  SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (queryOf r.tuples (appIds r) r.query) vs

private theorem fnTCheck_withRefs (R : InputRead) (r : Inox.TermSteps) (L0 : Link) :
    fnTCheck R r (L0.withRefs R r) = fnTCheck R r L0 := by
  simp only [fnTCheck, Link.withRefs, Link.resultRefs, Link.appRefsC]
  rfl

private theorem intended_link_model_base_at {plain : Bool} {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping)
    {r : Inox.TermSteps} (hsrc : sourceCheck r = true) {R : InputRead} {L0 L : Link}
    (hplain : plainCheck r = true)
    (hlink : intendedLinkCheckWith plain (lowerExLit R r L) R r L = true)
    (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hit : R.InterpsTyped O)
    (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hDom : plain = true ∨ IntendedDomHyps O R L)
    (hFun : IntendedFunHyps O R L) (hCode : IntendedCodeHyps O R L)
    (hUr : L.ur = [] ∨ L.ur = L.refsOf R)
    (hwf0 : witFlag R r L0 = false)
    (hRa0 : (appRefsOf R r L0).isEmpty = true)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFreeEq : freeBodies R r L0 = freeBodies R r L)
    (hLc : (L0.sig R).ctors = (L.sig R).ctors)
    (hLrefs : L0.refinements R = L.refinements R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ) (hLfnT : L0.fnT = L.fnT)
    (hLrr : L0.resultRefs R r = L.resultRefs R r)
    (hLap : ∀ h, L0.appTy R h = L.appTy R h)
    (hLres : ∀ h, L0.resCode h = L.resCode h)
    (hLhs : linkHs R r L0 = linkHs R r L)
    (hInvEq : invLowFn R r L0 = invLowFn R r L)
    (hLτs : L0.τs = L.τs) (hLed : L0.elemData R = L.elemData R)
    (hTyWF : ∀ penv1 penv2 ps qs vs,
      Inox.Equivalent.EV
        (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
        (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types (linkProgram R r L0) penv1 vs ps) →
      O.WF (.params_have_types (linkProgram R r L0) penv2 vs qs)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', IntendedLinkModelBaseWith plain O R r L0 G vs' := by
  intro vs hsol
  let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
  obtain ⟨hlc, hdispP, hLamsC, hDispRet, hLcFree, hRa, hwf, hfn⟩ :=
    intendedLinkCheckWith_parts hlink
  have hDisp : intendedDispCheck R L = true := by
    cases plain
    · simpa using hdispP
    · exact dispCheck_of_dispPlainCheck (by simpa using hdispP)
  have hDom' : IntendedDomHyps O R L ∨ intendedDispPlainCheck R L = true := by
    cases plain
    · rcases hDom with h0 | hdom
      · cases h0
      · exact .inl hdom
    · exact .inr (by simpa using hdispP)
  have hqArms : ∀ q ∈ queryOf r.tuples (appIds r) r.query, lowerExLit R r L q = true :=
    (linkChecks_of hlc).query
  obtain ⟨vs', hEqNone, hFree, hRr, hNA, hT, hRaOk, hWv, hSol⟩ :=
    intended_solutionQ hO hRsp hty hsrc hplain hlc hqArms hDisp hLamsC hDispRet hLcFree
      htyped hft hfnT hfn hRa0 hwf0 hUr hDom' hFun hCode hLp0 hFreeEq hLc hLrefs hLμ hLτ hLfnT
      hLrr hLap hLres hLhs hInvEq hLτs hLed hit hTW hTQ vs hsol
  have hFR := fRespects_intendedGraph_link O hO hRsp hTW hTQ hDisp hLamsC hTyWF
  have hInj := fun s => appInj_intendedGraph_link (D := dataOf r) O hO hRsp hTW hTQ hDisp hLamsC hTyWF s
  exact ⟨linkIntendedGraph O R L, vs', hFR, hInj, hEqNone, hFree, hRr, hNA, hT, hRaOk, hWv,
    ⟨L, hlink, rfl⟩, hSol⟩

/-- Intended-model link bridge (general-domain variant) over `intendedLinkCheckDom`:
produces `IntendedLinkModelBaseDom` under `G := linkIntendedGraph O R L` with `FRespects` and
`AppInj` discharged via `NoExt (linkProgram R r L0)` and `hTyWF`. -/
theorem intended_link_model_base_dom {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping) {r : Inox.TermSteps}
    (hsrc : sourceCheck r = true) {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (hlink : intendedLinkCheckDom R r L0 = true)
    (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true) (hfnT : fnTCheck R r L0 = true)
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hDom : IntendedDomHyps O R L0) (hFun : IntendedFunHyps O R L0)
    (hCode : IntendedCodeHyps O R L0)
    (hTyWF : ∀ penv1 penv2 ps qs vs,
      Inox.Equivalent.EV
        (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
        (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types (linkProgram R r L0) penv1 vs ps) →
      O.WF (.params_have_types (linkProgram R r L0) penv2 vs qs)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', IntendedLinkModelBaseDom O R r L0 G vs' := by
  rcases intendedLinkCheckDom_cases hlink with
      ⟨hwf0, hAt | ⟨-, hAt⟩⟩
  · exact intended_link_model_base_at hO hRsp hty hsrc hplain hAt htyped hft hfnT hit hTW hTQ
      (.inr (intendedDomHyps_of_withUr hDom)) (intendedFunHyps_of_withUr hFun)
      (intendedCodeHyps_of_withUr hCode) (.inl rfl) hwf0
      (intendedLinkCheckWith_parts hAt).2.2.2.2.2.1 rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl hTyWF
  · have hfb : freeBodies R r L0 = freeBodies R r (L0.withRefs R r) := by
      simp [Link.withRefs, freeBodies, freeBody]
    have hlp : linkProgram R r L0 = linkProgram R r (L0.withRefs R r) := by
      unfold linkProgram; rw [← withRefs_refinements L0, ← hfb]
    have hRa0 : (appRefsOf R r L0).isEmpty = true := by
      simpa [appRefsOf, withRefs_appRefs] using
        (intendedLinkCheckWith_parts hAt).2.2.2.2.2.1
    exact intended_link_model_base_at hO hRsp hty hsrc hplain hAt htyped hft
      (by simpa [fnTCheck_withRefs] using hfnT) hit hTW hTQ
      (.inr (intendedDomHyps_of_withRefs hDom)) (intendedFunHyps_of_withRefs hFun)
      (intendedCodeHyps_of_withRefs hCode) (.inr (withRefs_ur L0)) hwf0 hRa0 hlp hfb rfl
      (withRefs_refinements L0).symm rfl rfl rfl (withRefs_resultRefs L0).symm
      (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl hTyWF

/-- Intended-model link bridge (plain-domain variant) over `intendedLinkCheck`:
parallel to `input_link_model_base`, producing `IntendedLinkModelBase` under
`G := linkIntendedGraph O R L` with `FRespects` and `AppInj` discharged (`ExtRespects` via
`NoExt (linkProgram R r L0)`, `TypesRespect` via `typesRespect_of_oracle` and `hTyWF`). -/
theorem intended_link_model_base {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping) {r : Inox.TermSteps}
    (hsrc : sourceCheck r = true) {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (hlink : intendedLinkCheck R r L0 = true)
    (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true) (hfnT : fnTCheck R r L0 = true)
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hFun : IntendedFunHyps O R L0) (hCode : IntendedCodeHyps O R L0)
    (hTyWF : ∀ penv1 penv2 ps qs vs,
      Inox.Equivalent.EV
        (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
        (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types (linkProgram R r L0) penv1 vs ps) →
      O.WF (.params_have_types (linkProgram R r L0) penv2 vs qs)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', IntendedLinkModelBase O R r L0 G vs' := by
  rcases intendedLinkCheck_cases hlink with ⟨hwf0, hAt | ⟨-, hAt⟩⟩
  · exact intended_link_model_base_at hO hRsp hty hsrc hplain hAt htyped hft hfnT hit hTW hTQ
      (.inl rfl) (intendedFunHyps_of_withUr hFun) (intendedCodeHyps_of_withUr hCode)
      (.inl rfl) hwf0 (intendedLinkCheckWith_parts hAt).2.2.2.2.2.1 rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl hTyWF
  · have hfb : freeBodies R r L0 = freeBodies R r (L0.withRefs R r) := by
      simp [Link.withRefs, freeBodies, freeBody]
    have hlp : linkProgram R r L0 = linkProgram R r (L0.withRefs R r) := by
      unfold linkProgram; rw [← withRefs_refinements L0, ← hfb]
    have hRa0 : (appRefsOf R r L0).isEmpty = true := by
      simpa [appRefsOf, withRefs_appRefs] using
        (intendedLinkCheckWith_parts hAt).2.2.2.2.2.1
    exact intended_link_model_base_at hO hRsp hty hsrc hplain hAt htyped hft
      (by simpa [fnTCheck_withRefs] using hfnT) hit hTW hTQ
      (.inl rfl) (intendedFunHyps_of_withRefs hFun) (intendedCodeHyps_of_withRefs hCode)
      (.inr (withRefs_ur L0)) hwf0 hRa0 hlp hfb rfl
      (withRefs_refinements L0).symm rfl rfl rfl (withRefs_resultRefs L0).symm
      (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl hTyWF

/-- `intended_link_model_base` under `QEquiv.SQ`-invariance of `O.WF` (`fRespects_intendedGraph_sq_link`). -/
theorem intended_link_model_base_sq {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping) {r : Inox.TermSteps}
    (hsrc : sourceCheck r = true) {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (hlink : intendedLinkCheck R r L0 = true)
    (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true) (hfnT : fnTCheck R r L0 = true)
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hFun : IntendedFunHyps O R L0) (hCode : IntendedCodeHyps O R L0)
    (hSQ : ∀ q q', Inox.QEquiv.SQ q q' → O.WF q → O.WF q') :
    ∀ vs, InputSolution O R vs → ∃ G vs', IntendedLinkModelBase O R r L0 G vs' :=
  intended_link_model_base hO hRsp hty hsrc hplain hlink htyped hft hfnT hit hTW hTQ hFun hCode
    (fun penv1 penv2 ps qs vs h hwf =>
      (Inox.Rules.typesRespect_of_sq hTQ hSQ penv1 penv2 ps qs vs h).1 hwf)

/-- First-order / empty higher-order specialization of `intended_link_model_base`:
discharges `IntendedFunHyps` and `IntendedCodeHyps` automatically when `L0.lc`, `L0.υ`, `L0.lm`,
`L0.ψ`, `L0.ψr`, `L0.wa` are empty (`gt` is forced empty by `gt_nil_of_fnT_empty`). -/
theorem intended_link_model_base_empty {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping) {r : Inox.TermSteps}
    (hsrc : sourceCheck r = true) {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (hlink : intendedLinkCheck R r L0 = true)
    (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true) (hfnT : fnTCheck R r L0 = true)
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hlc : L0.lc = []) (hυ : L0.υ = []) (hlm : L0.lm = []) (hgf : L0.gf = [])
    (hψ : L0.ψ = []) (hψr : L0.ψr = []) (hwa : L0.wa = [])
    (hTyWF : ∀ penv1 penv2 ps qs vs,
      Inox.Equivalent.EV
        (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
        (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types (linkProgram R r L0) penv1 vs ps) →
      O.WF (.params_have_types (linkProgram R r L0) penv2 vs qs)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', IntendedLinkModelBase O R r L0 G vs' := by
  have hLfn : L0.fnT.isEmpty = true := by
    rcases intendedLinkCheck_cases hlink with ⟨_, hAt | ⟨-, hAt⟩⟩ <;>
      exact (intendedLinkCheckWith_parts hAt).2.2.2.2.2.2.2
  have hgt : ∀ p ∈ L0.gt, gtCheck R r L0 p = true := by
    rcases intendedLinkCheck_cases hlink with ⟨_, hAt | ⟨-, hAt⟩⟩
    · exact (linkChecks_of (intendedLinkCheckWith_parts hAt).1).gt
    · exact (linkChecks_of (intendedLinkCheckWith_parts hAt).1).gt
  exact intended_link_model_base hO hRsp hty hsrc hplain hlink htyped hft hfnT hit hTW hTQ
    (IntendedFunHyps.empty hlc hυ hlm hgf)
    (IntendedCodeHyps.of_fnT_empty hLfn hfnT hgt hψ hψr hwa) hTyWF

theorem intended_link_model_with {plain : Bool} {O : Oracle}
    (htrustF : IntendedInputTrustedWith plain O R r L0)
    (hBase : ∀ vs, InputSolution O R vs → ∃ G vs', IntendedLinkModelBaseWith plain O R r L0 G vs') :
    ∀ vs, InputSolution O R vs → ∃ G vs', IntendedLinkModel O R r L0 G vs' := by
  intro vs hsol
  let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
  obtain ⟨_, vs', hFR, hInj, hG, hU, hRr, hNA, hT, hRa, hWv, ⟨L, hlinkL, rfl⟩, hS⟩ := hBase vs hsol
  exact ⟨linkIntendedGraph O R L, vs', hFR, hInj, hG, hU, hRr, hNA, hT, hRa, hWv,
    fun bs _ => htrustF L hlinkL bs, hS⟩

theorem intended_link_model {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping) {r : Inox.TermSteps}
    (hsrc : sourceCheck r = true) {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (htrustF : IntendedInputTrusted O R r L0)
    (hlink : intendedLinkCheck R r L0 = true)
    (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true) (hfnT : fnTCheck R r L0 = true)
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hFun : IntendedFunHyps O R L0) (hCode : IntendedCodeHyps O R L0)
    (hTyWF : ∀ penv1 penv2 ps qs vs,
      Inox.Equivalent.EV
        (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
        (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types (linkProgram R r L0) penv1 vs ps) →
      O.WF (.params_have_types (linkProgram R r L0) penv2 vs qs)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', IntendedLinkModel O R r L0 G vs' :=
  intended_link_model_with htrustF
    (intended_link_model_base hO hRsp hty hsrc hplain hlink htyped hft hfnT hit hTW hTQ
      hFun hCode hTyWF)

theorem intended_link_model_dom {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping) {r : Inox.TermSteps}
    (hsrc : sourceCheck r = true) {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (htrustF : IntendedInputTrustedDom O R r L0)
    (hlink : intendedLinkCheckDom R r L0 = true)
    (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true) (hfnT : fnTCheck R r L0 = true)
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hDom : IntendedDomHyps O R L0) (hFun : IntendedFunHyps O R L0)
    (hCode : IntendedCodeHyps O R L0)
    (hTyWF : ∀ penv1 penv2 ps qs vs,
      Inox.Equivalent.EV
        (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
        (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types (linkProgram R r L0) penv1 vs ps) →
      O.WF (.params_have_types (linkProgram R r L0) penv2 vs qs)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', IntendedLinkModel O R r L0 G vs' :=
  intended_link_model_with htrustF
    (intended_link_model_base_dom hO hRsp hty hsrc hplain hlink htyped hft hfnT hit hTW hTQ
      hDom hFun hCode hTyWF)

theorem no_input_solution_intended_link_atTr {plain : Bool} {O : Oracle} (sound : LogosSound)
    (hO : O.Sound) (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp}
    {checked : Inox.Checked} {r : Inox.TermSteps}
    (hAccept : Inox.accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    (htrustF : IntendedInputTrustedWith plain O R r L0)
    (hBase : ∀ vs, InputSolution O R vs → ∃ G vs', IntendedLinkModelBaseWith plain O R r L0 G vs')
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
  obtain ⟨G, vs', _, _, hG, hU, hRr, hNA, hT, hRa, hWv, hF, hS⟩ :=
    intended_link_model_with htrustF hBase vs hsol
  exact Inox.Bridge.no_solutionQ_of_reachedTrAt (Rf := L0.refinements R) (Rr := resultRefsOf R r L0)
    (typed := L0.fnT.isEmpty) (Ra := appRefsOf R r L0) (Ls := []) (wit := witFlag R r L0) sound hO
    hTQ hty hAccept hr hcheck htrust hsrc hapart (by simp [propsOk, hplain]) hG hU hRr hNA
    (Inox.Bridge.guardsOk_steps hr) vs' hT hRa
    (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h) hWv hF hS

private theorem no_input_solution_intended_link_core_at {plain : Bool} {O : Oracle}
    (sound : LogosSound) (hO : O.Sound) (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : Inox.TermSteps}
    (hAccept : Inox.accept certificate = .ok checked) {tups : List SmtEval.native_String}
    {fns : FnHints} (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 L : Link}
    (hreached : reachedCheckU r (L0.refinements R) (resultRefsOf R r L0) L0.fnT.isEmpty
      (appRefsOf R r L0) [] [] (witFlag R r L0) = true) (hplain : plainCheck r = true)
    (hlink : intendedLinkCheckWith plain (lowerExLit R r L) R r L = true)
    (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hDom : plain = true ∨ IntendedDomHyps O R L)
    (hFun : IntendedFunHyps O R L) (hCode : IntendedCodeHyps O R L)
    (hUr : L.ur = [] ∨ L.ur = L.refsOf R) (hwf0 : witFlag R r L0 = false)
    (hRa0 : (appRefsOf R r L0).isEmpty = true)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFreeEq : freeBodies R r L0 = freeBodies R r L)
    (hLc : (L0.sig R).ctors = (L.sig R).ctors)
    (hLrefs : L0.refinements R = L.refinements R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ) (hLfnT : L0.fnT = L.fnT)
    (hLrr : L0.resultRefs R r = L.resultRefs R r)
    (hLap : ∀ h, L0.appTy R h = L.appTy R h)
    (hLres : ∀ h, L0.resCode h = L.resCode h)
    (hLhs : linkHs R r L0 = linkHs R r L)
    (hInvEq : invLowFn R r L0 = invLowFn R r L)
    (hLτs : L0.τs = L.τs) (hLed : L0.elemData R = L.elemData R) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  obtain ⟨hlc, hdispP, hLamsC, hDispRet, hLcFree, _, _, hfn⟩ :=
    intendedLinkCheckWith_parts hlink
  have hDisp : intendedDispCheck R L = true := by
    cases plain
    · simpa using hdispP
    · exact dispCheck_of_dispPlainCheck (by simpa using hdispP)
  have hDom' : IntendedDomHyps O R L ∨ intendedDispPlainCheck R L = true := by
    cases plain
    · rcases hDom with h0 | hdom
      · cases h0
      · exact .inl hdom
    · exact .inr (by simpa using hdispP)
  have hqArms : ∀ q ∈ queryOf r.tuples (appIds r) r.query, lowerExLit R r L q = true :=
    (linkChecks_of hlc).query
  let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L0)
  obtain ⟨vs', hEqNone, hFree, hRr, hNA, hT, hRaOk, hWv, hSol⟩ :=
    intended_solutionQ hO hRsp hty hsrc hplain hlc hqArms hDisp hLamsC hDispRet hLcFree
      htyped hft hfnT hfn hRa0 hwf0 hUr hDom' hFun hCode hLp0 hFreeEq hLc hLrefs hLμ hLτ hLfnT
      hLrr hLap hLres hLhs hInvEq hLτs hLed hit hTW hTQ vs hsol
  simp only [reachedCheckU, Bool.and_eq_true] at hreached
  have hFacts : ∀ bs,
      bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
      FactsHoldExcept (Inox.Rules.RulesGood (linkIntendedGraph O R L) O (linkProgram R r L0)
        (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (Env.Env [] bs) r)
        (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0)
          L0.fnT.isEmpty (appRefsOf R r L0) [] [] (witFlag R r L0)))
        (Inox.Extend.extend r.base r.fresh) r.facts :=
    fun _ _ => factsHoldExcept_of_all (Inox.Rules.all_coveredMix hreached.2)
  exact Inox.Bridge.no_solutionQ_of_reachedTrAt (Rf := L0.refinements R) (Rr := resultRefsOf R r L0)
    (typed := L0.fnT.isEmpty) (Ra := appRefsOf R r L0) (Ls := []) (wit := witFlag R r L0) sound hO
    hTQ hty hAccept hr hcheck htrust hsrc hreached.1.1 (by simp [propsOk, hplain]) hEqNone hFree hRr hNA
    (Inox.Bridge.guardsOk_steps hr) vs' hT hRaOk (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    hWv hFacts hSol

theorem no_input_solution_intended_link_at {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : Inox.TermSteps}
    (hAccept : Inox.accept certificate = .ok checked) {tups : List SmtEval.native_String}
    {fns : FnHints} (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) [] [] (witFlag R r L) = true) (hplain : plainCheck r = true)
    (hlink : intendedLinkCheck R r L = true) (htyped : typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L))
    (hFun : IntendedFunHyps O R L) (hCode : IntendedCodeHyps O R L) :
    ∀ vs, ¬ InputSolution O R vs := by
  rcases intendedLinkCheck_cases hlink with ⟨hwf0, hAt | ⟨-, hAt⟩⟩
  · exact no_input_solution_intended_link_core_at sound hO hRsp hty hAccept hr hcheck htrust hsrc
      hreached hplain hAt htyped hft hfnT hit hTW hTQ (.inl rfl)
      (intendedFunHyps_of_withUr hFun) (intendedCodeHyps_of_withUr hCode) (.inl rfl) hwf0
      (intendedLinkCheckWith_parts hAt).2.2.2.2.2.1 rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl
  · have hfb : freeBodies R r L = freeBodies R r (L.withRefs R r) := by
      simp [Link.withRefs, freeBodies, freeBody]
    have hlp : linkProgram R r L = linkProgram R r (L.withRefs R r) := by
      unfold linkProgram; rw [← withRefs_refinements L, ← hfb]
    have hRa0 : (appRefsOf R r L).isEmpty = true := by
      simpa [appRefsOf, withRefs_appRefs] using
        (intendedLinkCheckWith_parts hAt).2.2.2.2.2.1
    exact no_input_solution_intended_link_core_at sound hO hRsp hty hAccept hr hcheck htrust hsrc
      hreached hplain hAt htyped hft (by simpa [fnTCheck_withRefs] using hfnT) hit hTW hTQ (.inl rfl)
      (intendedFunHyps_of_withRefs hFun) (intendedCodeHyps_of_withRefs hCode) (.inr (withRefs_ur L))
      hwf0 hRa0 hlp hfb rfl (withRefs_refinements L).symm rfl rfl rfl (withRefs_resultRefs L).symm
      (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl

theorem no_input_solution_intended_link_dom_at {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : Inox.TermSteps}
    (hAccept : Inox.accept certificate = .ok checked) {tups : List SmtEval.native_String}
    {fns : FnHints} (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) [] [] (witFlag R r L) = true) (hplain : plainCheck r = true)
    (hlink : intendedLinkCheckDom R r L = true) (htyped : typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L))
    (hDom : IntendedDomHyps O R L) (hFun : IntendedFunHyps O R L) (hCode : IntendedCodeHyps O R L) :
    ∀ vs, ¬ InputSolution O R vs := by
  rcases intendedLinkCheckDom_cases hlink with ⟨hwf0, hAt | ⟨-, hAt⟩⟩
  · exact no_input_solution_intended_link_core_at sound hO hRsp hty hAccept hr hcheck htrust hsrc
      hreached hplain hAt htyped hft hfnT hit hTW hTQ (.inr (intendedDomHyps_of_withUr hDom))
      (intendedFunHyps_of_withUr hFun) (intendedCodeHyps_of_withUr hCode) (.inl rfl) hwf0
      (intendedLinkCheckWith_parts hAt).2.2.2.2.2.1 rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl
  · have hfb : freeBodies R r L = freeBodies R r (L.withRefs R r) := by
      simp [Link.withRefs, freeBodies, freeBody]
    have hlp : linkProgram R r L = linkProgram R r (L.withRefs R r) := by
      unfold linkProgram; rw [← withRefs_refinements L, ← hfb]
    have hRa0 : (appRefsOf R r L).isEmpty = true := by
      simpa [appRefsOf, withRefs_appRefs] using
        (intendedLinkCheckWith_parts hAt).2.2.2.2.2.1
    exact no_input_solution_intended_link_core_at sound hO hRsp hty hAccept hr hcheck htrust hsrc
      hreached hplain hAt htyped hft (by simpa [fnTCheck_withRefs] using hfnT) hit hTW hTQ
      (.inr (intendedDomHyps_of_withRefs hDom)) (intendedFunHyps_of_withRefs hFun)
      (intendedCodeHyps_of_withRefs hCode) (.inr (withRefs_ur L)) hwf0 hRa0 hlp hfb rfl
      (withRefs_refinements L).symm rfl rfl rfl (withRefs_resultRefs L).symm
      (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl

/-- Top-level intended-model link theorem (`plain`-domain): under computable `intendedLinkCheck`
(and `reachedCheckU`/`plainCheck`/`typedCheck`/`fnTCheck`), no input interpretation satisfying
`InterpsTyped O { R with interps := is }` yields an `InputSolution`. -/
theorem no_input_solution_intended_link {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : Inox.TermSteps}
    (hAccept : Inox.accept certificate = .ok checked) {tups : List SmtEval.native_String}
    {fns : FnHints} (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) [] [] (witFlag R r L) = true) (hplain : plainCheck r = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : intendedLinkCheck R r L = true) (htyped : typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hFun : ∀ is : List Interpretation, InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program → IntendedFunHyps O { R with interps := is } L)
    (hCode : ∀ is : List Interpretation, InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program → IntendedCodeHyps O { R with interps := is } L) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  have e1 : reachedCheckU r (L.refinements { R with interps := is })
      (resultRefsOf { R with interps := is } r L) L.fnT.isEmpty
      (appRefsOf { R with interps := is } r L) [] [] (witFlag { R with interps := is } r L) =
      reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) [] [] (witFlag R r L) := by
    rw [refs_interps, witFlag_interps]; rfl
  have e2 : intendedLinkCheck { R with interps := is } r L = intendedLinkCheck R r L :=
    intendedLinkCheck_interps R is r L
  have e3 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps]
  have e4 : { R with interps := is }.funTysOk = R.funTysOk := rfl
  have e5 : fnTCheck { R with interps := is } r L = fnTCheck R r L := fnTCheck_interps R is r L
  exact no_input_solution_intended_link_at sound hO hRsp hty hAccept hr hcheck htrust hsrc L
    (by rw [e1]; exact hreached) hplain (by rw [e2]; exact hlink) (by rw [e3]; exact htyped)
    (by rw [e4]; exact hft) (by rw [e5]; exact hfnT) hit hTW
    (by rw [lp_interps]; exact hTQ) (hFun is hit hTW) (hCode is hit hTW)

/-- General-domain variant of `no_input_solution_intended_link` using `intendedLinkCheckDom`
and an explicit `IntendedDomHyps` hypothesis. -/
theorem no_input_solution_intended_link_dom {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : Inox.TermSteps}
    (hAccept : Inox.accept certificate = .ok checked) {tups : List SmtEval.native_String}
    {fns : FnHints} (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) [] [] (witFlag R r L) = true) (hplain : plainCheck r = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : intendedLinkCheckDom R r L = true) (htyped : typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hDom : ∀ is : List Interpretation, InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program → IntendedDomHyps O { R with interps := is } L)
    (hFun : ∀ is : List Interpretation, InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program → IntendedFunHyps O { R with interps := is } L)
    (hCode : ∀ is : List Interpretation, InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program → IntendedCodeHyps O { R with interps := is } L) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  have e1 : reachedCheckU r (L.refinements { R with interps := is })
      (resultRefsOf { R with interps := is } r L) L.fnT.isEmpty
      (appRefsOf { R with interps := is } r L) [] [] (witFlag { R with interps := is } r L) =
      reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) [] [] (witFlag R r L) := by
    rw [refs_interps, witFlag_interps]; rfl
  have e2 : intendedLinkCheckDom { R with interps := is } r L = intendedLinkCheckDom R r L :=
    intendedLinkCheckDom_interps R is r L
  have e3 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps]
  have e4 : { R with interps := is }.funTysOk = R.funTysOk := rfl
  have e5 : fnTCheck { R with interps := is } r L = fnTCheck R r L := fnTCheck_interps R is r L
  exact no_input_solution_intended_link_dom_at sound hO hRsp hty hAccept hr hcheck htrust hsrc L
    (by rw [e1]; exact hreached) hplain (by rw [e2]; exact hlink) (by rw [e3]; exact htyped)
    (by rw [e4]; exact hft) (by rw [e5]; exact hfnT) hit hTW
    (by rw [lp_interps]; exact hTQ) (hDom is hit hTW) (hFun is hit hTW) (hCode is hit hTW)

/-- First-order / empty higher-order top-level theorem over `intendedLinkCheck`:
automatically discharges `IntendedFunHyps` and `IntendedCodeHyps` when `L.lc`, `L.υ`, `L.lm`,
`L.ψ`, `L.ψr`, `L.wa` are empty. -/
theorem no_input_solution_intended_link_empty {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : Inox.TermSteps}
    (hAccept : Inox.accept certificate = .ok checked) {tups : List SmtEval.native_String}
    {fns : FnHints} (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) [] [] (witFlag R r L) = true) (hplain : plainCheck r = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : intendedLinkCheck R r L = true) (htyped : typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hlc : L.lc = []) (hυ : L.υ = []) (hlm : L.lm = []) (hgf : L.gf = [])
    (hψ : L.ψ = []) (hψr : L.ψr = []) (hwa : L.wa = []) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  have hLfn : L.fnT.isEmpty = true := by
    rcases intendedLinkCheck_cases hlink with ⟨_, hAt | ⟨-, hAt⟩⟩ <;>
      exact (intendedLinkCheckWith_parts hAt).2.2.2.2.2.2.2
  have hgt : ∀ p ∈ L.gt, gtCheck R r L p = true := by
    rcases intendedLinkCheck_cases hlink with ⟨_, hAt | ⟨-, hAt⟩⟩
    · exact (linkChecks_of (intendedLinkCheckWith_parts hAt).1).gt
    · exact (linkChecks_of (intendedLinkCheckWith_parts hAt).1).gt
  exact no_input_solution_intended_link sound hO hRsp hty hAccept hr hcheck htrust hsrc L
    hreached hplain _hR hlink htyped hft hfnT hTQ
    (fun _ _ _ => IntendedFunHyps.empty hlc hυ hlm hgf)
    (fun _ _ _ => IntendedCodeHyps.of_fnT_empty hLfn hfnT hgt hψ hψr hwa)

/-- Closed `Oracle.intended.extVariant` specialization of `no_input_solution_intended_link`:
discharges all oracle hypotheses (`O.Sound`, `O.Respects`, `O.TypingWF`)
automatically. -/
theorem no_input_solution_intended_link_intended (sound : LogosSound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Inox.Checked}
    {r : Inox.TermSteps} (hAccept : Inox.accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) [] [] (witFlag R r L) = true) (hplain : plainCheck r = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : intendedLinkCheck R r L = true) (htyped : typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hFun : ∀ is : List Interpretation,
      InputRead.InterpsTyped Inox.Semantics.Oracle.intended.extVariant { R with interps := is } →
      IntendedFunHyps Inox.Semantics.Oracle.intended.extVariant { R with interps := is } L)
    (hCode : ∀ is : List Interpretation,
      InputRead.InterpsTyped Inox.Semantics.Oracle.intended.extVariant { R with interps := is } →
      IntendedCodeHyps Inox.Semantics.Oracle.intended.extVariant { R with interps := is } L) :
    ∀ (is : List Interpretation),
      InputRead.InterpsTyped Inox.Semantics.Oracle.intended.extVariant { R with interps := is } →
      ∀ vs, ¬ InputSolution Inox.Semantics.Oracle.intended.extVariant { R with interps := is } vs := by
  intro is hit
  exact no_input_solution_intended_link
    (O := Inox.Semantics.Oracle.intended.extVariant) sound
    (Oracle.extVariant_sound Oracle.intended_sound (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_respects Oracle.intended_respects)
    hty hAccept hr hcheck htrust hsrc L hreached hplain _hR hlink htyped hft hfnT
    (Oracle.extVariant_typingWF (Oracle.intended_typingWF (linkProgram R r L)))
    (fun is' hit' _ => hFun is' hit')
    (fun is' hit' _ => hCode is' hit')
    is hit (Oracle.extVariant_typingWF (Oracle.intended_typingWF { R with interps := is }.program))

end IntendedLinkModel

end Inox.Joined








