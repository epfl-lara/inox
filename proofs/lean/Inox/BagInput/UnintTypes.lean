/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.AdmHooksOf
public import Inox.BagInput.ClosureHook
public import Inox.BagInput.LamChecks
public import Inox.BagInput.Unints
public import Inox.BagInput.UnintsPoly
public import Inox.BagInput.GuardCheck
public import Inox.GuardedEncoder
public import Inox.Joined.Read
public import Inox.Joined.GtOf
public import Inox.BagInput.GenericCopies
public import Inox.EncQuantDecl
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
# The typed calls of the uninterpreted functions of an input with bags

A call of an uninterpreted function has the type of the interpretation of the function, so the instances
under which the encoded input type checks have those of its interpretations: what the encoder makes of the
interpretations of the input (`encInterps`), and the merges of maps (`mergeInterps`). A certificate has the
types that the two inputs declare for them (`inSigs`, `encSigs`), and `instsFitCheck` checks the instances
of the functions of the encoded input next to these.

* `unintDecl_of`: the interpretations of the input are of the types that it declares (`UnintDecl`), where
  they are of the types of the uninterpreted functions (`InterpsDeclared`), which `unintDeclCheck` checks;
* `instsFit_of`: `InstsFit`, which the typing of encodings takes, from `instsFitCheck`, for functions
  with type parameters too (`copyFit_gen`);
* `interped_in`, `interped_out`: the uninterpreted functions of both inputs have typed interpretations.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-! ## The interpretations of the encoded input -/

/-- **The interpretations of the input whose bodies aren't pure are pure under their quantifiers** and the
connectives of propositions above them (`qskel`): the encodings of their bodies then have declared type
arguments (`tysDecl_enc_qskel`), which the typing of the encoded interpretations reads. -/
def InterpsQSkel (R0 : InputRead) : Prop :=
  ∀ f us ps pts r b, Interpretation.Interpretation f us ps pts r b ∈ R0.interps → pure_expr R0.sorts b = false →
    qskel R0.sorts b = true

theorem InterpsQSkel.qskel {R0 : InputRead} (h : InterpsQSkel R0) {f : Id} {us : List Ty} {ps : List Id}
    {pts : List Ty} {r : Ty} {b : Expr} (hm : Interpretation.Interpretation f us ps pts r b ∈ R0.interps) :
    Inox.Encoded.qskel R0.sorts b = true := by
  cases hp : pure_expr R0.sorts b
  · exact h _ _ _ _ _ _ hm hp
  · exact qskel_of_pure hp

/-- Pure interpretations are of `InterpsQSkel`. -/
theorem interpsQSkel_of_pure {R0 : InputRead}
    (h : ∀ f us ps pts r b, Interpretation.Interpretation f us ps pts r b ∈ R0.interps → pure_expr R0.sorts b = true) :
    InterpsQSkel R0 := fun _ _ _ _ _ _ hm hp => by rw [h _ _ _ _ _ _ hm] at hp; cases hp

theorem unintTyOf_mem {R0 : InputRead} {f : Id} {T : Ty} (h : unintTyOf R0 f = some T) :
    (f, [], T) ∈ R0.unintTys := by
  simp only [unintTyOf, Option.map_eq_some_iff] at h
  obtain ⟨⟨g, tp, T'⟩, h, rfl⟩ := h
  have h1 := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact List.mem_of_find?_eq_some h

theorem lookup_interpretation_of_mem : ∀ {is : List Interpretation} {f : Id} {tps : List Ty} {ps : List Id}
    {pts : List Ty} {r : Ty} {b : Expr}, Interpretation.Interpretation f tps ps pts r b ∈ is →
      ∃ ps' pts' r' b', lookup_interpretation is f tps = .Ok (.Interpretation f tps ps' pts' r' b')
  | [], _, _, _, _, _, _, h => by cases h
  | .Interpretation g us qs _ _ c :: is, f, tps, ps, pts, r, b, h => by
    rw [lookup_interpretation]
    split
    · next e => obtain ⟨rfl, rfl⟩ := e; exact ⟨qs, _, _, c, rfl⟩
    · next e =>
      rcases List.mem_cons.1 h with h | h
      · cases h; exact absurd ⟨rfl, rfl⟩ e
      · exact lookup_interpretation_of_mem h

theorem lookup_interpretation_append {f : Id} {tps : List Ty} {js : List Interpretation} :
    ∀ {is : List Interpretation}, (∀ g us ps pts r b, Interpretation.Interpretation g us ps pts r b ∈ is → us ≠ tps) →
      lookup_interpretation (is ++ js) f tps = lookup_interpretation js f tps
  | [], _ => rfl
  | .Interpretation g us ps pts r b :: is, h => by
    rw [List.cons_append, lookup_interpretation, dite_eq_right fun e => h g us ps pts r b List.mem_cons_self e.2.symm]
    exact lookup_interpretation_append fun g us ps pts r b hm => h g us ps pts r b (List.mem_cons_of_mem _ hm)

/-- An interpretation of `encInterps` is the encoding of one of the input. -/
theorem encInterp_spec {C : Coverage} {R0 : InputRead} {f g : Id} {tps : List Ty} {ps : List Id}
    {pts : List Ty} {r : Ty} {b' : Expr}
    (h : encInterp C R0 f = some (.Interpretation g tps ps pts r b')) : g = f ∧ tps = [] ∧ ∃ T k us pts0 r0 b,
      unintTyOf R0 f = some T ∧ lookup_interpretation R0.interps f [] = .Ok (.Interpretation k us ps pts0 r0 b) ∧
      pts = encTys C.names (erase_all (paramTysOf T)) ∧ r = encTy C.names (erase (resTyOf T)) ∧
      b' = encLamBody C.names (K_of C) R0.program (interpInsts C R0 T ps b) [] (interpCtx T ps) b := by
  unfold encInterp at h
  split at h
  · next hl hT => cases h; exact ⟨rfl, rfl, _, _, _, _, _, _, hT, hl, rfl, rfl, rfl⟩
  · cases h

theorem lookup_encInterps {C : Coverage} {R0 : InputRead} {f : Id} {i : Interpretation}
    (h : encInterp C R0 f = some i) : ∀ {us : List (Id × List Nat × List Kind × Kind)},
      (∃ u ∈ us, u.1 = f) →
        lookup_interpretation (us.filterMap fun u => encInterp C R0 u.1) f [] = .Ok i
  | [], ⟨_, hm, _⟩ => by cases hm
  | u :: us, ⟨w, hm, hw⟩ => by
    by_cases hu : u.1 = f
    · obtain ⟨g, tps, ps, _, _, b⟩ := i
      obtain ⟨rfl, rfl, -⟩ := encInterp_spec h
      simp only [List.filterMap_cons, hu, h]
      rw [lookup_interpretation, dite_eq_left ⟨rfl, rfl⟩]
    · have ih := lookup_encInterps h (us := us) ⟨w, (List.mem_cons.1 hm).resolve_left (fun e => hu (e ▸ hw)), hw⟩
      simp only [List.filterMap_cons]
      split
      · exact ih
      · next j hj =>
        obtain ⟨g, tps, ps, _, _, b⟩ := j
        obtain ⟨rfl, rfl, -⟩ := encInterp_spec hj
        rw [lookup_interpretation, dite_eq_right fun e => hu e.1.symm]
        exact ih

/-- The interpretation of the uninterpreted function `f` in the encoded input `Re`: the encoding of its
interpretation in the input, which checks the refinement of the result that `Re` declares where it checks
the one of the input (`guardedBody`). -/
noncomputable def guardedInterp (C : Coverage) (R0 Re : InputRead) (f : Id) : Option Interpretation :=
  (encInterp C R0 f).map fun
    | .Interpretation g tps ps pts r b => .Interpretation g tps ps pts r (guardedBody C R0 Re f ps (inBody R0 f) b)

theorem guardedInterp_spec {C : Coverage} {R0 Re : InputRead} {f : Id} {i : Interpretation}
    (h : guardedInterp C R0 Re f = some i) : ∃ g tps ps pts r b, encInterp C R0 f =
      some (.Interpretation g tps ps pts r b) ∧
        i = .Interpretation g tps ps pts r (guardedBody C R0 Re f ps (inBody R0 f) b) := by
  unfold guardedInterp at h
  obtain ⟨⟨g, tps, ps, pts, r, b⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨g, tps, ps, pts, r, b, h1, rfl⟩

/-- The interpretations of the uninterpreted functions of the coverage in the encoded input: those
without type parameters, guarded (`guardedInterp`), and those with type parameters (`genInterps`). -/
noncomputable def guardedInterps (C : Coverage) (R0 Re : InputRead) : List Interpretation :=
  (C.sig.unint.filterMap fun u => guardedInterp C R0 Re u.1) ++ genInterps C R0

theorem lookup_guardedInterps {C : Coverage} {R0 Re : InputRead} {f : Id} {i : Interpretation}
    (h : guardedInterp C R0 Re f = some i) : ∀ {us : List (Id × List Nat × List Kind × Kind)},
      (∃ u ∈ us, u.1 = f) →
        lookup_interpretation (us.filterMap fun u => guardedInterp C R0 Re u.1) f [] = .Ok i
  | [], ⟨_, hm, _⟩ => by cases hm
  | u :: us, ⟨w, hm, hw⟩ => by
    by_cases hu : u.1 = f
    · obtain ⟨g, tps, ps, _, _, b, he, rfl⟩ := guardedInterp_spec h
      obtain ⟨rfl, rfl, -⟩ := encInterp_spec he
      simp only [List.filterMap_cons, hu, h]
      rw [lookup_interpretation, dite_eq_left ⟨rfl, rfl⟩]
    · have ih := lookup_guardedInterps h (us := us) ⟨w, (List.mem_cons.1 hm).resolve_left (fun e => hu (e ▸ hw)), hw⟩
      simp only [List.filterMap_cons]
      split
      · exact ih
      · next j hj =>
        obtain ⟨g, tps, ps, _, _, b, he, rfl⟩ := guardedInterp_spec hj
        obtain ⟨rfl, rfl, -⟩ := encInterp_spec he
        rw [lookup_interpretation, dite_eq_right fun e => hu e.1.symm]
        exact ih

/-- The interpretations of the encoded input. -/
noncomputable def allInterps (C : Coverage) (R0 Re : InputRead) : List Interpretation :=
  addedInterps C.names C.plain.sig Re ++ guardedInterps C R0 Re

theorem allInterps_merges (hi : Re.interps = allInterps C R0 Re) :
    Interprets Re.interps (addedInterps C.names C.plain.sig Re) := fun _ _ _ h => by
  rw [hi]; exact lookup_interpretation_append_left h

/-! ## The uninterpreted functions of the input -/

/-- The interpretations of an input are of the types that it declares for its uninterpreted functions. -/
def InterpsDeclared (R0 : InputRead) : Prop :=
  ∀ f tps ps pts r b, Interpretation.Interpretation f tps ps pts r b ∈ R0.interps →
    ∃ tparams T, (f, tparams, T) ∈ R0.unintTys ∧ tparams.length = tps.length ∧
      erase_all pts = erase_all (paramTysOf (tyAt (tparams.zip tps) T)) ∧
      erase r = erase (resTyOf (tyAt (tparams.zip tps) T))

/-- The uninterpreted functions of the input have no type parameters, are of types of functions, dependent or not, of its
sorts, and are in the coverage, where they are total. -/
def unintDeclCheck (C : Coverage) (R0 : InputRead) : Bool :=
  R0.unintTys.all fun (f, tparams, T) => tparams.isEmpty &&
    (match unintTyOf R0 f with
      | some T' => tyEq T T'
      | none => false) &&
    isArrow T && declared_type R0.sorts (erase T) &&
    (entryAt C.sig.unint f []).isSome && C.sig.sig.total f []

theorem unintDeclCheck_spec {C : Coverage} {R0 : InputRead} (h : unintDeclCheck C R0 = true) {f : Id}
    {tparams : List Id} {T : Ty} (hm : (f, tparams, T) ∈ R0.unintTys) : tparams = [] ∧
      isArrow T = true ∧ unintTyOf R0 f = some T ∧ ∃ ts u, erase T = .FunctionType ts u ∧
        erase_all (paramTysOf T) = ts ∧ erase (resTyOf T) = u ∧ erase_all ts = ts ∧ erase u = u ∧
        declared_type R0.sorts (.FunctionType ts u) = true ∧ (entryAt C.sig.unint f []).isSome ∧
        C.sig.sig.total f [] = true := by
  have h := List.all_eq_true.1 h _ hm
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h3'⟩, h4⟩, h5⟩ := h
  split at h2
  on_goal 2 => cases h2
  next T' hT =>
  cases tyEq_eq h2
  exact ⟨h1, h3, hT, _, _, arrow_erase h3, rfl, rfl, erase_all_erase_all _, erase_erase _, arrow_erase h3 ▸ h3', h4, h5⟩

/-- Where `unintDeclCheck` holds, the input has no uninterpreted functions with type parameters. -/
theorem genInterps_nil_of {C : Coverage} {R0 : InputRead} (h : unintDeclCheck C R0 = true) :
    genInterps C R0 = [] := by
  refine genInterps_nil fun f xs T hT => ?_
  simp only [unintTyAt, Option.map_eq_some_iff] at hT
  obtain ⟨⟨g, xs', T'⟩, hf, he⟩ := hT
  cases he
  exact (unintDeclCheck_spec h (List.mem_of_find?_eq_some hf)).1

/-- The types of an uninterpreted function with type parameters at type arguments, encoded and without
refinements, are the instances of the encodings of its types at the encodings of the type arguments,
as `esubst` makes them (`InputRead.declSig`, `SigsOk`). -/
theorem genSig_tys (N : Names) {xs : List Id} {tps : List Ty} {T : Ty} (hT : isArrow T = true) :
    erase_all (encTys N (erase_all (paramTysOf (tyAt (xs.zip tps) T)))) =
      erase_all ((encTys N (erase_all (paramTysOf T))).map (esubst fun x => (xs.zip (encTys N tps)).lookup x)) ∧
    erase (encTy N (erase (resTyOf (tyAt (xs.zip tps) T)))) =
      erase (esubst (fun x => (xs.zip (encTys N tps)).lookup x) (encTy N (erase (resTyOf T)))) := by
  have hσ : ∀ a, ((xs.zip tps).lookup a).map erase = ctx_type (zip_params xs (erase_all tps)) a := fun a => by
    rw [ctx_type_zip_lookup, Inox.Joined.zip_lookup_erase]
  have hz : zip_params xs (encTys N tps) = encParams N (zip_params xs tps) := (Inox.Encoded.encParams_zip N xs tps).symm
  refine ⟨?_, ?_⟩
  · rw [← Inox.Joined.ctxL_zip xs (encTys N tps), ← Inox.Joined.subst_types_map, hz, subst_encTys,
      Inox.QEquiv.subst_erase_all, paramTys_tyAt hσ hT, erase_all_enc, erase_all_enc, erase_subst_erase_all]
  · rw [← Inox.Joined.ctxL_zip xs (encTys N tps), ← Inox.Joined.subst_type_eq, hz, subst_encTy,
      Inox.QEquiv.subst_erase, resTy_tyAt hσ hT, erase_enc, erase_enc, erase_subst_erase]

/-- **An interpretation of `genInterps`** is the encoding of one of the input of an uninterpreted function
with type parameters, at the encodings of its type arguments and of the types of the function there. -/
theorem mem_genInterps_tys {C : Coverage} {R0 : InputRead} {i : Interpretation} (hm : i ∈ genInterps C R0) :
    ∃ f tps ps pts0 r0 b xs T, Interpretation.Interpretation f tps ps pts0 r0 b ∈ R0.interps ∧
      genKeep C R0 f tps = true ∧ unintTyAt R0 f = some (xs, T) ∧
      i = .Interpretation f (encTys C.names tps) ps
        (encTys C.names (erase_all (paramTysOf (tyAt (xs.zip tps) T))))
        (encTy C.names (erase (resTyOf (tyAt (xs.zip tps) T))))
        (encLamBody C.names (K_of C) R0.program (interpInsts C R0 (tyAt (xs.zip tps) T) ps b) []
          (interpCtx (tyAt (xs.zip tps) T) ps) b) := by
  obtain ⟨⟨f, tps, ps, pts0, r0, b⟩, hm0, he⟩ := List.mem_filterMap.1 hm
  simp only [encInterpG] at he
  split at he
  on_goal 2 => cases he
  next hk =>
  unfold encGen at he
  split at he
  on_goal 2 => cases he
  next xs T hT =>
  cases he
  exact ⟨f, tps, ps, pts0, r0, b, xs, T, hm0, hk, hT, rfl⟩

/-- The type parameters of an uninterpreted function with type parameters of the coverage are those that
the input declares, where `unintsAtCheck` holds. -/
theorem unintTParams_tyAt {C : Coverage} {R0 : InputRead} (hc : unintsAtCheck C R0 = true) {f : Id} {xs : List Id}
    (hx : unintTParams C f = some xs) : ∃ T, unintTyAt R0 f = some (xs, T) ∧ isArrow T = true := by
  obtain ⟨e, he, hef⟩ := unintTParams_mem hx
  have hck := List.all_eq_true.1 hc _ he
  obtain ⟨g, is, ks, k⟩ := e
  simp only at hef
  subst hef
  simp only [hx, Bool.and_eq_true] at hck
  obtain ⟨-, hg, -⟩ := hck
  unfold unintGenCheck at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨-, hg⟩ := hg
  split at hg
  · next xs' T hT =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨⟨rfl, hA⟩, -⟩, -⟩, -⟩, -⟩ := hg
    exact ⟨T, hT, hA⟩
  · cases hg

theorem declared_encTys {N : Names} {ss ss' : List ADTSort}
    (hD : ∀ t, declared_type ss t = true → declared_type ss' (encTy N t) = true) :
    ∀ ts, declared_types ss ts = true → declared_types ss' (encTys N ts) = true
  | [], _ => by simp [encTys, declared_types]
  | t :: ts, h => by
    simp only [declared_types, Bool.and_eq_true, encTys] at h ⊢
    exact ⟨hD t h.1, declared_encTys hD ts h.2⟩

theorem mem_guardedInterps_plain {C : Coverage} {R0 Re : InputRead} (h : unintDeclCheck C R0 = true)
    {i : Interpretation} (hm : i ∈ guardedInterps C R0 Re) :
    i ∈ C.sig.unint.filterMap fun u => guardedInterp C R0 Re u.1 := by
  rw [guardedInterps, genInterps_nil_of h, List.append_nil] at hm
  exact hm

/-! ## The declarations of uninterpreted functions with type parameters -/

/-- A declaration of the uninterpreted function `f` with the type parameters `xs` is one that the coverage
takes: `xs` are the type parameters of `f` in the coverage (`unintTParams`), and the entry of `f` at the
elements of `xs` is total. -/
def unintDeclGenOk (C : Coverage) (f : Id) (xs : List Id) : Bool :=
  unintTParams C f == some xs &&
    match tparamElems C f xs with
    | some js => C.sig.sig.total f js
    | none => false

/-- The uninterpreted functions of the input are of types of functions, dependent or not, of its sorts, are
declared once (`unintTyAt`), and are in the coverage, where they are total: at no elements for those without
type parameters, and at the elements of their type parameters for the others (`unintDeclGenOk`). The
encoder takes the calls of the latter at erased type arguments of `okTy` only (`ucallOkOf`): a call of the
input at other type arguments, such as refined ones or types of functions, isn't covered (`gapFree`). -/
def unintDeclCheckP (C : Coverage) (R0 : InputRead) : Bool :=
  R0.unintTys.all fun (f, tparams, T) => isArrow T && declared_type R0.sorts (erase T) &&
    (match unintTyAt R0 f with
      | some (xs, T') => xs == tparams && tyEq T T'
      | none => false) &&
    if tparams.isEmpty then
      (match unintTyOf R0 f with
        | some T' => tyEq T T'
        | none => false) &&
      (entryAt C.sig.unint f []).isSome && C.sig.sig.total f []
    else unintDeclGenOk C f tparams

/-- What `unintDeclCheckP` gives of every declaration of the input. -/
theorem unintDeclCheckP_spec {C : Coverage} {R0 : InputRead} (h : unintDeclCheckP C R0 = true) {f : Id}
    {tparams : List Id} {T : Ty} (hm : (f, tparams, T) ∈ R0.unintTys) :
    isArrow T = true ∧ declared_type R0.sorts (erase T) = true ∧ unintTyAt R0 f = some (tparams, T) := by
  have h := List.all_eq_true.1 h _ hm
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hA, hD⟩, hAt⟩, -⟩ := h
  refine ⟨hA, hD, ?_⟩
  split at hAt
  · next xs T' hT =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hAt
    rw [hT, hAt.1, tyEq_eq hAt.2]
  · cases hAt

theorem find?_congr_mem {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a List.mem_cons_self, find?_congr_mem fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem unintDeclCheckP_of {C : Coverage} {R0 : InputRead} (h : unintDeclCheck C R0 = true) :
    unintDeclCheckP C R0 = true := by
  refine List.all_eq_true.2 fun ⟨f, tparams, T⟩ hm => ?_
  obtain ⟨rfl, h1, h2, -, -, -, -, -, -, -, h3, h4⟩ := unintDeclCheck_spec h hm
  have h0 := List.all_eq_true.1 h _ hm
  simp only [Bool.and_eq_true] at h0
  have hAt : unintTyAt R0 f = some ([], T) := by
    simp only [unintTyOf, Option.map_eq_some_iff] at h2
    obtain ⟨⟨g, tp, T'⟩, hf, rfl⟩ := h2
    have hf' := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hf'
    obtain ⟨rfl, rfl⟩ := hf'
    have e : R0.unintTys.find? (fun u => u.1 == g) = R0.unintTys.find? (fun u => u.1 == g && u.2.1.isEmpty) :=
      find?_congr_mem fun x hx => by
        rw [(unintDeclCheck_spec h (f := x.1) (tparams := x.2.1) (T := x.2.2) hx).1]
        simp
    simp only [unintTyAt, e, hf, Option.map_some]
  simp [h1, h0.1.1.2, hAt, tyEq, tyBeq_refl, h2, h4]

theorem lookup_zip_erase : ∀ (xs : List Id) (us : List Ty) (a : Id),
    (xs.zip (erase_all us)).lookup a = (ctx_type (zip_params xs us) a).map erase
  | [], _, _ => by simp [zip_params, ctx_type]
  | _ :: _, [], _ => by simp [zip_params, ctx_type, erase_all]
  | x :: xs, u :: us, a => by
    simp only [erase_all, List.zip_cons_cons, List.lookup_cons, zip_params, ctx_type]
    by_cases h : a = x
    · subst h; simp
    · have hb : (a == x) = false := by simpa using h
      simp only [hb, lookup_zip_erase xs us a, dite_eq_right h]

theorem erase_all_append_types' : ∀ (a b : List Ty),
    erase_all (append_types a b) = append_types (erase_all a) (erase_all b)
  | [], _ => by simp [append_types]
  | T :: a, b => by simp only [append_types, erase_all, erase_all_append_types' a b]

mutual
/-- `Simplified.substTy` at erased type arguments and `subst_type` erase alike. -/
theorem erase_substTy_zip (xs : List Id) (us : List Ty) : ∀ T : Ty,
    erase (Inox.Simplified.substTy (xs.zip (erase_all us)) T) = erase (subst_type (zip_params xs us) T)
  | .TypeParameter a => by
    simp only [Inox.Simplified.substTy, subst_type, lookup_zip_erase]
    cases ctx_type (zip_params xs us) a <;> simp [erase, erase_erase]
  | .TupleType Ts => by
    simp only [Inox.Simplified.substTy, subst_type, erase, erase_substTys_zip xs us Ts]
  | .SetType T => by simp only [Inox.Simplified.substTy, subst_type, erase, erase_substTy_zip xs us T]
  | .BagType T => by simp only [Inox.Simplified.substTy, subst_type, erase, erase_substTy_zip xs us T]
  | .MapType K V => by
    simp only [Inox.Simplified.substTy, subst_type, erase, erase_substTy_zip xs us K, erase_substTy_zip xs us V]
  | .FunctionType Ts U => by
    simp only [Inox.Simplified.substTy, subst_type, erase, erase_substTys_zip xs us Ts, erase_substTy_zip xs us U]
  | .ADTType s Ts => by
    simp only [Inox.Simplified.substTy, subst_type, erase, erase_substTys_zip xs us Ts]
  | .RefinementType _ T _ => by
    simp only [Inox.Simplified.substTy, subst_type, erase]
    exact erase_substTy_zip xs us T
  | .PiType ps U => by
    simp only [Inox.Simplified.substTy, subst_type, erase, erase_substPs_zip xs us ps, erase_substTy_zip xs us U]
  | .SigmaType ps U => by
    simp only [Inox.Simplified.substTy, subst_type, erase, erase_all_append_types', erase_substPs_zip xs us ps,
      erase_all, erase_substTy_zip xs us U]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => rfl
theorem erase_substTys_zip (xs : List Id) (us : List Ty) : ∀ Ts : List Ty,
    erase_all (Inox.Simplified.substTys (xs.zip (erase_all us)) Ts) = erase_all (subst_types (zip_params xs us) Ts)
  | [] => rfl
  | T :: Ts => by
    simp only [Inox.Simplified.substTys, subst_types, erase_all, erase_substTy_zip xs us T,
      erase_substTys_zip xs us Ts]
theorem erase_substPs_zip (xs : List Id) (us : List Ty) : ∀ ps : List Param,
    erase_params (Inox.Simplified.substPs (xs.zip (erase_all us)) ps) = erase_all (subst_params (zip_params xs us) ps)
  | [] => rfl
  | .Param _ T :: ps => by
    simp only [Inox.Simplified.substPs, subst_params, erase_params, erase_all, erase_substTy_zip xs us T,
      erase_substPs_zip xs us ps]
end

theorem erase_substParams_zip (xs : List Id) (us : List Ty) : ∀ ps : List Param,
    erase_params (Inox.Simplified.substParams (xs.zip (erase_all us)) ps) =
      erase_all (subst_params (zip_params xs us) ps)
  | [] => rfl
  | .Param _ T :: ps => by
    simp only [Inox.Simplified.substParams, subst_params, erase_params, erase_all, erase_substTy_zip xs us T,
      erase_substParams_zip xs us ps]

theorem erase_paramTys_psubst' (σ : List (Id × Ty)) : ∀ ps : List Param,
    erase_all (param_types (Inox.TypeSubst.psubst (fun a => σ.lookup a) ps)) =
      erase_all (param_types (Simplified.substParams σ ps))
  | [] => rfl
  | .Param _ t :: ps => by
    simp only [Inox.TypeSubst.psubst, Simplified.substParams, param_types, erase_all, erase_dsubst σ t,
      erase_paramTys_psubst' σ ps]

/-- The types of the parameters of a type of functions at erased type arguments, erased, are those that
`subst_types` gives. -/
theorem paramTysOf_tyAt {T : Ty} (hT : isArrow T = true) (xs : List Id) (us : List Ty) :
    erase_all (paramTysOf (tyAt (xs.zip (erase_all us)) T)) =
      erase_all (subst_types (zip_params xs us) (erase_all (paramTysOf T))) := by
  cases T <;> simp only [isArrow, Bool.false_eq_true] at hT
  · simp only [tyAt, Inox.TypeSubst.dsubst, paramTysOf, erase_all_dsubsts, Inox.QEquiv.subst_erase_all,
      erase_substTys_zip]
  · simp only [tyAt, Inox.TypeSubst.dsubst, paramTysOf, erase_paramTys_psubst']
    simp only [← Inox.Encoded.erase_params_types, erase_substParams_zip]
    rw [Inox.Encoded.erase_params_types, Inox.QEquiv.subst_erase_all, Inox.Encoded.subst_params_types]

/-- The type of the result of a type of functions at erased type arguments, erased, is the one that
`subst_type` gives. -/
theorem resTyOf_tyAt {T : Ty} (hT : isArrow T = true) (xs : List Id) (us : List Ty) :
    erase (resTyOf (tyAt (xs.zip (erase_all us)) T)) = erase (subst_type (zip_params xs us) (erase (resTyOf T))) := by
  cases T <;> simp only [isArrow, Bool.false_eq_true] at hT <;>
    simp only [tyAt, Inox.TypeSubst.dsubst, resTyOf, erase_dsubst, Inox.QEquiv.subst_erase, erase_substTy_zip]

/-- **The interpretations of the input are of the types of the coverage**, for uninterpreted functions
with type parameters too. -/
theorem unintDecl_ofP {C : Coverage} {R0 : InputRead} (hat : unintsAtCheck C R0 = true)
    (h : unintDeclCheckP C R0 = true) (hid : InterpsDeclared R0) : UnintDeclGen C R0 := by
  intro f us ts u hi
  obtain ⟨g, us', ps, pts, r, body, hl, e1, e2⟩ := hi
  obtain ⟨hm, _, _, _, _, he⟩ := Inox.Joined.lookup_interpretation_mem hl
  cases he
  obtain ⟨tparams, T, hT, hlen, e3, e4⟩ := hid _ _ _ _ _ _ hm
  obtain ⟨hA, hD, hTat⟩ := unintDeclCheckP_spec h hT
  have hc := List.all_eq_true.1 h _ hT
  simp only [Bool.and_eq_true] at hc
  replace hc := hc.2
  rw [arrow_erase hA] at hD
  by_cases hp : tparams = []
  · subst hp
    simp only [List.isEmpty_nil, ↓reduceIte, Bool.and_eq_true] at hc
    obtain ⟨⟨h2, hen⟩, htot⟩ := hc
    split at h2
    on_goal 2 => cases h2
    next T' hu =>
    cases tyEq_eq h2
    have hus : us = [] := by
      cases us with
      | nil => rfl
      | cons _ _ => simp [erase_all] at hlen
    subst hus
    simp only [erase_all, List.zip_nil_right, tyAt_nil] at e3 e4
    refine .inl ⟨rfl, T, _, _, hu, arrow_erase hA, e1.trans e3, e2.trans e4, hD, ?_, htot⟩
    obtain ⟨⟨ks, k⟩, hk⟩ := Option.isSome_iff_exists.1 hen
    have hck := List.all_eq_true.1 hat _ (entryAt_mem hk)
    simp only [Bool.and_eq_true] at hck
    replace hck := hck.2
    have hx : unintTParams C f = none := by
      cases hx : unintTParams C f with
      | none => rfl
      | some xs =>
        exfalso
        rw [hx] at hck
        simp only [unintGenCheck, Bool.and_eq_true] at hck
        have hg := polyOk_unint_gen hck.1.1.1.1 (show C.sig.sig.unint f [] = some (ks, k) from hk) hx
        unfold unintGenOk at hg
        split at hg
        · split at hg
          · simp only [Bool.and_eq_true, beq_iff_eq, List.length_nil] at hg
            exact unintTParams_ne_nil hx (List.eq_nil_of_length_eq_zero hg.1.1.1.2.symm)
          · cases hg
        · cases hg
    rw [hx] at hck
    simp only [hu, Bool.and_eq_true] at hck
    replace hck := hck.2
    split at hck
    on_goal 2 => cases hck
    next ks' k' hks hk' =>
    simp only [Bool.and_eq_true] at hck
    cases kindsEq_eq hck.1
    cases kindEq_eq hck.2
    show entryAt C.sig.unint f [] = _
    rw [hk, pkinds_kind C _ _ hks, pkind_kind C _ _ hk']
  · have hne : tparams.isEmpty = false := by simpa [List.isEmpty_iff] using hp
    simp only [hne, Bool.false_eq_true, ↓reduceIte, unintDeclGenOk, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hx, h3⟩ := hc
    have hT' := hTat
    split at h3
    on_goal 2 => cases h3
    next js hjs =>
    obtain ⟨⟨f0, is0, ks0, k0⟩, he, hf0⟩ := unintTParams_mem hx
    simp only at hf0
    subst hf0
    have hck := List.all_eq_true.1 hat _ he
    simp only [Bool.and_eq_true] at hck
    replace hck := hck.2
    simp only [hx, Bool.and_eq_true] at hck
    have hg := hck.1
    simp only [unintGenCheck, Bool.and_eq_true, hT'] at hg
    obtain ⟨⟨⟨hpo, -⟩, -⟩, hg⟩ := hg
    simp only [decide_eq_true_eq, hjs] at hg
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hb1⟩, hb2⟩, hg⟩ := hg
    split at hg
    on_goal 2 => cases hg
    next ks k ks' k' hen hks hk =>
    simp only [Bool.and_eq_true] at hg
    cases kindsEq_eq hg.1
    cases kindEq_eq hg.2
    simp only [declared_type, Bool.and_eq_true] at hD
    refine .inr ⟨tparams, _, _, js, hx, by rw [hlen, length_erase_all], hpo,
      e1.trans (e3.trans (paramTysOf_tyAt hA _ _)), e2.trans (e4.trans (resTyOf_tyAt hA _ _)), hb1, hb2, hD.2,
      hjs, ?_, h3⟩
    rw [hen, pkinds_kind C _ _ hks, pkind_kind C _ _ hk]

/-- **The interpretations of the input are of the types of the coverage.** -/
theorem unintDecl_of {C : Coverage} {R0 : InputRead} (hat : unintsAtCheck C R0 = true)
    (h : unintDeclCheck C R0 = true) (hid : InterpsDeclared R0) : UnintDecl C R0 := by
  intro f us ts u hi
  obtain ⟨g, us', ps, pts, r, body, hl, e1, e2⟩ := hi
  obtain ⟨hm, _, _, _, _, he⟩ := Inox.Joined.lookup_interpretation_mem hl
  cases he
  obtain ⟨tparams, T, hT, hlen, e3, e4⟩ := hid _ _ _ _ _ _ hm
  obtain ⟨rfl, -, hu, _, _, he, rfl, rfl, hts, hu', hd, hen, htot⟩ := unintDeclCheck_spec h hT
  have hus : us = [] := by
    cases us with
    | nil => rfl
    | cons _ _ => simp [erase_all] at hlen
  subst hus
  simp only [erase_all, List.zip_nil_right, tyAt_nil] at e3 e4
  refine ⟨rfl, T, _, _, hu, he, e1.trans e3, e2.trans e4, hd, ?_, htot⟩
  obtain ⟨⟨ks, k⟩, hk⟩ := Option.isSome_iff_exists.1 hen
  have hck := List.all_eq_true.1 hat _ (entryAt_mem hk)
  simp only [Bool.and_eq_true] at hck
  replace hck := hck.2
  have hx : unintTParams C f = none := by
    cases hx : unintTParams C f with
    | none => rfl
    | some xs =>
      exfalso
      rw [hx] at hck
      simp only [unintGenCheck, Bool.and_eq_true] at hck
      obtain ⟨⟨-, hg⟩, -⟩ := hck
      split at hg
      · next xs' T' hT' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        have h0 := (unintDeclCheck_spec h (unintTyAt_mem hT')).1
        exact unintTParams_ne_nil hx (hg.1.1.1.1.1 ▸ h0)
      · cases hg
  rw [hx] at hck
  simp only [hu, Bool.and_eq_true] at hck
  replace hck := hck.2
  split at hck
  on_goal 2 => cases hck
  next ks' k' hks hk' =>
  simp only [Bool.and_eq_true] at hck
  cases kindsEq_eq hck.1
  cases kindEq_eq hck.2
  show entryAt C.sig.unint f [] = _
  rw [hk, pkinds_kind C _ _ hks, pkind_kind C _ _ hk']

/-- An uninterpreted function of the coverage in the input. -/
theorem inSigs_mem {C : Coverage} {R0 : InputRead} {f : Id} {us ts : List Ty} {u : Ty}
    (h : (f, us, ts, u) ∈ inSigs C R0) : us = [] ∧ ∃ T, unintTyOf R0 f = some T ∧ isArrow T = true ∧
      erase_all (paramTysOf T) = ts ∧ erase (resTyOf T) = u ∧ ∃ is ks k, (f, is, ks, k) ∈ C.sig.unint := by
  obtain ⟨⟨g, is, ks, k⟩, hm, he⟩ := List.mem_filterMap.1 h
  simp only at he
  split at he
  · next hT =>
    split at he
    · next ha => cases he; exact ⟨rfl, _, hT, ha, rfl, rfl, is, ks, k, hm⟩
    · cases he
  · cases he

theorem mem_inSigs {C : Coverage} {R0 : InputRead} {f : Id} {T : Ty} {is : List Nat}
    {ks : List Kind} {k : Kind} (hm : (f, is, ks, k) ∈ C.sig.unint)
    (hT : unintTyOf R0 f = some T) (ha : isArrow T = true) :
    (f, [], erase_all (paramTysOf T), erase (resTyOf T)) ∈ inSigs C R0 :=
  List.mem_filterMap.2 ⟨_, hm, by simp only [hT, ha, ite_true]⟩

theorem ids_fit_erase : ∀ {ps : List Id} {ts : List Ty}, ids_fit_exactly ps ts = true →
    ids_fit_exactly ps (erase_all ts) = true
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [ids_fit_exactly] at h
  | _ :: ps, _ :: ts, h => by
    simp only [ids_fit_exactly, erase_all] at h ⊢
    exact ids_fit_erase h

/-- **The uninterpreted functions of the input have typed interpretations.** -/
theorem interped_in {C : Coverage} {R0 : InputRead} (h : unintDeclCheck C R0 = true)
    (hid : InterpsDeclared R0) (hE : InterpsEncodable C R0) : Interped R0.program (inSigs C R0) := by
  intro f us ts u hm
  obtain ⟨rfl, T0, hT, -, rfl, rfl, is, ks, k, hu⟩ := inSigs_mem hm
  obtain ⟨ps, pts, r, b, gt, hl, hids, hgt, hp, hty, -⟩ := hE f is ks k hu _ hT
  have hids := ids_fit_erase hids
  obtain ⟨tparams, T, hT', hlen, e3, e4⟩ := hid _ _ _ _ _ _ (Inox.Joined.lookup_interpretation_mem hl).1
  obtain ⟨rfl, -, hT2, -⟩ := unintDeclCheck_spec h hT'
  rw [hT] at hT2
  cases hT2
  simp only [List.zip_nil_right, tyAt_nil] at e3 e4
  refine ⟨_, instances_ok_cons (i := .Interp f [] _ _) hgt ?_, List.mem_cons_self⟩
  simp only [interpCtx] at hty
  simp only [instances_ok, InputRead.program, declared_types, erase_all, hl, hids, e3, e4, is_type, erase_all_erase_all,
    decide_true, Bool.true_and, Bool.and_true]
  rw [show type_of (Program.Program R0.funs R0.ctors R0.sorts R0.interps _ _) gt []
    (zip_params ps (erase_all (paramTysOf T0))) b = some (erase (resTyOf T0)) from hty, erase_erase]
  simp [e4]

/-! ## The uninterpreted functions of the encoded input -/

/-- The types of the interpretations that the checker adds to the encoded input: those of the merges of maps
and of the functions that drop the keys of multiplicity 0. -/
def addedSigs (C : Coverage) (Re : InputRead) : InterpSigs :=
  (addedInterps C.names C.plain.sig Re).map fun
    | .Interpretation g tps _ pts r _ => (g, tps, erase_all pts, erase r)

/-- The types of the uninterpreted functions of the encoded input `Re`: the encodings of those of the input,
and those of the interpretations that the checker adds (`addedSigs`). -/
def encSigs (C : Coverage) (R0 Re : InputRead) : InterpSigs :=
  (inSigs C R0).map (fun (f, _, ts, u) => (f, [], encTys C.names ts, encTy C.names u)) ++ addedSigs C Re

@[csimp] theorem lookupInterpC_eq_lookup : @lookup_interpretation = @Inox.TypeCheck.lookupInterpC := by
  funext is f tps
  exact (Inox.TypeCheck.lookupInterpC_eq f tps is).symm

/-- An instance of an interpretation of a program, of its declared types, whose body has the type of its
result. -/
theorem interp_inst_ok {P : Program} {gt : List Inst} {f g : Id} {us vs ts pts : List Ty} {u r : Ty}
    {ps : List Id} {b : Expr} (hd : declared_types (program_sorts P) us = true)
    (hl : lookup_interpretation (progInterps P) f (erase_all us) = .Ok (.Interpretation g vs ps pts r b))
    (hids : ids_fit_exactly ps ts = true) (hts : erase_all ts = erase_all pts) (hu : erase u = erase r)
    (ht : type_of P gt [] (zip_params ps ts) b = some (erase u)) :
    instances_ok P gt [.Interp f us ts u] = true := by
  cases P
  simp only [progInterps, program_sorts] at hl hd
  simp only [instances_ok, program_sorts, hd, hl, hids, ht, is_type, hts, hu, decide_true, Bool.and_self]

/-- The instances of the functions `calls` and of those that their bodies call. -/
def instsOf (R : InputRead) (calls : List (Id × List Ty)) : List Inst :=
  (tcInstIter R.funs R.ctors R.sorts (R.funs.length * 4 + 8) [] calls).map fun
    | (.DefinedFun g, tps, ts, u) => .Instance g tps ts u
    | (.UninterpretedFun f, tps, ts, u) => .Interp f tps ts u
    | (.Assumption p σ Γ, _, _, _) =>
      .Assumption p (σ.map fun q => .Param q.1 q.2) (Γ.map fun q => .Param q.1 q.2)

/-- The instances of the function `g` of the encoded input at its own type parameters `xs`, and those that its
body calls. -/
def ownInsts (Re : InputRead) (g : Id) (xs : List Id) : List Inst :=
  instsOf Re [(g, xs.map .TypeParameter)]

theorem ownInsts_interps (Re : InputRead) (js : List Interpretation) :
    ownInsts { Re with interps := js } = ownInsts Re := rfl

/-- The instances of the functions of the encoded input that the bodies of the functions that drop the keys of
multiplicity 0 call, at the types of `CSig.dropTys`: those of the encoder's function `get` and of the invariant of
its trees and the equality of its bags, which these bodies construct, and those that their bodies call. -/
def dropFunInsts (C : Coverage) (Re : InputRead) : List Inst :=
  match C.plain.sig.drop with
  | none => []
  | some _ => (instsOf Re (C.plain.sig.dropTys.flatMap fun T => (C.names.get, [T]) :: Re.sorts.flatMap fun
      | .Sort s _ i e => if s == C.names.bag || s == C.names.wbag then (i.toList ++ e.toList).map (·, [T]) else [])).filter
      isInstance

/-- The instances under which the bodies of the interpretations that the checker adds type check: theirs, and those
of the functions that these bodies call (`dropFunInsts`). -/
def addedGt (C : Coverage) (Re : InputRead) : List Inst := dropFunInsts C Re ++ sigInsts (addedSigs C Re)

/-- The interpretations that the checker adds, of merges of maps and of the functions that drop the keys of
multiplicity 0, have type arguments and a body of the type of their result, under the instances of all of
them and of the functions that they call (`addedGt`). -/
def mergeSigsAll (C : Coverage) (Re : InputRead) : Bool :=
  (addedInterps C.names C.plain.sig Re).all fun
    | .Interpretation g tps _ pts r _ => !tps.isEmpty && declared_types Re.sorts tps &&
      tysEq (erase_all tps) tps &&
      match lookup_interpretation (addedInterps C.names C.plain.sig Re) g tps with
      | .Ok (.Interpretation _ _ ps pts' r' b) => tysEq (erase_all pts) (erase_all pts') &&
          tyEq (erase r) (erase r') && ids_fit_exactly ps (erase_all pts) &&
          optTyIs (type_of Re.program (addedGt C Re) [] (zip_params ps (erase_all pts)) b) (erase r)
      | _ => false

/-- `mergeSigsAll`, where the instances of the functions that the added interpretations call type check. -/
def mergeSigsCheck (C : Coverage) (Re : InputRead) : Bool :=
  mergeSigsAll C Re && TypeCheck.instancesOkC Re.program (addedGt C Re) (dropFunInsts C Re)

theorem mergeSigs_all {C : Coverage} {Re : InputRead} (h : mergeSigsCheck C Re = true) : mergeSigsAll C Re = true := by
  simp only [mergeSigsCheck, Bool.and_eq_true] at h; exact h.1

theorem mergeSigs_funs {C : Coverage} {Re : InputRead} (h : mergeSigsCheck C Re = true) :
    instances_ok Re.program (addedGt C Re) (dropFunInsts C Re) = true := by
  simp only [mergeSigsCheck, Bool.and_eq_true] at h; exact TypeCheck.instancesOk_of _ _ h.2

/-- Whether the instances `G0` of functions of the encoded input type check next to those of its
uninterpreted functions (`relInstsOk`), and have one of each function of the input without type
parameters. For a function with type parameters, both programs are closed, the uninterpreted functions
of the encoded input have types without type parameters, and `genCopyCheck` accepts it with the
instances `Gi` of the input and those of `ownInsts`, which type check too. -/
def instsFitCheck (C : Coverage) (R0 Re : InputRead) (Gi G0 : List Inst) : Bool :=
  relInstsOk Re.program (encSigs C R0 Re) G0 && mergeSigsCheck C Re &&
    R0.funs.all fun
      | .FunDef g tps _ _ _ _ => tps.isEmpty && G0.any (isInstOf g) ||
          TypeOfSubst.closedCheck R0.program && TypeOfSubst.closedCheck Re.program &&
            groundSigs (encSigs C R0 Re) && relInstsOk Re.program (encSigs C R0 Re) (ownInsts Re g tps) &&
            genCopyCheck R0.program Gi Re.program (ownInsts Re g tps ++ sigInsts (encSigs C R0 Re)) g

theorem encParams_zip (N : Names) : ∀ (ps : List Id) (ts : List Ty),
    encParams N (zip_params ps ts) = zip_params ps (encTys N ts)
  | [], _ | _ :: _, [] => by simp [zip_params, encParams, encTys]
  | x :: ps, t :: ts => by simp [zip_params, encParams, encTys, encParams_zip N ps ts]

theorem ids_fit_enc (N : Names) : ∀ {ps : List Id} {ts : List Ty}, ids_fit_exactly ps ts = true →
    ids_fit_exactly ps (encTys N ts) = true
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [ids_fit_exactly] at h
  | _ :: ps, _ :: ts, h => by
    simp only [ids_fit_exactly, encTys] at h ⊢
    exact ids_fit_enc N h

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- What `mergeSigsCheck` gives of the types of the interpretations that the checker adds. -/
theorem addedSig_facts (hi : Re.interps = allInterps C R0 Re) (hmc : mergeSigsCheck C Re = true)
    {f : Id} {us ts : List Ty} {u : Ty} (hm : (f, us, ts, u) ∈ addedSigs C Re) :
    declared_types Re.sorts us = true ∧ ∃ g vs ps pts r b,
      lookup_interpretation Re.interps f (erase_all us) = .Ok (.Interpretation g vs ps pts r b) ∧
      ids_fit_exactly ps ts = true ∧ erase_all ts = erase_all pts ∧ erase u = erase r ∧
      type_of Re.program (addedGt C Re) [] (zip_params ps ts) b = some (erase u) := by
  obtain ⟨⟨g, tps, ps0, pts, r, b0⟩, hm0, he⟩ := List.mem_map.1 hm
  cases he
  have h1 := List.all_eq_true.1 (mergeSigs_all hmc) _ hm0
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨⟨-, hds⟩, htp⟩, h1⟩ := h1
  split at h1
  on_goal 2 => cases h1
  next g' us' ps pts' r' b hl =>
  simp only [Bool.and_eq_true] at h1
  refine ⟨hds, g', us', ps, pts', r', b, ?_, h1.1.2, ?_, ?_, ?_⟩
  · rw [tysEq_eq htp]
    exact allInterps_merges hi _ _ _ hl
  · rw [erase_all_erase_all, tysEq_eq h1.1.1.1]
  · rw [erase_erase, tyEq_eq h1.1.1.2]
  · rw [erase_erase]; exact optTyIs_eq h1.2

/-- The instances of the interpretations that the checker adds type check under themselves. -/
theorem addedInsts_ok (hi : Re.interps = allInterps C R0 Re) (hmc : mergeSigsCheck C Re = true) :
    instances_ok Re.program (addedGt C Re) (addedGt C Re) = true := by
  rw [show addedGt C Re = dropFunInsts C Re ++ sigInsts (addedSigs C Re) from rfl, Inox.Joined.instances_ok_append_l]
  rw [← show addedGt C Re = dropFunInsts C Re ++ sigInsts (addedSigs C Re) from rfl, mergeSigs_funs hmc, Bool.true_and]
  refine instances_ok_of_forall fun i hm => ?_
  obtain ⟨⟨f, us, ts, u⟩, hm', rfl⟩ := List.mem_map.1 hm
  obtain ⟨hds, g, vs, ps, pts, r, b, hl, hids, hts, hu, ht⟩ := addedSig_facts hi hmc hm'
  exact interp_inst_ok hds hl hids hts hu ht

theorem dropInterpsOf_names {N : Inox.Bags.Names} {S : CSig} {g : Id} {us : List Ty} {ps : List Id} {pts : List Ty}
    {rt : Ty} {body : Expr} (h : Interpretation.Interpretation g us ps pts rt body ∈ dropInterpsOf N S) :
    ∃ w d, S.drop = some (w, d) ∧ (g = w ∨ g = d) := by
  unfold dropInterpsOf at h
  split at h
  · next w d hS =>
    simp only [Inox.Bags.dropInterps, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨T, -, e | e⟩ := h <;>
      simp only [Inox.Bags.walkInterp, Inox.Bags.dropInterp, Interpretation.Interpretation.injEq] at e
    · exact ⟨w, d, hS, .inl e.1⟩
    · exact ⟨w, d, hS, .inr e.1⟩
  · cases h

theorem lookup_interpretation_skip {f : Id} {tps : List Ty} {js : List Interpretation} :
    ∀ {is : List Interpretation}, (∀ g us ps pts r b, Interpretation.Interpretation g us ps pts r b ∈ is →
      ¬ (f = g ∧ tps = us)) → lookup_interpretation (is ++ js) f tps = lookup_interpretation js f tps
  | [], _ => rfl
  | .Interpretation g us ps pts r b :: is, h => by
    rw [List.cons_append, lookup_interpretation, dite_eq_right fun e => h g us ps pts r b List.mem_cons_self e]
    exact lookup_interpretation_skip fun g us ps pts r b hm => h g us ps pts r b (List.mem_cons_of_mem _ hm)

/-- The encoded input interprets the uninterpreted functions with type parameters as `genInterps`
does, at the type arguments of `genKeep`: the interpretations that the checker adds are of other
functions, and those of the functions without type parameters are at none. -/
theorem lookup_allInterps_gen {C : Coverage} {R0 Re : InputRead} (hc : unintsAtCheck C R0 = true) {f : Id}
    {tps : List Ty} (hk : genKeep C R0 f tps = true) :
    lookup_interpretation (allInterps C R0 Re) f (encTys C.names tps) =
      lookup_interpretation (genInterps C R0) f (encTys C.names tps) := by
  obtain ⟨xs0, xs, -, hx, -, hxs, hl, -⟩ := genKeep_spec hk
  obtain ⟨e, he, rfl⟩ := unintTParams_mem hx
  have hck := List.all_eq_true.1 hc _ he
  simp only [Bool.and_eq_true, hx, unintGenCheck] at hck
  obtain ⟨-, ⟨⟨⟨-, hmg⟩, hdr⟩, -⟩, -⟩ := hck
  have hne : encTys C.names tps ≠ [] := by
    intro h0
    rw [encTys_map, List.map_eq_nil_iff] at h0
    subst h0
    exact hxs (List.length_eq_zero_iff.1 hl)
  rw [allInterps, guardedInterps, ← List.append_assoc, lookup_interpretation_skip]
  rintro g us ps pts r b hm ⟨rfl, rfl⟩
  rcases List.mem_append.1 hm with hm | hm
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨m, hm'⟩ := mergeInterps_names hm
      rw [hm'] at hmg
      simp at hmg
    · obtain ⟨w, d, hS, hwd⟩ := dropInterpsOf_names hm
      rw [hS] at hdr
      simp only [Option.all_some, Bool.and_eq_true, bne_iff_ne, ne_eq] at hdr
      rcases hwd with h | h
      · exact hdr.1 h.symm
      · exact hdr.2 h.symm
  · obtain ⟨u, -, hu⟩ := List.mem_filterMap.1 hm
    obtain ⟨_, _, _, _, _, _, hen, hei⟩ := guardedInterp_spec hu
    simp only [Interpretation.Interpretation.injEq] at hei
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hei
    obtain ⟨-, e0, -⟩ := encInterp_spec hen
    exact hne e0

/-- The types of the encodings of the interpretations of the input of uninterpreted functions with type parameters
(`genInterps`), at declared type arguments without refinements. Unlike `encSigs`, these depend on the interpretations of
the input, so that no check reads them; `InstsFit` takes them next to `encSigs`. -/
noncomputable def genSigs (C : Coverage) (R0 : InputRead) : InterpSigs :=
  R0.interps.filterMap fun
    | .Interpretation f tps _ _ _ _ =>
      if genKeep C R0 f tps && declared_types R0.sorts tps && tysEq (erase_all tps) tps then
        match unintTyAt R0 f with
        | some (xs, T) => some (f, encTys C.names tps, encTys C.names (erase_all (paramTysOf (tyAt (xs.zip tps) T))),
            encTy C.names (erase (resTyOf (tyAt (xs.zip tps) T))))
        | none => none
      else none

theorem copiesFit_append {N : Names} {P P' : Program} {U V : InterpSigs} (h : CopiesFit N P P' U) :
    CopiesFit N P P' (U ++ V) := by
  intro g gi us ts u h1 h2
  obtain ⟨Gc, a, b, c⟩ := h g gi us ts u h1 h2
  refine ⟨Gc, a, b, fun T hT hs => c T hT fun i hi => hs i ?_⟩
  rcases List.mem_append.1 hi with hi | hi
  · exact List.mem_append_left _ hi
  · refine List.mem_append_right _ ?_
    simp only [sigInsts, List.map_append]
    exact List.mem_append_left _ hi

/-- **Each instance of the input of an uninterpreted function with type parameters at declared type arguments has
the types of `genSigs`.** -/
theorem genSigs_of_decl (hat : unintsAtCheck C R0 = true) (h : unintDeclCheckP C R0 = true) (hid : InterpsDeclared R0)
    (hW : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a) (hel : elemsOk C.plain = true) {f : Id} {xs : List Id}
    (hx : unintTParams C f = some xs) {us ts : List Ty} {u : Ty} (hlen : us.length = xs.length)
    (hpo : polyOk C = true) (hd : InstDecl R0.program (.Interp f us ts u))
    (hdu : declared_types (program_sorts R0.program) us = true) :
    (f, encTys C.names (erase_all us), encTys C.names (erase_all ts), encTy C.names (erase u)) ∈ genSigs C R0 := by
  obtain ⟨g, us', ps, pts, r, b, hl, e1, e2⟩ := hd
  obtain ⟨hm, _, _, _, _, he⟩ := lookup_interpretation_mem hl
  cases he
  obtain ⟨tparams, T, hT, hl2, e3, e4⟩ := hid _ _ _ _ _ _ hm
  obtain ⟨T', hT', -⟩ := unintTParams_tyAt hat hx
  have hT2 := (unintDeclCheckP_spec h hT).2.2
  rw [hT', Option.some.injEq, Prod.mk.injEq] at hT2
  obtain ⟨rfl, rfl⟩ := hT2
  have hdu' : declared_types R0.sorts (erase_all us) = true := declared_erase_all _ us hdu
  have hnb : noBags C.names (erase_all us) = true :=
    noBags_erase _ us (declared_noBags hW us hdu)
  have hte : ∀ t ∈ erase_all us, erase t = t := erase_of_mem_erase_all (erase_all_erase_all us)
  have hnb' : ∀ t ∈ erase_all us, noBag C.names t = true := all_of_noBags hnb
  have hel' : ∀ t ∈ erase_all us, elemsAt C (bagOf C t) = t := fun t ht =>
    (elemsAt_bagOf_nb hel t (hte t ht) (hnb' t ht)).1
  have hmap : ((erase_all us).map (bagOf C)).map (elemsAt C) = erase_all us := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (erase_all us)]
    exact List.map_congr_left fun t ht => hel' t ht
  have hoa : (((erase_all us).map (bagOf C)).map (elemsAt C)).all (noBag C.names) = true := by
    rw [hmap]; exact List.all_eq_true.2 hnb'
  have hlis : ((erase_all us).map (bagOf C)).length = xs.length := by
    rw [List.length_map, length_erase_all, hlen]
  obtain ⟨js', ks, k, hP⟩ := polyOk_unintGen hpo hel hx
  have hea : ElemArgs C f (erase_all us) :=
    ⟨(erase_all us).map (bagOf C), hmap.symm, by rw [sigOf_unint_gen_of hP hx hpo hlis hoa]; rfl⟩
  have hk : genKeep C R0 f (erase_all us) = true :=
    genKeep_of (by rw [hx]; rfl) hT' (unintTParams_ne_nil hx) hl2 hnb hea
  refine List.mem_filterMap.2 ⟨_, hm, ?_⟩
  simp only [hk, hdu', erase_all_erase_all, tysEq, tysBeq_refl, Bool.and_self, ↓reduceIte, hT']
  rw [e1, e3, e2, e4]

/-- **The encodings of the interpretations of uninterpreted functions with type parameters are typed**: those of
`genSigs` are the encodings of the bodies of the input, which type check (`InterpsEncodableG`). -/
theorem encInterp_gen (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0) (hat : unintsAtCheck C R0 = true)
    (hEG : InterpsEncodableG C R0) (hQS : InterpsQSkel R0) {f : Id} {us ts : List Ty} {u : Ty} (hm : (f, us, ts, u) ∈ genSigs C R0) :
    EncInterp C.names (K_of C) R0.program Re.program f us ts u := by
  have hF := progFit_of hb hpf hef
  obtain ⟨⟨f0, tps, ps0, pts0, r0, b0⟩, hm0, he⟩ := List.mem_filterMap.1 hm
  simp only at he
  split at he
  on_goal 2 => cases he
  next hc =>
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hk, hd⟩, hte⟩ := hc
  have hte := tysEq_eq hte
  split at he
  on_goal 2 => cases he
  next xs T hT =>
  cases he
  obtain ⟨ps, pts, r, b, hl⟩ := lookup_interpretation_of_mem hm0
  have hm1 := Inox.Joined.lookup_interpretation_mem' hl
  obtain ⟨-, ys, -, hys, -⟩ := genKeep_spec hk
  obtain ⟨T4, hT4, -⟩ := unintTParams_tyAt hat hys
  rw [hT, Option.some.injEq, Prod.mk.injEq] at hT4
  obtain ⟨rfl, rfl⟩ := hT4
  obtain ⟨hids, hds, gt, hEn⟩ := hEG f xs T tps ps pts r b hys hT hk hm1
  obtain ⟨hgt, -, hty, hg, -⟩ := interpInsts_spec hEn
  have hp := hQS.qskel hm1
  have hgtd := instances_declared_gen hUD (declCheck_funs hdc) hgt
  obtain ⟨i, hen, hli⟩ := (lookup_genInterps hk R0.interps).1 _ _ _ _ _ _ hl
  have hen' := hen
  simp only [encGen, hT, Option.some.injEq] at hen'
  subst hen'
  have hpe : TysDecl (program_sorts Re.program) (enc C.names (K_of C) R0.program
      (interpInsts C R0 (tyAt (xs.zip tps) T) ps b) [] (interpCtx (tyAt (xs.zip tps) T) ps) b) :=
    (tysDecl_enc_qskel (sub := []) hF.declEnc (fun t ht => declared_erase _ _ ht)
      (fun x u h => by simp [ctx_type] at h)
      (fun ctx e T hc he hT => type_of_declared' (declCheck_ctors hdc) hgtd
        (fun x u h => by simp [ctx_type] at h) hc he hT) _).1 _ (Nat.lt_succ_self _) _
      (ctxDeclared_zip hds) hp
  refine ⟨declared_encTys hF.declEnc _ hd, f, encTys C.names tps, ps, _, _, _, ?_, ids_fit_enc _ (ids_fit_erase hids), rfl, rfl,
    .inr (.inl ⟨_, interpCtx (tyAt (xs.zip tps) T) ps, b, _, hgt, hty, hg, rfl, encParams_zip _ _ _,
      by rw [erase_enc, erase_erase], hpe⟩)⟩
  show lookup_interpretation Re.interps f (erase_all (encTys C.names tps)) = _
  rw [erase_all_enc, hte, hi, lookup_allInterps_gen hat hk]
  exact hli

/-- **The uninterpreted functions of the encoded input have typed interpretations**, or those whose bodies
are encodings of ones that type check. -/
theorem encInterp_of {O : Oracle} (hO : O.SoundRest) (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0) (hE : InterpsEncodable C R0)
    (h : unintDeclCheckP C R0 = true) (hmc : mergeSigsCheck C Re = true) (hQS : InterpsQSkel R0) {f : Id} {us ts : List Ty} {u : Ty}
    (hm : (f, us, ts, u) ∈ encSigs C R0 Re) :
    EncInterp C.names (K_of C) R0.program Re.program f us ts u := by
  have hF := progFit_of hb hpf hef
  have hmc' := List.all_eq_true.1 (mergeSigs_all hmc)
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨⟨g, us0, ts0, u0⟩, hm0, he⟩ := List.mem_map.1 hm
    cases he
    obtain ⟨-, T0, hT, -, rfl, rfl, is, ks, k, hu⟩ := inSigs_mem hm0
    obtain ⟨hA, hd, -⟩ := unintDeclCheckP_spec h (unintTyOf_mem hT)
    rw [arrow_erase hA] at hd
    obtain ⟨ps, pts, r, b, gt, hl, hids, hEn⟩ := hE f is ks k hu _ hT
    obtain ⟨hgt, -, hty, hg, hbo⟩ := interpInsts_spec hEn
    have hp := hQS.qskel (lookup_interpretation_mem hl).1
    have hgtd := instances_declared_gen hUD (declCheck_funs hdc) hgt
    have hen : encInterp C R0 f = some (.Interpretation f [] ps (encTys C.names (erase_all (paramTysOf T0)))
        (encTy C.names (erase (resTyOf T0))) (encLamBody C.names (K_of C) R0.program
          (interpInsts C R0 T0 ps b) [] (zip_params ps (erase_all (paramTysOf T0))) b)) := by
      simp only [encInterp, hl, hT]; rfl
    simp only [interpCtx] at hty hen
    have hds : declared_types R0.sorts (erase_all (paramTysOf T0)) = true := by
      simp only [declared_type, Bool.and_eq_true] at hd; exact hd.1
    have hpe : TysDecl (program_sorts Re.program) (enc C.names (K_of C) R0.program (interpInsts C R0 T0 ps b) []
        (zip_params ps (erase_all (paramTysOf T0))) b) :=
      (tysDecl_enc_qskel (sub := []) hF.declEnc (fun t ht => declared_erase _ _ ht)
        (fun x u h => by simp [ctx_type] at h)
        (fun ctx e T hc he hT => type_of_declared' (declCheck_ctors hdc) hgtd
          (fun x u h => by simp [ctx_type] at h) hc he hT) _).1 _ (Nat.lt_succ_self _) _
        (ctxDeclared_zip hds) hp
    have hin : inBody R0 f = b := by simp only [inBody, hl]
    have hlk : ∀ b'', guardedBody C R0 Re f ps b (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T0 ps b) []
        (zip_params ps (erase_all (paramTysOf T0))) b) = b'' →
        lookup_interpretation (progInterps Re.program) f (erase_all []) = .Ok (.Interpretation f [] ps
          (encTys C.names (erase_all (paramTysOf T0))) (encTy C.names (erase (resTyOf T0))) b'') := by
      intro b'' hb''
      show lookup_interpretation Re.interps f [] = _
      rw [hi, allInterps, lookup_interpretation_append]
      · exact lookup_interpretation_append_left
          (lookup_guardedInterps (by simp only [guardedInterp, hen, Option.map_some, hin, hb'']) ⟨_, hu, rfl⟩)
      · rintro g' us' ps' pts' r' b' hm rfl
        rcases List.mem_append.1 hm with hm | hm
        · have := hmc' _ (List.mem_append_left _ hm)
          simp at this
        · obtain ⟨T, e⟩ := dropInterpsOf_tps hm
          cases e
    have hu1 : encTy C.names (erase (resTyOf T0)) = erase (encTy C.names (erase (resTyOf T0))) := by
      rw [erase_enc, erase_erase]
    rcases guardedBody_cases C R0 Re f ps b (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T0 ps b) []
        (zip_params ps (erase_all (paramTysOf T0))) b) with hg' | ⟨T', y, B', p', ps0, y0, b0, hc, hT', hr', hs, hg'⟩
    · exact ⟨rfl, f, [], ps, _, _, _, hlk _ hg', ids_fit_enc _ (ids_fit_erase hids), rfl, rfl,
        .inr (.inl ⟨_, zip_params ps (erase_all (paramTysOf T0)), b, _, hgt, hty, hg, rfl, encParams_zip _ _ _,
          hu1, hpe⟩)⟩
    · obtain ⟨-, -, -, T1, T1', y1, B1, B1', p1, p1', ks, k, hT1, hT1', hr1, hr1', -, -, -, hxs, -, -, -, hnb, hnt, -, hf', -, -,
        -, -, -, hgt'⟩ := guardCheck_spec hc
      rw [hT] at hT1; cases hT1
      rw [hT'] at hT1'; cases hT1'
      rw [hr'] at hr1'; cases hr1'
      obtain ⟨-, -, hge2, hty2⟩ := guardTyped_spec hgt'
      obtain ⟨hsh, hq, hl0, hlx, hd0, hdx, hy0, hy0x⟩ := hs
      have hlen : ps.length = (erase_all (paramTysOf T0)).length := ids_fit_exactly_length (ids_fit_erase hids)
      obtain ⟨b0', p0', he'⟩ := encLamBody_guardWrap C.names (K_of C) R0.program (interpInsts C R0 T0 ps b) []
        hl0 hlx (ctx_types_zip hq hlen) hd0 hdx hy0 hy0x (T := erase (resTyOf T0)) (by rw [← hsh]; exact hty) (by
          rw [hr1]; simp only [erase]; exact hnb) (by
      rw [hr1]; simp only [erase]; exact guard_noTuple hnt)
      rw [← hsh] at he'
      replace hg' := hg'.trans (by rw [he', setGuard_guardWrap _ hlx])
      refine ⟨rfl, f, [], ps, _, _, _, hlk _ hg', ids_fit_enc _ (ids_fit_erase hids), rfl, rfl,
        .inr (.inr ⟨_, zip_params ps (erase_all (paramTysOf T0)), b, _, hgt, hty, hg, encParams_zip _ _ _, hu1, hpe,
          ps0, refParams T', y, y0, b0', p0', p', guardInsts Re p', he', rfl, hq, hl0, hlx, hd0, hdx, hy0, hy0x,
          fun z hz => ?_, hge2, fun c hc' => ?_⟩)⟩
      · rcases hf' z (fvE_sound _ hz) with e | e
        · exact .inl e
        · exact .inr (hxs ▸ e)
      · rw [Inox.QEquiv.type_of_ctx_congr (P := Re.program) (gt := guardInsts Re p') hO [] p' c _ hc', hxs]
        exact hty2
  · obtain ⟨hds, g', us', ps, pts', r', b, hl, hids, hts, hu, ht⟩ := addedSig_facts hi hmc hm
    exact ⟨hds, g', us', ps, pts', r', b, hl, hids, hts, hu, .inl ⟨_, addedInsts_ok hi hmc, ht⟩⟩

/-- **The instances of the encoded input that `instsFitCheck` accepts fit the input.** -/
theorem instsFit_of {O : Oracle} (hO : O.SoundRest) (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0) (hE : InterpsEncodable C R0)
    (h : unintDeclCheckP C R0 = true) (hat : unintsAtCheck C R0 = true) (hEG : InterpsEncodableG C R0)
    (hid : InterpsDeclared R0) (hW : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hel : elemsOk C.plain = true) (hQS : InterpsQSkel R0)
    {Gi G0 : List Inst} (hwi : ∃ ga, TypeOfSubst.Within R0.program Gi ga)
    (hif : instsFitCheck C R0 Re Gi G0 = true) :
    InstsFit C.names (K_of C) R0.program Re.program := by
  simp only [instsFitCheck, Bool.and_eq_true] at hif
  obtain ⟨⟨hG, hmc⟩, hfn⟩ := hif
  obtain ⟨ga, hwi⟩ := hwi
  have hF := progFit_of hb hpf hef
  refine ⟨fun t ht => by show erase (erase t) = t; rw [erase_erase, ht], refines_erase_self,
    fun x e hx => hx ▸ freshOf_not_free e, rfl, fun x t => fv_erase x t, encSigs C R0 Re ++ genSigs C R0, copiesFit_append (copiesFit_of hF hG
      fun g nm tparams ids pts r body hl => ?_), fun f us ts u hd hdu => ?_, fun t d hd hdt he => ?_,
    fun f us ts u hm => (List.mem_append.1 hm).elim (encInterp_of hO hi hb hpf hef hdc hUD hE h hmc hQS)
      (encInterp_gen hi hb hpf hef hdc hUD hat hEG hQS)⟩
  · obtain ⟨hm, a, b, c, d, e, he⟩ := lookup_fun_some hl
    simp only [FunDef.FunDef.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
    have h1 := List.all_eq_true.1 hfn _ hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h1
    rcases h1 with ⟨rfl, h1⟩ | ⟨⟨⟨⟨hcl, hcle⟩, hgr⟩, hG1⟩, hgen⟩
    · left
      obtain ⟨i, him, hio⟩ := List.any_eq_true.1 h1
      refine ⟨rfl, ?_⟩
      obtain ⟨g', us, ts, u⟩ | ⟨_, _, _, _⟩ := i
      · simp only [isInstOf, decide_eq_true_eq] at hio
        subst hio
        exact ⟨us, ts, u, him⟩
      all_goals simp [isInstOf] at hio
    · exact .inr (copyFit_gen hF hcl hcle hG1 hgr hwi hgen)
  · rcases hUD f us ts u hd with ⟨rfl, T0, ts', u', hT, he, hts, hu, -, hk, -⟩ |
        ⟨xs, Ts, U, js, hx, hlen, hpo, -, -, -, -, -, -, -, -⟩
    · obtain ⟨ha, -⟩ := unintDeclCheckP_spec h (unintTyOf_mem hT)
      obtain ⟨h1, h2⟩ := erase_arrow he ha
      rw [hts, hu, ← h1, ← h2]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨_, mem_inSigs (entryAt_mem hk) hT ha, rfl⟩))
    · exact List.mem_append_right _ (genSigs_of_decl hat h hid hW hel hx hlen hpo hd hdu)
  · change C.sig.drop.map Prod.snd = some d at hd
    obtain ⟨⟨w, d'⟩, hS, rfl⟩ := Option.map_eq_some_iff.1 hd
    change C.sig.dropTys.any (tyEq _) = true at hdt
    obtain ⟨T, hm, hT⟩ := List.any_eq_true.1 hdt
    cases tyEq_eq hT
    have hk : (K_of C).elemTy t = t := by show erase t = t; exact he
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2
      ⟨dropInterp C.names w d' (encTy C.names ((K_of C).elemTy t)), ?_, ?_⟩))
    · refine List.mem_append_right _ ?_
      show _ ∈ (match C.sig.drop with | some (w, d) => dropInterps C.names w d C.sig.dropTys | none => [])
      rw [hS]
      exact List.mem_flatMap.2 ⟨_, hm, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · rw [hk]
      simp [dropInterp, erase_all, erase, encTy, erase_enc, he]

/-- **The uninterpreted functions of the encoded input have typed interpretations.** -/
theorem interped_out {O : Oracle} (hO : O.SoundRest) (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0) (hE : InterpsEncodable C R0)
    (h : unintDeclCheckP C R0 = true) (hmc : mergeSigsCheck C Re = true)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program) (hQS : InterpsQSkel R0) :
    Interped Re.program (encSigs C R0 Re) :=
  interped_enc (progFit_of hb hpf hef) hIF fun _ _ _ _ hm => encInterp_of hO hi hb hpf hef hdc hUD hE h hmc hQS hm

end

end Inox.BagInput
