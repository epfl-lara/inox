/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.ClosureHook
public import Inox.BagInput.AdmHooksOf
public import Inox.BagInput.BaggedTps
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
# The calls of functions with type parameters at the instances of the input

`fitCheckP` takes a function with type parameters only where the types of the elements of its body
don't mention them (`polyPlain`), since `FnsFit` asks for its calls at any type arguments. A call of
`Fit` is one of an instance of the input, which `instances_ok` types, and a call that the encoder takes
(`callOkOf`): at erased type arguments of `okTy` where the body of the function has elements of types
that mention its type parameters.

`fitCheckQ` also takes these functions (`polyNonPlain`): the call is the call of `polyFuns` at the elements of
its type arguments (`callFit_inst`). The invariants of sorts with type parameters are still of `polyPlain`
(`invsPlainCheck`), since the input may construct such a sort at any type arguments.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- **Functions with type parameters whose bags mention them**: a function of the coverage with type
parameters, as `funFitsP` asks but `polyPlain`. -/
def polyNonPlain (C : Coverage) : FunDef → Bool
  | .FunDef g tparams _ pts r _ =>
    polyOk C && polyOf C g == some tparams && !polyPlain C g && polyTotal C g &&
      C.sig.funsAt.all (fun e => e.1 != g || atOk C e) && bagsInL C tparams pts && bagsIn C tparams r &&
      match tparamElems C g tparams with
      | some js => match C.sig.sig.funs g js, pkinds C [] pts, pkind C [] r with
        | some (ks, k), some ks', some k' => kindsEq ks ks' && kindEq k k'
        | _, _, _ => false
      | none => false

/-- A function of the input fits as `funFitsP` asks, or as `polyNonPlain` asks. -/
def funFitsQ (C : Coverage) (d : FunDef) : Bool := funFitsP C d || polyNonPlain C d

/-- **The invariants of sorts with type parameters don't make bags that mention them**: the input may
construct such a sort at any type arguments. -/
def invsPlainCheck (C : Coverage) (R0 : InputRead) : Bool :=
  C.sig.invs.all fun e => !genOf C e.1 || erasedCall C e.2 || R0.funs.all fun d => match d with
    | .FunDef g _ _ _ _ _ => g != e.2 || funFitsP C d

/-- Whether the definitions of the input `R0` are those of the signature of the coverage, with the kinds
that `K_of C` gives their types, functions with type parameters whose bags mention them included
(`fitAll_polyQ`). -/
def fitCheckQ (C : Coverage) (R0 : InputRead) : Bool :=
  fitBase C R0 && R0.funs.all (funFitsQ C) &&
    (invsPlainCheck C R0 && match lookup_sort R0.sorts C.names.wbag with | .Ok _ => false | _ => true)

section
variable {C : Coverage} {R0 : InputRead}

theorem invFit_of (hi : invsPlainCheck C R0 = true) (gt : List Inst) :
    InvFit C R0 gt := by
  intro s g hs hg
  simp only [invsPlainCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hi
  rcases hi _ (lookup_mem hs) with (h | h) | h
  · simp [hg] at h
  · -- the encoder takes every call of a function of `erasedCall`
    intro _ _ _ _ _ _ _ _ _ _ _ hco
    simp [callOkOf, show erasedCall C g = true from h] at hco
  · refine FnFit.fitIn (fnFit_poly fun tparams ids pts r body hl => ?_) gt
    have := h _ (lookup_fun_some hl).1
    simpa using this

/-- The type arguments of an instance are those of its type parameters. -/
theorem mem_zip_subst {tparams : List Id} (hnd : tparams.Nodup) : ∀ {us : List Ty},
    us.length = tparams.length → ∀ u ∈ us, ∃ a ∈ tparams, subst_type (zip_params tparams us) (.TypeParameter a) = u := by
  induction tparams with
  | nil => intro us hl u hu; cases us with
    | nil => cases hu
    | cons _ _ => simp at hl
  | cons x xs ih =>
    intro us hl u hu
    cases us with
    | nil => cases hu
    | cons v vs =>
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨x, .head _, by simp [subst_type, zip_params, ctx_type]⟩
      · obtain ⟨a, ha, e⟩ := ih (List.nodup_cons.1 hnd).2 (by simpa using hl) u hu
        have hax : a ≠ x := fun h => (List.nodup_cons.1 hnd).1 (h ▸ ha)
        refine ⟨a, .tail _ ha, ?_⟩
        simp only [subst_type, zip_params, ctx_type, hax, dite_false] at e ⊢
        exact e

/-- **The functions whose type parameters are all compared by their bodies** (`baggedTP`) have instances
at type arguments of `okTy` up to refinements, in every table that `instances_ok` accepts. -/
def BaggedOk (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ gt, instances_ok R0.program gt gt = true → ∀ g us ts u, Inst.Instance g us ts u ∈ gt →
    ∀ nm xs ids pts r body, lookup_fun R0.funs g = .Ok (.FunDef nm xs ids pts r body) →
      (∀ a ∈ xs, baggedTP C g a = true) → ∀ v ∈ us, okTy C (erase v) = true

/-- `BaggedOk` from `baggedCheck`, where the sorts with equalities fit the coverage and the input has no
sort of the name of the bags of the encoder. -/
theorem baggedOk_of (hbc : baggedCheck C R0 = true) (hgen : EqSorts C R0.sorts (eq_sorts R0.ctors R0.sorts true))
    (hW : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a) : BaggedOk C R0 := by
  intro gt hgt g us ts u hm nm xs ids pts r body hl hb v hv
  obtain ⟨_, _, _, _, _, _, hl2, hlen⟩ := instances_ok_arity (Inox.Joined.instances_ok_mem hgt _ hm)
  rw [hl] at hl2
  cases hl2
  have hlen' : us.length = xs.length := (ids_fit_exactly_length hlen).symm
  cases xs with
  | nil => cases us with
    | nil => cases hv
    | cons _ _ => simp at hlen'
  | cons a xs' =>
  have ha := hb a (.head _)
  simp only [baggedTP] at ha
  cases hys : C.bagged.lookup g with
  | none => rw [hys] at ha; cases ha
  | some ys =>
  obtain ⟨hnd, -⟩ := bagged_spec hbc hys hl
  obtain ⟨x, hx, hsx⟩ := mem_zip_subst hnd hlen' v hv
  have hxy : x ∈ ys := by
    have := hb x hx
    simp only [baggedTP, hys, Option.getD_some, List.contains_iff_mem] at this
    exact this
  have hdecl : declared_types R0.sorts us = true :=
    Inox.Encoded.instances_ok_declared (Inox.Joined.instances_ok_mem hgt _ hm)
  have hnv : noBag C.names v = true := noBags_mem (declared_noBags hW us hdecl) v hv
  have hst : TypeOfSubst.sty (zip_params (a :: xs') us) (.TypeParameter x) = erase v := by
    simp only [TypeOfSubst.sty, hsx]
  have := bagged_okTy hbc hgen hgt hm hl hys hxy (by rw [hst]; exact noBag_erase _ v hnv)
  rwa [hst] at this

/-- The elements that are only passed around of types are of these types, and no quantifier ranges over
them. -/
theorem elemTys_passOf (hel : elemsOk C.plain = true) (hfit : elemsFit C = true) : ∀ {tps : List Ty},
    (∀ t ∈ tps, noBag C.names (erase t) = true) → ElemTys (teOf C) ((erase_all tps).map (passOf C)) tps
  | [], _ => .nil
  | t :: _, h => .cons ⟨(elemsAt_passOf hel _ (erase_erase t) (h t (.head _))).symm,
      fun hq => by rw [quantOf_passOf hel hfit] at hq; cases hq⟩
      (elemTys_passOf hel hfit fun t' ht' => h t' (.tail _ ht'))

/-- **The calls of the instances of the input** are in `sigOf C`, for the functions of `funFitsQ`, at
the calls that the encoder takes: those of functions of `polyPassed` at any type arguments go to the
elements of these that are only passed around (`passOf`). -/
theorem callFit_inst (hel : elemsOk C.plain = true)
    (hfun : R0.funs.all (funFitsQ C) = true) (hW : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hbag : BaggedOk C R0) (har : sortArityCheck C R0 = true) {gt : List Inst}
    (hgt : instances_ok R0.program gt gt = true) :
    CallFit C gt := by
  intro g tps nm itps ts u hc hfi
  obtain ⟨hm, us, ts', u', he, hkey⟩ := find_instance_mem hfi
  cases he
  rw [subst_nils, erase_all_erase_all] at hkey
  obtain ⟨name, tparams, ids, pts, r, body, hl, ht1, ht2⟩ := instDecl_of_all hgt _ hm
  obtain ⟨_, _, _, _, _, _, hl2, hlen⟩ := instances_ok_arity (Inox.Joined.instances_ok_mem hgt _ hm)
  cases hl.symm.trans hl2
  obtain ⟨hmf, _, _, _, _, _, hfd⟩ := lookup_fun_some hl
  cases hfd
  have hfq := List.all_eq_true.1 hfun _ hmf
  simp only [funFitsQ, Bool.or_eq_true] at hfq
  rcases hfq with hfp | hfq
  · exact .inr (.inl (callFit_at hgt (fnFit_poly fun _ _ _ _ _ hl' => by rw [hl] at hl'; cases hl'; exact hfp) hfi))
  simp only [polyNonPlain, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true'] at hfq
  obtain ⟨⟨⟨⟨⟨⟨⟨hpo, hpf⟩, hpp⟩, hpt⟩, -⟩, hbp⟩, hbr⟩, hfi'⟩ := hfq
  have hfit := polyOk_fit hpo
  rcases polyOk_gen hel hpo hpf with hn | ⟨js, ks, k, c, ps, b, b', hP⟩
  · simp only [hn] at hfi'
    split at hfi' <;> simp_all
  simp only [hP.elems, hP.funs] at hfi'
  split at hfi'
  swap
  · cases hfi'
  rename_i ks' k' hks hk
  simp only [Bool.and_eq_true] at hfi'
  simp only [Option.some.injEq, Prod.mk.injEq] at k'
  obtain ⟨rfl, rfl⟩ := k'
  have e1 := kindsEq_eq hfi'.1
  have e2 := kindEq_eq hfi'.2
  have hlen' : itps.length = tparams.length := (ids_fit_exactly_length hlen).symm
  have hdecl : declared_types R0.sorts itps = true :=
    Inox.Encoded.instances_ok_declared (Inox.Joined.instances_ok_mem hgt _ hm)
  have h1 : ∀ is : List Nat, (is.map (elemsAt C)) = erase_all tps →
      kindsOf (K_of C) ts = ks.map (instSub C tparams (is.map (elemsAt C))).kind := by
    intro is he
    rw [he, ← hkey, instSub_erase, ← kindsOf_erase, ht1, kindsOf_erase,
      kindsOf_subst hel _ _ _ (bagsInL_sound hel _ _ hbp), pkinds_kind C _ _ hks, ← e1]
  have h2 : ∀ is : List Nat, (is.map (elemsAt C)) = erase_all tps →
      kindOf (K_of C) u = (instSub C tparams (is.map (elemsAt C))).kind k := by
    intro is he
    rw [he, ← hkey, instSub_erase, ← kindOf_erase, ht2, kindOf_erase,
      kindOf_subst hel _ _ _ (bagsIn_sound hel _ _ hbr), pkind_kind C _ _ hk, ← e2]
  have hu : ∀ is, C.sig.sig.unint g is = none := by
    intro is
    cases h' : C.sig.sig.unint g is with
    | none => rfl
    | some x => obtain ⟨ks'', k''⟩ := x; rw [polyOk_unint hpo h'] at hpf; cases hpf
  have htot : C.sig.sig.total g js = true := by rw [← polyTotal_eq hP hpf]; exact hpt
  -- every typed instance of a function of `polyBagged` has type arguments of `okTy` up to refinements
  have hbo : polyBagged C g = true → ∀ t ∈ erase_all tps, okTy C t = true := by
    intro h t ht
    have hb : ∀ a ∈ tparams, baggedTP C g a = true := by
      simp only [polyBagged, hpf, List.all_eq_true] at h; exact h
    have hok := hbag gt hgt _ _ _ _ hm _ _ _ _ _ _ hl hb
    have ht' : t ∈ erase_all itps := by rw [hkey]; exact ht
    obtain ⟨v, hv, rfl⟩ := Inox.QEquiv.mem_erase_all ht'
    exact hok v hv
  -- the calls at erased type arguments of `okTy` are at the elements of these
  have key : ∀ tps0 : List Ty, erase_all tps0 = erase_all tps → tysEq (erase_all tps0) tps0 = true →
      (∀ t ∈ tps0, okTy C t = true) → ¬ polyPassed C g = true →
      ∃ is, (sigOf C).funs g is = some (kindsOf (K_of C) ts, kindOf (K_of C) u) ∧ ElemTys (teOf C) is tps0 ∧
        (sigOf C).total g is = true ∧ is.map (elemsAt C) = erase_all tps0 := by
    intro tps0 he0 ht0 hok0 hpas
    have hc : tysEq (erase_all tps0) tps0 = true ∧ ∀ t ∈ tps0, okTy C t = true := ⟨ht0, hok0⟩
    have hkey : erase_all itps = erase_all tps0 := hkey.trans he0.symm
    have h1 : ∀ is : List Nat, (is.map (elemsAt C)) = erase_all tps0 →
        kindsOf (K_of C) ts = ks.map (instSub C tparams (is.map (elemsAt C))).kind :=
      fun is h => h1 is (h.trans he0)
    have h2 : ∀ is : List Nat, (is.map (elemsAt C)) = erase_all tps0 →
        kindOf (K_of C) u = (instSub C tparams (is.map (elemsAt C))).kind k :=
      fun is h => h2 is (h.trans he0)
    have htps : erase_all tps0 = tps0 := tysEq_eq hc.1
    have hte : ∀ t ∈ tps0, erase t = t := erase_of_mem_erase_all htps
    have hel' : ∀ t ∈ tps0, elemsAt C (bagOf C t) = t := fun t ht => (elemsAt_bagOf hel t (hte t ht) (hc.2 t ht)).1
    have hmap : (tps0.map (bagOf C)).map (elemsAt C) = tps0 := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id tps0]
      exact List.map_congr_left fun t ht => hel' t ht
    have hoa : (okArgs C ((tps0.map (bagOf C)).map (elemsAt C)) ||
        polyPassed C g && ((tps0.map (bagOf C)).map (elemsAt C)).all (noBag C.names)) = true := by
      rw [hmap, show okArgs C tps0 = true from List.all_eq_true.2 hc.2, Bool.true_or]
    have hq : polyQOk C g (tps0.map (bagOf C)) = true := polyQOk_canon hel hfit hP hpf fun i hi => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
      rw [quantOf_bagOf hel (hte t ht) (hc.2 t ht), hel' t ht]
    have hlis : (tps0.map (bagOf C)).length = tparams.length := by
      rw [List.length_map, ← htps, ← hkey, length_erase_all, hlen']
    have hm' : (tps0.map (bagOf C)).map (elemsAt C) = erase_all tps0 := by rw [hmap, htps]
    have hat : argTysAt C g ((tps0.map (bagOf C)).map (elemsAt C)) = true := by
      unfold argTysAt
      rw [hm', ← hkey]
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true]
      refine ⟨.inr fun t ht => ?_, .inr fun t ht => ?_⟩
      · obtain ⟨v, hv, rfl⟩ := Inox.QEquiv.mem_erase_all ht
        exact paramTyOk_erase _ (paramTysOk_mem (paramTysOk_declared har itps hdecl) v hv)
      · obtain ⟨v, hv, rfl⟩ := Inox.QEquiv.mem_erase_all ht
        exact keyOkC_of (paramKind_bags hel)
          (keyOkK_erase (keyOk_declared har v (declared_types_mem _ hdecl v hv)))
    refine ⟨tps0.map (bagOf C), ?_, elemTys_bagOf hel hel', sigOf_total_gen_of hP hpf hpo hlis hoa (hu _) hq hat htot, hm'⟩
    rw [sigOf_funs_gen_of hP hpf hpo hlis hoa (hu _) hq hat (fun h => hpas h.1), ← h1 _ hm', ← h2 _ hm']
  have hc2 : (tysEq (erase_all tps) tps = true ∧ ((∀ t ∈ tps, okTy C t = true) ∨ polyBagged C g = true)) ∨
      polyPassed C g = true ∨ erasedCall C g = true := by
    simp only [callOkOf, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, hpf, Option.isNone_some,
      Bool.false_eq_true, false_or, hpp] at hc
    tauto
  by_cases hpas : polyPassed C g = true
  swap
  · rcases hc2 with hc' | hc' | hE
    · -- the type arguments are erased and of `okTy`, which those of the functions of `polyBagged` are
      refine .inl ?_
      obtain ⟨is, h1, h2, h3, -⟩ := key tps rfl hc'.1 (by
        rcases hc'.2 with h | h
        · exact h
        · intro t ht; exact hbo h t (by rw [tysEq_eq hc'.1]; exact ht)) hpas
      exact ⟨is, h1, h2, h3⟩
    · exact absurd hc' hpas
    · -- a function of `erasedCall`, at the elements of the erasures of the type arguments
      simp only [erasedCall, Bool.and_eq_true] at hE
      obtain ⟨⟨hce, hbg⟩, hsr⟩ := hE
      obtain ⟨is, h1', h2', h3', hmE⟩ := key (erase_all tps) (erase_all_erase_all _)
        (by rw [erase_all_erase_all]; exact tysBeq_refl _) (hbo hbg) hpas
      have hsk : (foKind (foOf C.sig) k = true ∧ elemsIn (fun _ => false) k = true) ∧ foCtors C.sig = true := by
        simpa only [plainResult, hpf, hP.elems, hP.funs, Bool.and_eq_true] using hsr
      refine .inr (.inr ⟨is, h1', hce, h2', ?_, h3'⟩)
      rw [h2 is (hmE.trans (erase_all_erase_all _))]
      have hother : ∀ a, foKind (foOf C.sig) ((instSub C tparams (is.map (elemsAt C))).other a) = true ∧
          elemsIn (sigOf C).foElem ((instSub C tparams (is.map (elemsAt C))).other a) = true := fun a => by
        simp only [instSub]
        cases h : ctx_type (zip_params tparams (is.map (elemsAt C))) a with
        | none => exact ⟨rfl, rfl⟩
        | some v =>
          have hv := ctx_type_zip_mem_of h
          rw [hmE, erase_all_erase_all] at hv
          have hok := hbo hbg v hv
          simp only [okTy, Bool.and_eq_true, Bool.or_eq_true] at hok
          exact ⟨by show foKind _ (Encoded.kindOf (K_of C) v) = true; rw [kindOf_K]; exact hok.1.1.2, elemsIn_of_fo (elemsFo_kindOf v hok.1.2 hok.2)⟩
      exact ⟨_, noFnKinds_in (sigOf_fo (fo_of hsk.2)),
        foKind_ksub (fun _ => rfl) (fun a => (hother a).1) _ hsk.1.1,
        elemsIn_ksub (fun a => (hother a).2) _ hsk.1.2⟩
  refine .inl ?_
  · -- a function of `polyPassed`, at any type arguments
    have hnb : ∀ t ∈ tps, noBag C.names (erase t) = true := by
      have hd := declared_noBags hW itps hdecl
      intro t ht
      have hn : noBags C.names (erase_all tps) = true := by rw [← hkey]; exact noBags_erase _ itps hd
      have hmem : ∀ {ts : List Ty}, t ∈ ts → erase t ∈ erase_all ts := by
        intro ts h
        induction ts with
        | nil => cases h
        | cons a ts ih =>
          rcases List.mem_cons.1 h with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih h)
      exact noBags_mem hn _ (hmem ht)
    have hm' : ((erase_all tps).map (passOf C)).map (elemsAt C) = erase_all tps := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id (erase_all tps)]
      refine List.map_congr_left fun v hv => ?_
      obtain ⟨t, ht, rfl⟩ := Inox.QEquiv.mem_erase_all hv
      exact elemsAt_passOf hel _ (erase_erase t) (hnb t ht)
    have hoa : (okArgs C (((erase_all tps).map (passOf C)).map (elemsAt C)) ||
        polyPassed C g && (((erase_all tps).map (passOf C)).map (elemsAt C)).all (noBag C.names)) = true := by
      rw [hm', hpas, Bool.true_and, Bool.or_eq_true]
      refine .inr (List.all_eq_true.2 fun v hv => ?_)
      obtain ⟨t, ht, rfl⟩ := Inox.QEquiv.mem_erase_all hv
      exact hnb t ht
    have hl : localPassed C g = true := by
      simp only [polyPassed, Bool.and_eq_true] at hpas; exact hpas.1
    have hq := polyQOk_local hel hfit hP hpf hl ((erase_all tps).map (passOf C))
    have hlis : ((erase_all tps).map (passOf C)).length = tparams.length := by
      rw [List.length_map, ← hkey, length_erase_all, hlen']
    have hat : argTysAt C g (((erase_all tps).map (passOf C)).map (elemsAt C)) = true := by
      unfold argTysAt
      rw [hm', ← hkey]
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true]
      refine ⟨.inr fun t ht => ?_, .inr fun t ht => ?_⟩
      · obtain ⟨v, hv, rfl⟩ := Inox.QEquiv.mem_erase_all ht
        exact paramTyOk_erase _ (paramTysOk_mem (paramTysOk_declared har itps hdecl) v hv)
      · obtain ⟨v, hv, rfl⟩ := Inox.QEquiv.mem_erase_all ht
        exact keyOkC_of (paramKind_bags hel)
          (keyOkK_erase (keyOk_declared har v (declared_types_mem _ hdecl v hv)))
    refine ⟨(erase_all tps).map (passOf C), ?_, elemTys_passOf hel hfit hnb,
      sigOf_total_gen_of hP hpf hpo hlis hoa (hu _) hq hat htot⟩
    have hnb : ¬ (polyPassed C g = true ∧ ∀ i ∈ (erase_all tps).map (passOf C), C.sig.sig.foElem i = true) := by
      rintro ⟨-, h⟩
      cases hv : (erase_all tps).map (passOf C) with
      | nil =>
        rw [hv, List.length_nil] at hlis
        exact (polyOf_some hpf).1 (List.length_eq_zero_iff.1 hlis.symm)
      | cons i _ =>
        have hi : i ∈ (erase_all tps).map (passOf C) := by rw [hv]; exact List.mem_cons_self ..
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hi
        have := h _ hi
        rw [foElem_passOf] at this; cases this
    rw [sigOf_funs_gen_of hP hpf hpo hlis hoa (hu _) hq hat (fun h => hnb ⟨h.1, h.2.2⟩), ← h1 _ hm', ← h2 _ hm']

/-- **`Fit` with functions with type parameters whose bags mention them.** -/
theorem fit_of_polyQ (hel : elemsOk C.plain = true) (hf : fitCheckQ C R0 = true) (hU : UnintDeclGen C R0)
    (hbag : BaggedOk C R0) (har : sortArityCheck C R0 = true) {gt : List Inst} (hgt : instances_ok R0.program gt gt = true) :
    Fit C.names (sigOf C) (teOf C) (K_of C) R0.ctors R0.sorts gt [] := by
  simp only [fitCheckQ, Bool.and_eq_true] at hf
  exact fit_of_with hel hf.1.1 (invFit_of hf.2.1 gt)
    (callFit_inst hel hf.1.2 (fun a ha => by simp only [ha] at hf; exact absurd hf.2.2 (by decide)) hbag har hgt)
    (ucallFit_of hel hU (instDecl_of_all hgt))

/-- **`FitAll` with functions with type parameters whose bags mention them.** -/
theorem fitAll_polyQ (hel : elemsOk C.plain = true) (hf : fitCheckQ C R0 = true) (hU : UnintDeclGen C R0)
    (hbag : BaggedOk C R0) (har : sortArityCheck C R0 = true) : FitAll C R0 :=
  fun _ hgt => fit_of_polyQ hel hf hU hbag har hgt

theorem fitBase_of_Q (hf : fitCheckQ C R0 = true) : fitBase C R0 = true := by
  simp only [fitCheckQ, Bool.and_eq_true] at hf; exact hf.1.1

/-- `BaggedOk` from `baggedCheck` next to `fitCheckQ`. -/
theorem baggedOk_of_Q (hf : fitCheckQ C R0 = true) (hbc : baggedCheck C R0 = true) : BaggedOk C R0 :=
  baggedOk_of hbc (fitBase_eqSorts (fitBase_of_Q hf)) fun a ha => by
    simp only [fitCheckQ, Bool.and_eq_true] at hf
    simp only [ha] at hf
    exact absurd hf.2.2 (by decide)


end

end Inox.BagInput
