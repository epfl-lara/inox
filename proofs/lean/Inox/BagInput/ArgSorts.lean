/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.QuantFns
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
# The sorts that functions take

`argSorts_of`: the sorts whose fields hold functions, and that functions may take values of, are as `SortsArg` says
where `argSortsCheck` holds. They are found one layer after the other (`argLayers`), as their fields may hold functions
that take values of others: the values of a sort and those of its encoding correspond in both directions by
`detInstCheck_sound`, and are the same where these are, with the same answers, by `insts_same`,
whatever its invariant and the predicates of the types of its fields.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- The values of the type `t` of the kind `k` are the same where their encodings are, with the same answers. -/
abbrev CovSame (O : Oracle) (C : Coverage) (R0 Re : InputRead) (t : Ty) (k : Kind) : Prop :=
  ∀ d n, SameIn O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C) d t k n

/-- The values of the sorts of `D` that `sameInstCheck` accepts are the same where their encodings are, with the same
answers, where functions may take values of the sorts `Y`, and this holds of the sorts of `I`. -/
theorem sortsSame_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hG : exactFnsCheck C = true) {Y : List (Bool × Id × List Ty × Kind)}
    (hYs : ∀ e ∈ Y, e ∈ argSorts C) (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re Y)
    {I D : List (Bool × SortInst)}
    (hI : ∀ e ∈ I, CovSame (varOracle O C R0 Re Ls) C R0 Re (.ADTType e.2.1 e.2.2.1) e.2.2.2.2)
    (hD : ∀ e ∈ D, sameInstCheck C (.of R0.program Re.program) Y (I ++ D) e.2 = true) :
    ∀ e ∈ D, CovSame (varOracle O C R0 Re Ls) C R0 Re (.ADTType e.2.1 e.2.2.1) e.2.2.2.2 := by
  have hAY := admitsSorts_of hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hpl hf hk hkS hG hYs hY
  simp only [exactFnsCheck, Bool.and_eq_true] at hG
  obtain ⟨hre, hG⟩ := hG
  have hre := List.all_eq_true.1 hre
  have hG := fun p hp => List.all_eq_true.1 hG p hp
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  have hro := rel_oracle hs1 (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
    (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C)
  have had1 : ∀ t v, admitted (varOracle O C R0 Re Ls) R0.program t v = admitted O R0.program t v :=
    encOracle_admitted_Ps hO hTW hR hne
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  have hlt := cover_elems_lt h hc
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf C.elems) (elemTy C.elems) [] [] :=
    ⟨fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.1 i T h,
      fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.1 i T h, hcov.2.2.1,
      fun i T h hq => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.2.2 i T h hq⟩
  have r0 := Inox.Bridge.resolve_empty hO1
  have at0 : ∀ {ok : Ty → Prop} {X : Ty → Kind → Prop} {t : Ty} {k : Kind},
      FnsTy (sigOf C) C.names (TeOf C.elems) ok X (fun b s args k => (b, s, args, k) ∈ Y) t k → erase t = t →
        t = atTy (elemTy C.elems) C.elems t :=
    fun hft he => by
      have := atTy_eq hO1 hre hT0 (fun b s args k h => (hY b s args k h).1 []) hft (by rw [r0]; exact he)
      rwa [r0] at this
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  have hS := sigOf_grows hfa
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hR1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc
  have hna := fun {G} => varAsms (G := G) hna
  have ownd : ∀ i ∈ C.own, OwnedC (varOracle O C R0 Re Ls) Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i ∧
      OwnedBack (varOracle O C R0 Re Ls) R0.program (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i :=
    fun i hi => ⟨own_of_check hbl hB hfx how i hi,
      ownedBack_of_checkedAt hbl hfx hB.toBaseCore (List.all_eq_true.1 how i hi)⟩
  have hW : ∀ d, (sigOf C).sorts C.names.wbag ≠ some d := fun d hd =>
    hpl _ (hB.sortsS _ d.1 d.2 hd).1
  have both := fun i hm => And.intro (elems_of_check hO1 hT1 hR1 hok h hi hc hbl hel i hm)
    (elemsBack_of_check hO1 hT1 hR1 hok h hi hc hbl hel hW i hm)
  have hel0 : elemsOk C.plain = true := by
    have h0 := h
    simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
    exact h0.1.1.1.1.1.1.1.2
  have same := elems_same hB.toBaseCore (coverCheck_fo_sigOf h).1 (fun i hi => ⟨κOf_fo hel0 (.inr hi), elemsFo_κOf hel0 i hi⟩)
  have hap := fun ks k f f' hr => apply_alike_base hB (fun _ _ => sigOf_noEqs hc) hSo hFn hR1 (ftOf_same hs) ht0 (ks := ks) (k := k)
    (f := f) (f' := f') hr
  -- the types of functions, with the derivations of their types
  obtain ⟨X, hX⟩ : ∃ X : Ty → Kind → Prop, X = Owns (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls)
      R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (sigOf C) (TeOf C.elems))
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ Y)
      (foOf C.sig) := ⟨_, rfl⟩
  have hX1 : ∀ t k, X t k → (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C := fun t k h => by
    rw [hX] at h; exact h.1
  have hD3 := hY.alike
  have hDd := hY.det
  have hadm : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems))
      X (fun b s args k => (b, s, args, k) ∈ Y) (.FunctionType ts u) (.fn ks k) →
      X (.FunctionType ts u) (.fn ks k) →
      ((sigOf C).cmpArgs ks = true → ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) (.FunctionType ts u) (.fn ks k) :=
    fun ts u ks k _ hg _ he => by
      rw [hX] at hg
      exact hAY _ _ _ _ hg.2.1 he hg.2.2.2
  have hp : ∀ t k, FnsTyAt (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems))
      X (fun b s args k => (b, s, args, k) ∈ Y) false t k → erase t = t → plain (encTy C.names t) := fun t k hft ht => by
    have := hk.plainA C.elems [] [] hcov t k (hft.mono (fun _ h => h) hX1 fun _ _ _ _ => hYs _) ht
    rwa [r0] at this
  have hdt : (sigOf C).asms = false ∨ ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems)) X (fun b s args k => (b, s, args, k) ∈ Y) (.FunctionType ts u) (.fn ks k) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks) := by
    by_cases ha : C.sig.asms = true
    · refine .inr fun ts u ks k hft he => ?_
      have hg := hX1 _ _ (hft.fn_inv (coverCheck_fo_sigOf h).2).1
      rw [← at0 hft he] at hg
      have := hG _ hg
      simp only [Bool.and_eq_true, ha, Bool.not_true, Bool.false_or] at this
      exact (argTyCheck_sound _ (Nat.lt_succ_self _) this.2.2).grow hS
    · exact .inl (show C.sig.asms = false by simpa using ha)
  have hfw : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems)) X (fun b s args k => (b, s, args, k) ∈ Y) (.FunctionType ts u) (.fn ks k) →
      erase (.FunctionType ts u) = .FunctionType ts u → ∀ f,
      admitted (varOracle O C R0 Re Ls) R0.program ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) f = true →
      ∃ w f', equiv_value f w = true ∧ Rel (varOracle O C R0 Re Ls) Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C)
        (sigOf C) (.fn ks k) w f' := by
    intro ts u ks k hft he f hv
    have hg := hX1 _ _ (hft.fn_inv (coverCheck_fo_sigOf h).2).1
    rw [← at0 hft he] at hg
    rw [r0, had1] at hv
    obtain ⟨w, f', q, h1, -⟩ := hf _ _ (exactFns_sub _ hg) he f (.inr hv)
    rw [hro, hrel, hveq] at h1
    exact ⟨w, f', q, h1⟩
  -- the types of functions of the fields
  have asm := hna (G := X) fun _ _ h => by exact ⟨_, exactFns_sub _ (hX1 _ _ h)⟩
  have alike := fun {b t k} hb ht hkf => fnTyAt_alike (b := b) (t := t) (k := k) hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs)
    asm (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hcov hap hD3 hb
    (fun t k h ht => by rw [r0]; exact hp t k h ht)
    (fun ts u ks k h1 h2 h3 h4 => by rw [r0]; exact hadm ts u ks k h1 h2 h3 h4) ht hkf
  have det := fun {b t k} hb ht hkf => fnTy_det (b := b) (t := t) (k := k) hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs)
    asm (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hcov hap hD3
    (fun t k h ht => by rw [r0]; exact hp t k h ht)
    (fun ts u ks k h1 h2 h3 h4 => by rw [r0]; exact hadm ts u ks k h1 h2 h3 h4) same hdt hfw hDd hb ht hkf
  simp only [r0] at alike det
  have low : ∀ {t k}, argFnTyCheck C false Y t k = true → erase t = t →
      FnsTyAt (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (sigOf C) (TeOf C.elems))
      X (fun b s args k => (b, s, args, k) ∈ Y) false t k ∧ argFo (foOf C.sig) k = true := fun hb ht => by
    obtain ⟨h1, h2⟩ := argFnTyCheck_sound ownd both hb
    exact ⟨(hX ▸ (h1.move (sigOf_extends hfa)).owns ht h2 : FnsTyAt _ _ _ _ X _ false _ _).mono
      (fun _ h => h.imp (fun _ h => h.1) fun _ h => h.1) (fun _ _ h => h) fun _ _ _ _ h => h, h2⟩
  rintro ⟨a, s, args, args', k⟩ he
  refine insts_same hB hR1 hSo hFn ht0 (ftOf_same hs) same (coverCheck_fo_sigOf h).1
    (B := fun t k => argFnTyCheck C false Y t k = true) (fun t k hb ht => ?_) (fun ts u ks k hb ht => ?_)
    (K := fun s args k => ∃ a args', (a, (s, args, args', k)) ∈ I)
    (D := fun s args k => ∃ a args', (a, (s, args, args', k)) ∈ D) (fun s args k ⟨a, args', hm⟩ => hI _ hm)
    (fun s args k ⟨a, args', hm⟩ => ?_) ⟨a, args', he⟩
  · obtain ⟨hb, hkf⟩ := low hb ht
    exact ⟨(alike hb ht hkf).2.2.2, (det hb ht hkf).2⟩
  · obtain ⟨hb, hkf⟩ := low hb ht
    obtain ⟨hg, hcm, hts, hu⟩ := hb.fn_inv (coverCheck_fo_sigOf h).2
    have hft := FnsTyAt.fn (b := true) hg hcm hts hu
    have htf := ht
    simp only [erase, Ty.FunctionType.injEq] at ht
    simp only [argFo, Bool.and_eq_true] at hkf
    have hte : erase (.TupleType ts) = .TupleType ts := by simp only [erase, ht.1]
    have hkt : argFo (foOf C.sig) (.tuple ks) = true := by simp only [argFo]; exact hkf.1
    refine ⟨(alike hts hte hkt).2.2.1, hdt.elim (det hts hte hkt).1 fun h => ?_, (alike hu ht.2 hkf.2).2.2.2,
      (det hu ht.2 hkf.2).2, asm ⟨_, _, _, hg⟩⟩
    have := argTy_det hB hSo hFn.2.2.2 hcov (h _ _ _ _ hft htf) hte
    rwa [r0] at this
  · obtain ⟨-, -, tps, hi⟩ := fnInstCheck_sound hO1 (hD _ hm)
    exact ⟨args', tps, hi.mono fun h => (sameFldCheck_sound _ (Nat.lt_succ_self _) h).mono (fun _ _ h _ => h)
      fun s args k h => by
        obtain ⟨a, args', hm⟩ := hasSort_mem h
        exact (List.mem_append.1 hm).imp (fun h => ⟨a, args', h⟩) fun h => ⟨a, args', h⟩⟩

/-- **The sorts that functions may take are as `SortsArg` says**, where `argSortsCheck` holds. -/
theorem argSorts_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hG : exactFns C ≠ [] → exactFnsCheck C = true)
    (hs : argSortsCheck C R0.program Re.program = true) :
    SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C) := by
  by_cases hx : exactFns C = []
  · exact fun _ _ _ _ h => by simp [argSorts, hx] at h
  have hG := hG hx
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  -- the sorts of `argLayers`, and those that functions may take of them
  have args_of : ∀ I : List (Bool × SortInst), (∀ e ∈ I, (∀ Γ,
      CovEnc (varOracle O C R0 Re Ls) C R0 Re none e.1 Γ (.ADTType e.2.1 e.2.2.1) (.ADTType e.2.1 e.2.2.2.1) e.2.2.2.2 ∧
        CovDet (varOracle O C R0 Re Ls) C R0 Re none e.1 Γ (.ADTType e.2.1 e.2.2.1) (.ADTType e.2.1 e.2.2.2.1)
          e.2.2.2.2) ∧ CovSame (varOracle O C R0 Re Ls) C R0 Re (.ADTType e.2.1 e.2.2.1) e.2.2.2.2) →
      SortsArg (varOracle O C R0 Re Ls) C R0 Re (argsOf C (argSorts C) I) := by
    intro I hI b s args k hY
    obtain ⟨⟨a, s, args, args', k⟩, hm, e⟩ := List.mem_map.1 hY
    cases e
    obtain ⟨hm, h1⟩ := List.mem_filter.1 hm
    obtain ⟨he, h2, hcl, -, htf⟩ := isArgInst_sound h1
    obtain ⟨det, hsm⟩ := hI _ hm
    dsimp only at he h2 hcl det hsm ⊢
    subst h2
    have hres := fun tys => Inox.Lowered.resolve_closed hO1 tys (t := .ADTType s args)
      (by simp only [Inox.Lowered.closedTy]; exact hcl)
    obtain ⟨sm, sa⟩ := SameIn.all hsm
    have hee : erase (.ADTType s args) = .ADTType s args := by simp only [erase, he]
    obtain ⟨hE, hDt⟩ := det []
    have htd : tidyFree (keptAt C.names (sigOf C)) (.ADTType s args) = true := by
      simp only [tidyFree]; exact htf
    have ad : ∀ vars' v', (varOracle O C R0 Re Ls).has_type Re.program (.Env [] vars') v'
        (.ADTType s (encTys C.names args)) = true → admissible (varOracle O C R0 Re Ls) Re.program
          ((varOracle O C R0 Re Ls).lambdas Re.program) (encTy C.names (.ADTType s args)) v' = true := fun vars' v' hv => by
      have := hDt.admP vars' v' (sizeBelow_none _) hv
      rwa [hee] at this
    refine ⟨hres, ⟨fun ha vars vars' => ?_, fun vars vars' => ?_, sm⟩,
      ⟨fun ha v => hDt.wfS ha [] [] v (sizeBelow_none _) (varsRel_nil _ _), sa⟩,
      fun ha r r' hr hc hv => hDt.back (by simpa using ha) [] [] r r' (sizeBelow_none _) (varsRel_nil _ _) hr
        (by rw [hee]; exact hc) (by simpa only [encTy] using hv)⟩
    · rw [encTy]
      refine ⟨fun v' => hDt.wf vars vars' v' (sizeBelow_none _) (varsRel_nil _ _), fun v v' hr hv => ?_, fun v hv => ?_,
        fun v' hv => ?_⟩
      · exact hE.pair (by simpa using ha) vars vars' v v' (sizeBelow_none _) (varsRel_nil _ _) (by rw [hee]; exact hr)
          (.free htd) hv
      · obtain ⟨w, v', q, hr, ht⟩ := hE.fwd vars vars' v (sizeBelow_none _) (varsRel_nil _ _) hv
        exact ⟨w, v', q, hr.toE, ad vars' v' (ht vars' (varsRel_nil _ _))⟩
      · obtain ⟨v, hr, ht⟩ := hDt.exist vars vars' v' (sizeBelow_none _) (varsRel_nil _ _) hv
        exact ⟨v, ht, hr, ad vars' v' hv⟩
    · rw [encTy]
      refine ⟨fun v' => hDt.wf vars vars' v' (sizeBelow_none _) (varsRel_nil _ _), fun v v' hr _ => hr.2, fun v hv => ?_,
        fun v' hv => ?_⟩
      · obtain ⟨w, v', q, hr, ht⟩ := hE.fwd vars vars' v (sizeBelow_none _) (varsRel_nil _ _) hv
        have ht := ht vars' (varsRel_nil _ _)
        exact ⟨w, v', q, ⟨hr.toE, ad vars' v' ht⟩, ht⟩
      · obtain ⟨v, hr, ht⟩ := hDt.exist vars vars' v' (sizeBelow_none _) (varsRel_nil _ _) hv
        exact ⟨v, ht, ⟨hr, ad vars' v' hv⟩, hv⟩
  have key : ∀ e ∈ argLayers C R0.program Re.program (argSorts C), (∀ Γ,
      CovEnc (varOracle O C R0 Re Ls) C R0 Re none e.1 Γ (.ADTType e.2.1 e.2.2.1) (.ADTType e.2.1 e.2.2.2.1) e.2.2.2.2 ∧
        CovDet (varOracle O C R0 Re Ls) C R0 Re none e.1 Γ (.ADTType e.2.1 e.2.2.1) (.ADTType e.2.1 e.2.2.2.1)
          e.2.2.2.2) ∧ CovSame (varOracle O C R0 Re Ls) C R0 Re (.ADTType e.2.1 e.2.2.1) e.2.2.2.2 := by
    refine instLayers_all (fun I D hI hD => ?_) _ _ _ fun _ h => by cases h
    have hYs : ∀ e ∈ argsOf C (argSorts C) I, e ∈ argSorts C := fun e he => by
      obtain ⟨e, hm, rfl⟩ := List.mem_map.1 he
      exact (isArgInst_sound (List.mem_filter.1 hm).2).2.2.2.1
    simp only [Bool.and_eq_true] at hD
    have det := detInstCheck_sound hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hpl hf hk hkS hG
      (J := { refInsts C R0.program Re.program C.elems with fns := I, args := argsOf C (argSorts C) I }) hYs (args_of I hI)
      rfl rfl (fun _ _ _ _ _ hm => (hI _ hm).1) (fun e he => (hD e he).1)
    have same := sortsSame_of hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hpl hf hk hkS hG hYs (args_of I hI)
      (fun e he => (hI e he).2) (fun e he => (hD e he).2)
    exact fun e he => ⟨det e he, same e he⟩
  intro b s args k hm
  have := List.all_eq_true.1 hs _ hm
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨e, he, h0, ⟨h1, h2⟩, h3⟩ := this
  exact args_of _ key b s args k (List.mem_map.2 ⟨e, he, by simp only [argInst, h0, h1, tysEq_eq h2, kindEq_eq h3]⟩)

end

end Inox.BagInput
