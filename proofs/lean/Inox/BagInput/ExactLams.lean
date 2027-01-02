/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.VarFns
public import Inox.BagInput.ClosureHook
public import Inox.BagInput.SolutionAt
public import Inox.FnTyAdmits
public import Inox.FnSortsArg
public import Inox.Joined.TypedAdm
public import Inox.BagInput.TypedLams
public import Inox.CrossKind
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
# The oracle of the encoded input admits the closures of its lambdas

`varOracle_lams`: the oracle `varOracle` admits the closures of the lambdas `es` of the encoded input
(`Oracle.AdmitsLams`; `InputRead.lams Re` in the assembly), where `exactLamsCheck` holds. This is the form that
`linkedWhy_sound` takes. The lambdas have parameters, results and captured values of any of the types that
quantifiers may range over: a closure of the encoded input that Inox types relates to a closure of the input
that is of the type, as functions of the input are typed where their encodings are (`fnTy_fn_back`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- The elements of `checkedAt` are typed in the input where they relate and check. -/
theorem ownedBack_of_checkedAt (hbl : belowCheck C = true) (hfx : ElemsFixed O C Re) {inv bi eq b1 b2 : Id}
    (hB : BaseCore O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) inv bi eq b1 b2) {n i m : Nat} (h : checkedAt C (checkedRanges C R0 Re m) n i = true) :
    OwnedBack O R0.program (relAt O C R0 Re) (elemsAt C) i := by
  rw [checkedAt, Bool.and_eq_true] at h
  have hi : i < top C := by
    by_contra hi
    rw [sig_quant_ge hi] at h
    cases h.1
  have hb : ∀ i, i < top C → kindBelow (top C) (elemKindAt C.sig i) = true := fun i hi => by
    simp only [belowCheck, Bool.and_eq_true, List.all_eq_true] at hbl
    exact hbl.1.1.1.1 i (List.mem_range.2 hi)
  have hc := checked_move (S := C.sig.noPreds.sig) (S' := sigOf C) (T0 := elemTy C.elems)
    (κ := elemKindAt C.sig.noPreds) (T0' := elemsAt C) (κ' := κOf C) (n := top C)
    (D' := fun j => C.sig.sig.quant j = true) rfl (fun i => elemsAt_lt) (fun i => κOf_lt) hb
    (fun _ _ hd => hd)
    (checkedCheck_sound n h.2) (hb i hi)
  rw [← elemsAt_lt hi, show elemKindAt C.sig.noPreds i = κOf C i from (κOf_lt hi).symm] at hc
  exact elems_ownedBack hB (distinctAlike_of hB.sound hB.typing) (sortsChecked_of hbl hfx m) hc

/-- The elements that quantifiers range over are typed in the input where they relate to a typed value and
check, where `elemsCheck` holds. -/
theorem elemsBack_of_check (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hbl : belowCheck C = true) {n : Nat} (he : elemsCheck C R0 Re n = true)
    (hW : ∀ d, (sigOf C).sorts C.names.wbag ≠ some d) :
    ∀ i ∈ C.pairs, BackE O R0.program Re.program C.names (relAt O C R0 Re) (elemsAt C) (sigOf C) i := by
  intro i hm hq gt v v' hr hv hv'
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO hTW hR hok h hi hc
  by_cases hl : i < top C
  swap
  · obtain ⟨a, he, hk⟩ := sigOf_quant_ge hl hq
    have hc' : Encoded.Checked (sigOf C) (elemsAt C) (κOf C) (fun j => (sigOf C).quant j = true)
        (fun _ _ _ => False) (elemsAt C i) (κOf C i) := by rw [he, hk]; exact .tparam a
    exact elems_ownedBack hB.toBaseCore (distinctAlike_of hB.sound hB.typing) (P := Re.program) (fun _ _ _ hg => hg.elim) hc' gt v v' hr hv'
  rw [sigOf_quant_lt hl] at hq
  have he := List.all_eq_true.1 he i hm
  simp only [pairElem, hq, Bool.not_true, Bool.false_or, Bool.or_eq_true] at he
  rcases he with he | he
  · exact ownedBack_of_checkedAt hbl hfx hB.toBaseCore he gt v v' hr hv'
  obtain ⟨hI, hR⟩ := coverCheck_alikes hO hok h hbl (sigOfCheck_keysCov hc) hF hB.toBaseCore
  refine elems_pairBack hB (sigOk_sound hok.1) (Coverage.funs_parts hok hF).2.2 hW
    (fun i h => ownedBack_of_checkedAt hbl hfx hB.toBaseCore h) (pairSorts_of hbl n)
    (fun s args k hs => (hI s args k (keepAll_sub _ hs)).back) (fun s args _ tps _ hl => (hR s args tps hl).back)
    ?_ gt v v' hr hv hv'
  have hbe : ∀ i, i < top C → kindBelow (top C) (elemKindAt C.sig i) = true := fun i hi => by
    simp only [belowCheck, Bool.and_eq_true, List.all_eq_true] at hbl
    exact hbl.1.1.1.1 i (List.mem_range.2 hi)
  rw [κOf_lt hl]
  have := pairCheck_sound n he
  rw [← elemsAt_lt hl] at this
  exact sigOf_eq (C := C) ▸ pairTy_move (fun i => elemsAt_lt) (fun i => κOf_lt) hbe (fun _ h => foElem_sigOf (C := C) h) this (hbe i hl)

/-- The check of the lambdas `es` of the encoded input that `varOracle_lams` takes, where the oracle admits
only encodings at some types: they encode lambdas of the certificate `Cc` of the input (`encLamsCheck`), the
types of functions are as `exactFnsCheck` says, and the captured values are of types of `argFnTyCheck`. -/
def exactLamsCheck (C : Coverage) (g : List (Id × Kind) → Expr → Kind) (R0 Re : InputRead) (Gi Ge : List Inst)
    (Cc : List (LambdaEntry × LamCert)) (es : List LamEntry) : Bool :=
  (exactFns C).isEmpty || exactFnsCheck C && encLamsCheck R0.program Re.program Gi Ge C.names C.sig C.elems g
    (argFnTyCheck C false (argSorts C)) Cc (exactFns C) es && otherLamsCheck Re.program Ge C.names (exactFns C) es

/-- Whether the constructor `c` of `s`, at fields that the encoder gives (`o`), has fields of kinds of `crossK` and no
equality of its own. -/
def crossCtor (R0 : InputRead) (X : Id → Bool) (s c : Id) (o : Option (Id × List (Id × Kind))) : Bool :=
  match o with
  | some (s', fs) => s' != s || (sort_equality R0.program c).isNone && crossKs X (fs.map Prod.snd)
  | none => true

/-- The sorts of the input whose values that are the same share their encodings (`CrossSorts`). -/
def crossSorts (C : Coverage) (R0 : InputRead) : List Id :=
  keepAll (fun X s => R0.ctors.all fun
      | .Constructor c _ _ =>
        crossCtor R0 X.contains s c (C.sig.sig.ctors c) && crossCtor R0 X.contains s c (C.sig.sig.pctors c))
    (R0.sorts.length + 1) (R0.sorts.map fun | .Sort s _ _ _ => s)

theorem crossSorts_ok {C : Coverage} {R0 : InputRead} :
    CrossSorts (sigOf C) R0.program (crossSorts C R0).contains := by
  intro c c' s0 fs0 hl s fs hc hs
  have hk := List.contains_iff_mem.1 hs
  unfold crossSorts at hk
  have hk := keepAll_all _ _ _ hk
  have hm := List.all_eq_true.1 hk _ (Inox.TypeOfSubst.lookup_ctor_mem hl)
  obtain ⟨_, _, e⟩ := (Inox.Simplified.lookup_ctor_mem hl).2
  cases e
  simp only [Bool.and_eq_true] at hm
  have key : ∀ {o}, crossCtor R0 (crossSorts C R0).contains s c o = true → o = some (s, fs) →
      sort_equality R0.program c = none ∧ crossKs (crossSorts C R0).contains (fs.map Prod.snd) = true := by
    rintro _ h rfl
    simpa [crossCtor] using h
  exact hc.elim (key hm.1) (key hm.2)

/-- Whether a function of the input at the type and kind `p` gives equal results at equal arguments: these share their
encodings (`crossK`), or functions whose results are of a type of `congTy` don't tell them apart (`congTy`), or they are
tuples of such values. -/
def congFn (C : Coverage) (R0 : InputRead) (X : Id → Bool) : Ty × Kind → Bool
  | (.FunctionType ts u, .fn ks k) => crossKs X ks && foKind (foOf C.sig) k && elemsFo C.sig.sig.foElem k ||
    outcomeTy R0.ctors R0.sorts u && mixKs X (congTy R0.ctors R0.sorts) ts ks
  | _ => false

/-- The lambdas `es` of the encoded input that `varOracle` types (`varOracle_lams`): those that encode lambdas of
the certificate `Cc` of the input at types of `exactFns` whose functions are also of their types where
their encodings are (`argFnTyCheck`), and that give equal results at equal arguments (`congFn`). -/
def typedExact (C : Coverage) (g : List (Id × Kind) → Expr → Kind) (R0 Re : InputRead) (Gi Ge : List Inst)
    (Cc : List (LambdaEntry × LamCert)) (es : List LamEntry) : List LamEntry :=
  let X := crossSorts C R0
  typedLams R0.program Re.program Gi Ge C.names C.sig C.elems g (argFnTyCheck C false (argSorts C)) Cc
    ((exactFns C).filter fun p => argFnTyCheck C true (argSorts C) p.1 p.2 && congFn C R0 X.contains p) es

/-- The oracle `O1` types the lambdas of `typedExact` that encode lambdas of the certificate `Cc` whose closures have
values of their types under the oracle `O` of the input (`FnRuns`). -/
def CarriesLams (O O1 : Oracle) (C : Coverage) (g : List (Id × Kind) → Expr → Kind) (R0 Re : InputRead)
    (Gi Ge : List Inst) (Cc : List (LambdaEntry × LamCert)) (es : List LamEntry) : Prop :=
  ∀ Ct : List (LambdaEntry × LamCert), (∀ c ∈ Ct, c ∈ Cc) →
    O.RunsLams R0.program (Ct.map fun | (.LambdaEntry ps b ctx, _) => (ps, b, ctx)) →
      O1.TypesLams Re.program (typedExact C g R0 Re Gi Ge Ct es)

/-- What the typing of functions of the input takes of the input: evaluation keeps closures admissible (`Keeps`),
at the types of functions that the encoded program admits only the encodings of. -/
structure InKeeps (O : Oracle) (C : Coverage) (R0 Re : InputRead) (plain : Ty → Prop) : Prop where
  keeps : Keeps O R0.program plain
  plain : ∀ t k, FnsTyAt (sigOf C) C.names (TeOf C.elems) (OwnedBoth O R0.program Re.program C.names (relAt O C R0 Re)
    (elemsAt C) (sigOf C) (TeOf C.elems)) (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C)
    (fun b s args k => (b, s, args, k) ∈ argSorts C) false t k → erase t = t → plain t

theorem argFnTyCheck_sound {ok okp : Nat → Prop} (h : ∀ i ∈ C.own, ok i) (hp : ∀ i ∈ C.pairs, okp i) {b : Bool}
    {Y : List (Bool × Id × List Ty × Kind)} {t : Ty} {k : Kind} (hc : argFnTyCheck C b Y t k = true) :
    FnsTyAt C.sig.sig C.names (TeOf C.elems) (PartOk (TeOf C.elems) ok okp)
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ Y) b t k ∧
      argFo (foOf C.sig) k = true := by
  simp only [argFnTyCheck, Bool.and_eq_true] at hc
  exact ⟨fnTyCheck_sound h hp _ (Nat.lt_succ_self _) hc.1, hc.2⟩

/-- The functions of the encoded program are the encodings of those of the input, at the types of functions of the
coverage that may take values of the sorts `Y`. -/
def AdmitsSorts (O : Oracle) (C : Coverage) (R0 Re : InputRead) (Y : List (Bool × Id × List Ty × Kind)) : Prop :=
  ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (OwnedBoth O R0.program Re.program C.names (relAt O C R0 Re)
      (elemsAt C) (sigOf C) (TeOf C.elems)) (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C)
      (fun b s args k => (b, s, args, k) ∈ Y) (.FunctionType ts u) (.fn ks k) →
    erase (.FunctionType ts u) = .FunctionType ts u → argFo (foOf C.sig) (.fn ks k) = true →
    Admits O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
      (.FunctionType ts u) (.fn ks k)

/-- **The functions of the encoded program are the encodings of those of the input**, at the types of functions where
`varOracle` admits only encodings, where the checks hold: by `fnTy_admits`, where the sorts `Y` that these functions
may take are as `SortsArg` says. -/
theorem admitsSorts_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hG : exactFnsCheck C = true) {Y : List (Bool × Id × List Ty × Kind)} (hYs : ∀ e ∈ Y, e ∈ argSorts C)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re Y) :
    AdmitsSorts (varOracle O C R0 Re Ls) C R0 Re Y := by
  by_cases hx : exactFns C = []
  · intro ts u ks k hft _ _
    have := (hft.fn_inv (coverCheck_fo_sigOf h).2).1
    rw [hx] at this
    cases this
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
  have hae := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hlS : (varOracle O C R0 Re Ls).lambdas R0.program = O.lambdas R0.program := by
    simp [varOracle, encOracle, Oracle.splice, Oracle.withAnswers, hne]
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  have hlt := cover_elems_lt h hc
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf C.elems) (elemTy C.elems) [] [] :=
    ⟨fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.1 i T h,
      fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.1 i T h, hcov.2.2.1,
      fun i T h hq => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.2.2 i T h hq⟩
  have r0 := Inox.Bridge.resolve_empty hO1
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
  have hW : ∀ d, (sigOf C).sorts C.names.wbag ≠ some d := fun d hd =>
    hpl _ (hB.sortsS _ d.1 d.2 hd).1
  have ownd : ∀ i ∈ C.own, OwnedC (varOracle O C R0 Re Ls) Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i ∧
      OwnedBack (varOracle O C R0 Re Ls) R0.program (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i :=
    fun i hi => ⟨own_of_check hbl hB hfx how i hi,
      ownedBack_of_checkedAt hbl hfx hB.toBaseCore (List.all_eq_true.1 how i hi)⟩
  have both := fun i hm => And.intro (elems_of_check hO1 hT1 hR1 hok h hi hc hbl hel i hm)
    (elemsBack_of_check hO1 hT1 hR1 hok h hi hc hbl hel hW i hm)
  have hel0 : elemsOk C.plain = true := by
    have h0 := h
    simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
    exact h0.1.1.1.1.1.1.1.2
  have same := elems_same hB.toBaseCore (coverCheck_fo_sigOf h).1 (fun i hi => ⟨κOf_fo hel0 (.inr hi), elemsFo_κOf hel0 i hi⟩)
  have hap := fun ks k f f' hr => apply_alike_base hB (fun _ _ => sigOf_noEqs hc) hSo hFn hR1 (ftOf_same hs) ht0 (ks := ks) (k := k)
    (f := f) (f' := f') hr
  -- the input admits the functions that check
  have hAd : ∀ t ps b e, admissible (varOracle O C R0 Re Ls) R0.program
      ((varOracle O C R0 Re Ls).lambdas R0.program) t (.ClosureV ps b e) = true →
      admitted (varOracle O C R0 Re Ls) R0.program t (.ClosureV ps b e) = true := fun t ps b e hv => by
    rw [had1]
    rw [hlS, ← hae] at hv
    unfold admitted
    simp only [hv, hTWF R0.program _ _, Bool.or_true, Bool.and_self]
  -- the types of functions are their own types in the coverage
  have at0 : ∀ {ok : Ty → Prop} {X : Ty → Kind → Prop} {D : Bool → Id → List Ty → Kind → Prop},
      (∀ b s args k, D b s args k → (varOracle O C R0 Re Ls).resolve [] (.ADTType s args) = .ADTType s args) →
      ∀ {b : Bool} {t : Ty} {k : Kind}, FnsTyAt (sigOf C) C.names (TeOf C.elems) ok X D b t k → erase t = t →
        t = atTy (elemTy C.elems) C.elems t :=
    by
      intro ok X D hD b t k hft he
      have := atTy_eq hO1 hre hT0 hD hft (by rw [r0]; exact he)
      rwa [r0] at this
  have hasm : C.sig.asms = true → ∀ {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind},
      (.FunctionType ts u, .fn ks k) ∈ exactFns C →
      ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks) := fun ha ts u ks k hg => by
    have := hG _ hg
    simp only [Bool.and_eq_true, ha, Bool.not_true, Bool.false_or] at this
    exact (argTyCheck_sound _ (Nat.lt_succ_self _) this.2.2).grow hS
  -- each function that the input admits at these types has an encoding
  have hfw0 : ∀ ts u ks k, (.FunctionType ts u, .fn ks k) ∈ exactFns C →
      erase (.FunctionType ts u) = .FunctionType ts u → ∀ f,
      admitted (varOracle O C R0 Re Ls) R0.program ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) f = true →
      ∃ w f', equiv_value f w = true ∧ Rel (varOracle O C R0 Re Ls) Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C)
        (sigOf C) (.fn ks k) w f' := fun ts u ks k hg he f hv => by
    rw [r0, had1] at hv
    obtain ⟨w, f', q, h1, -⟩ := hf _ _ (exactFns_sub _ hg) he f (.inr hv)
    rw [hro, hrel, hveq] at h1
    exact ⟨w, f', q, h1⟩
  have henc0 : ∀ ts u ks k, (.FunctionType ts u, .fn ks k) ∈ exactFns C →
      ((sigOf C).cmpArgs ks = true → ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      AdmitsEnc (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) (.fn ks k) := fun ts u ks k hg hcmp he => by
    rw [r0]
    exact admitsEnc_of hO hTW hR hok hng h hi hc hne hf hx ⟨exactFns_sub _ hg, he, C.elems, [], [], ts, u, ks, k, hcov,
      rfl, (r0 _).symm, hcmp⟩
  intro ts u ks k hft he hkf
  have hD := hY.alike
  have hDd := hY.det
  have hDb := hY.back
  have up : ∀ {ok : Ty → Prop} {b t k}, FnsTyAt (sigOf C) C.names (TeOf C.elems) ok
      (fun t k => (t, k) ∈ exactFns C ∧ atTy (elemTy C.elems) C.elems t = t) (fun b s args k => (b, s, args, k) ∈ Y) b t k →
      FnsTyAt (sigOf C) C.names (TeOf C.elems) ok (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C)
        (fun b s args k => (b, s, args, k) ∈ argSorts C) b t k :=
    fun h => h.mono (fun _ h => h) (fun _ _ h => by rw [h.2]; exact h.1) fun _ _ _ _ => hYs _
  have hdt : (sigOf C).asms = false ∨ ∀ ts u ks k, ((.FunctionType ts u, .fn ks k) ∈ exactFns C ∧
      atTy (elemTy C.elems) C.elems (.FunctionType ts u) = .FunctionType ts u) →
        erase (.FunctionType ts u) = .FunctionType ts u →
        ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks) := by
    by_cases ha : C.sig.asms = true
    · exact .inr fun ts u ks k hg _ => hasm ha hg.1
    · exact .inl (show C.sig.asms = false by simpa using ha)
  have hft := (hft.within he hkf (Nat.lt_succ_self _)).mono (fun _ h => h) (G' := fun t k => (t, k) ∈ exactFns C ∧
    atTy (elemTy C.elems) C.elems t = t) (fun t k hb => by
      have := at0 (fun b s args k h => (hD b s args k h).1 []) hb.2.2.1 hb.2.2.2.1
      have h1 : (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C := hb.1
      rw [← this] at h1
      exact ⟨h1, this.symm⟩) fun _ _ _ _ h => h
  have := fnTy_admits hB hR1 hk.keeps hkS.keeps hSo hFn ht0 (ftOf_same hs)
    (hna fun _ _ h => by exact ⟨_, exactFns_sub _ h.1⟩) (coverCheck_fo_sigOf h).1
    (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hcov hap hD hDd hDb
    (fun t k hft => hk.plainA C.elems [] [] hcov t k (up hft))
    (fun t k hft het => by rw [r0]; exact hkS.plain t k (up hft) het) same hW hAd hdt
    (fun ts u ks k hg he => hfw0 ts u ks k hg.1 he)
    (fun ts u ks k hg hcmp he => henc0 ts u ks k hg.1 hcmp he)
    _ (Nat.lt_succ_self _) hft he hkf
  rwa [r0] at this

/-- `AdmitsSorts` at all sorts of the coverage gives `ExactAdmits`. -/
theorem exactAdmits_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hG : exactFns C ≠ [] → exactFnsCheck C = true)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C)) : ExactAdmits O C R0 Re Ls := by
  intro hx t0 k0 hfa0
  have ad := @admitsSorts_of _ _ _ _ _ hO hTW hR hTWF hok hng h hi hc hU hne htot hsc _ hbl how hel hpl _ hf _ _ hk hkS (hG hx) _
    (fun _ h => h) hY
  have hG := hG hx
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  simp only [exactFnsCheck, Bool.and_eq_true] at hG
  have hG := fun p hp => List.all_eq_true.1 hG.2 p hp
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hR1 hok h hi hc
  have ownd : ∀ i ∈ C.own, OwnedC (varOracle O C R0 Re Ls) Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i ∧
      OwnedBack (varOracle O C R0 Re Ls) R0.program (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i :=
    fun i hi => ⟨own_of_check hbl hB hfx how i hi,
      ownedBack_of_checkedAt hbl hfx hB.toBaseCore (List.all_eq_true.1 how i hi)⟩
  have hW : ∀ d, (sigOf C).sorts C.names.wbag ≠ some d := fun d hd =>
    hpl _ (hB.sortsS _ d.1 d.2 hd).1
  have both := fun i hm => And.intro (elems_of_check hO1 hT1 hR1 hok h hi hc hbl hel i hm)
    (elemsBack_of_check hO1 hT1 hR1 hok h hi hc hbl hel hW i hm)
  obtain ⟨hm, he, Te, tys, tys', ts, u, ks, k, hTy, e2, e, hcm⟩ := id hfa0
  rw [hO1.resolve] at e
  dsimp only at e
  subst e2
  clear hcm hfa0
  revert hm he
  generalize (varOracle O C R0 Re Ls).resolve_all tys ts = ts' at e
  generalize (varOracle O C R0 Re Ls).resolve tys u = u' at e
  subst e
  clear hTy ts u
  rename_i ts u
  intro he hm
  rw [← (exactFns_or C).resolve_left hx] at hm
  have hg := hG _ hm
  simp only [Bool.and_eq_true] at hg
  obtain ⟨-, hg, -⟩ := hg
  obtain ⟨hft, hkf⟩ := argFnTyCheck_sound ownd both hg
  exact ad _ _ _ _ (hft.move (sigOf_extends hfa)) he hkf

/-- **The oracle `varOracle` admits the lambdas of the encoded input**, where the checks hold and the input
admits its own, and types those of `typedExact` where those of the input have values of their types. -/
theorem varOracle_lams (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C)) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    {g : List (Id × Kind) → Expr → Kind} {Gi Ge : List Inst} (hGi : InstsHold R0.program Gi)
    (hGe : InstsHold Re.program Ge) {Cc : List (LambdaEntry × LamCert)} {es : List LamEntry}
    (hx : exactFns C ≠ []) (hl : exactLamsCheck C g R0 Re Gi Ge Cc es = true)
    (hin : O.AdmitsTyped R0.program (Cc.map fun | (.LambdaEntry ps b ctx, _) => (ps, b, ctx))) :
    (varOracle O C R0 Re Ls).AdmitsLams Re.program es ∧
      CarriesLams O (varOracle O C R0 Re Ls) C g R0 Re Gi Ge Cc es := by
  simp only [exactLamsCheck, Bool.or_eq_true, List.isEmpty_iff, hx, false_or, Bool.and_eq_true] at hl
  obtain ⟨⟨hG, hcl⟩, hfr⟩ := hl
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
  have hae := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hlS : (varOracle O C R0 Re Ls).lambdas R0.program = O.lambdas R0.program := by
    simp [varOracle, encOracle, Oracle.splice, Oracle.withAnswers, hne]
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  have hcov0 := tysAt_cover hO hTW hok h hi hc (Q := (sigOf C).quant)
  have hlt := cover_elems_lt h hc
  have hTe : typesBelow C C.elems = true := by
    simp only [typesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact fun p hp => ⟨hre p hp, hlt p hp⟩
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf C.elems) (elemTy C.elems) [] [] :=
    ⟨fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.1 i T h,
      fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.1 i T h, hcov.2.2.1,
      fun i T h hq => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.2.2 i T h hq⟩
  have r0 := Inox.Bridge.resolve_empty hO1
  -- the types of functions are their own types in the coverage
  have at0 : ∀ {ok : Ty → Prop} {X : Ty → Kind → Prop} {b : Bool} {t : Ty} {k : Kind},
      FnsTyAt (sigOf C) C.names (TeOf C.elems) ok X (fun b s args k => (b, s, args, k) ∈ argSorts C) b t k → erase t = t →
        t = atTy (elemTy C.elems) C.elems t :=
    fun hft he => by
      have := atTy_eq hO1 hre hT0 (fun b s args k h => (hY b s args k h).1 []) hft (by rw [r0]; exact he)
      rwa [r0] at this
  have hex := fun {ok X Y} hY {ts u ks k} =>
    @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ hTe hcov ok X Y hY ts u ks k
  have ex : exactFns C = C.fnKinds := (exactFns_or C).resolve_left hx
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
  have hW : ∀ d, (sigOf C).sorts C.names.wbag ≠ some d := fun d hd =>
    hpl _ (hB.sortsS _ d.1 d.2 hd).1
  have ownd : ∀ i ∈ C.own, OwnedC (varOracle O C R0 Re Ls) Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i ∧
      OwnedBack (varOracle O C R0 Re Ls) R0.program (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i :=
    fun i hi => ⟨own_of_check hbl hB hfx how i hi,
      ownedBack_of_checkedAt hbl hfx hB.toBaseCore (List.all_eq_true.1 how i hi)⟩
  have both := fun i hm => And.intro (elems_of_check hO1 hT1 hR1 hok h hi hc hbl hel i hm)
    (elemsBack_of_check hO1 hT1 hR1 hok h hi hc hbl hel hW i hm)
  have hel0 : elemsOk C.plain = true := by
    have h0 := h
    simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
    exact h0.1.1.1.1.1.1.1.2
  have same := elems_same hB.toBaseCore (coverCheck_fo_sigOf h).1 (fun i hi => ⟨κOf_fo hel0 (.inr hi), elemsFo_κOf hel0 i hi⟩)
  have hap := fun ks k f f' hr => apply_alike_base hB (fun _ _ => sigOf_noEqs hc) hSo hFn hR1 (ftOf_same hs) ht0 (ks := ks) (k := k)
    (f := f) (f' := f') hr
  -- the input admits the functions that check
  have hAd : ∀ t ps b e, admissible (varOracle O C R0 Re Ls) R0.program
      ((varOracle O C R0 Re Ls).lambdas R0.program) t (.ClosureV ps b e) = true →
      admitted (varOracle O C R0 Re Ls) R0.program t (.ClosureV ps b e) = true := fun t ps b e hv => by
    rw [had1]
    rw [hlS, ← hae] at hv
    unfold admitted
    simp only [hv, hTWF R0.program _ _, Bool.or_true, Bool.and_self]
  have hp : ∀ t k, FnsTyAt (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems))
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C) false t k → erase t = t →
      plain (encTy C.names ((varOracle O C R0 Re Ls).resolve [] t)) :=
    fun t k hft => hk.plainA C.elems [] [] hcov t k hft
  have hadm : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems))
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C) (.FunctionType ts u) (.fn ks k) →
      (atTy (elemTy C.elems) C.elems (.FunctionType ts u), .fn ks k) ∈ exactFns C →
      ((sigOf C).cmpArgs ks = true → ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) (.fn ks k) :=
    fun ts u ks k hft hg hcmp he => hex (fun b s args k h => (hY b s args k h).1) hft hg hcmp he
  have hdt : (sigOf C).asms = false ∨ ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems)) (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C) (.FunctionType ts u)
      (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u →
      ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks) := by
    by_cases ha : C.sig.asms = true
    · refine .inr fun ts u ks k hft he => ?_
      have hg := (hft.fn_inv (coverCheck_fo_sigOf h).2).1
      rw [← at0 hft he] at hg
      have := hG _ hg
      simp only [Bool.and_eq_true, ha, Bool.not_true, Bool.false_or] at this
      exact (argTyCheck_sound _ (Nat.lt_succ_self _) this.2.2).grow hS
    · exact .inl (show C.sig.asms = false by simpa using ha)
  have hfw : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems)) (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C) (.FunctionType ts u)
      (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u → ∀ f,
      admitted (varOracle O C R0 Re Ls) R0.program ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) f = true →
      ∃ w f', equiv_value f w = true ∧ Rel (varOracle O C R0 Re Ls) Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C)
        (sigOf C) (.fn ks k) w f' := by
    intro ts u ks k hft he f hv
    have hg := (hft.fn_inv (coverCheck_fo_sigOf h).2).1
    rw [← at0 hft he] at hg
    rw [r0, had1] at hv
    obtain ⟨w, f', q, h1, -⟩ := hf _ _ (exactFns_sub _ hg) he f (.inr hv)
    rw [hro, hrel, hveq] at h1
    exact ⟨w, f', q, h1⟩
  have fnsTy : ∀ {b t k}, argFnTyCheck C b (argSorts C) t k = true →
      FnsTyAt (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (sigOf C) (TeOf C.elems))
        (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C) b t k ∧ argFo (foOf C.sig) k = true :=
    fun hc => (argFnTyCheck_sound ownd both hc).imp (·.move (sigOf_extends hfa)) id
  have hE : (fun _ => veq O R0.program : Nat → Value → Value → Bool) =
      fun _ => veq (varOracle O C R0 Re Ls) R0.program := by rw [hveq]
  have hvo : varOracle O C R0 Re Ls = encOracle O R0.program Re.program C.names (relAt O C R0 Re)
      (fun _ => veq O R0.program) (elemsAt C) (sigOf C) ↑(exactFns C) Ls := by
    unfold varOracle; rw [exactSet_of_nil hng]
  rw [hvo]
  have hcap : ∀ T k, argFnTyCheck C false (argSorts C) T k = true → erase T = T → ∀ v',
      (encOracle O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
        (sigOf C) ↑(exactFns C) Ls).has_type Re.program (.Env [] []) v' (encTy C.names T) = true →
      ∃ v, (encOracle O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
          (sigOf C) ↑(exactFns C) Ls).has_type R0.program (.Env [] []) v T = true ∧
        RelE (encOracle O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
          (sigOf C) ↑(exactFns C) Ls) Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
          (elemsAt C) (sigOf C) k v v' ∧
        admissible (encOracle O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
          (elemsAt C) (sigOf C) ↑(exactFns C) Ls) R0.program ((encOracle O R0.program Re.program C.names
            (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C) ↑(exactFns C) Ls).lambdas
              R0.program) T v = true := by
    intro T k hbT he v' hv
    rw [← hvo] at hv ⊢
    change ∃ v, (varOracle O C R0 Re Ls).has_type R0.program (.Env [] []) v T = true ∧
      RelE (varOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
        (sigOf C) k v v' ∧
      admissible (varOracle O C R0 Re Ls) R0.program ((varOracle O C R0 Re Ls).lambdas R0.program) T v = true
    rw [hE, hrel]
    obtain ⟨hft, hkf⟩ := fnsTy hbT
    have := (fnTyAt_alike hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs)
      (hna fun _ _ h => by exact ⟨_, exactFns_sub _ h⟩) (coverCheck_fo_sigOf h).1
      (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hcov hap
      hY.alike
      (hft.mono (fun _ h => h.imp (fun _ h => h.1) fun _ h => h.1) (fun _ _ h => h) fun _ _ _ _ h => h) hp hadm he hkf).2.2.1
    rw [r0] at this
    obtain ⟨v, h1, h2⟩ := (this [] []).back v' hv
    exact ⟨v, h1, h2.1.1, hkS.keeps.typed T he (hkS.plain T k hft he) [] v h1⟩
  refine ⟨encOracle_admitsLams hO hTW hR hne hGi hGe hS hcl hB.erased
    (fun O' hO' => KeysK.at keysK_sigOf hO' C.names (elemsAt C)) (fun ts u ks k hm => ?_) hcov0
    hcap hin (fun ts u ks k hm f f' hr hadf h1 h2 cg => ?_)
    (fun t v => hTWF Re.program t v) hfr, fun Ct hsub hnat => ?_⟩
  · have := hG _ hm
    simp only [Bool.and_eq_true] at this
    exact tyEq_eq this.1.1
  · rw [← hvo] at hr hadf h1 h2 cg ⊢
    change RelE (varOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
        (sigOf C) (.fn ks k) f f' at hr
    rw [hE, hrel] at hr
    have hg := hG _ hm
    simp only [Bool.and_eq_true] at hg
    obtain ⟨⟨he, -⟩, hg, -⟩ := hg
    have he := tyEq_eq he
    obtain ⟨hft, hkf⟩ := fnsTy hg
    have low : ∀ {b t k}, FnsTyAt (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program Re.program
        C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (sigOf C) (TeOf C.elems))
        (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C) b t k →
        FnsTyAt (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems))
          (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C)
          b t k :=
      fun h => h.mono (fun _ h => h.imp (fun _ h => h.1) fun _ h => h.1) (fun _ _ h => h) fun _ _ _ _ h => h
    have he2 := he
    simp only [erase, Ty.FunctionType.injEq] at he2
    have hkf2 := hkf
    simp only [argFo, Bool.and_eq_true] at hkf2
    obtain ⟨-, -, hts, hu⟩ := hft.fn_inv (coverCheck_fo_sigOf h).2
    have hD3 := hY.alike
    have hDd := hY.det
    have hDb := hY.back
    have := fnTy_fn_back hB hR1 hSo hFn ht0 (ftOf_same hs)
      (hna fun _ _ h => by exact ⟨_, exactFns_sub _ h⟩) (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2
      (paramFo_of hpk) hFn.2.2.2 hs hcov hap hD3 hp hadm same hdt hfw hk.keeps hkS.keeps hAd
      hDd (hna (G := fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C)
        (fun _ _ h => ⟨_, exactFns_sub _ h⟩) ⟨_, _, _, (hft.fn_inv (coverCheck_fo_sigOf h).2).1⟩)
      (hdt.imp id fun h => h _ _ _ _ (low hft) he)
      (by
        rw [r0]
        exact hkS.plain _ _ hts (by simp only [erase, he2.1])) (low hts) (low hu) he hkf
      (fnTy_back hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs)
      (hna fun _ _ h => by exact ⟨_, exactFns_sub _ h⟩) (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2
        (paramFo_of hpk) hFn.2.2.2 hs hcov hap hD3 hp hadm same hdt hfw hkS.keeps hDd hDb
        (fun t k hft het => by rw [r0]; exact hkS.plain t k hft het)
        hAd hW hu he2.2 hkf2.2) hr
      (by rw [r0]; exact admissible_of_admitted hadf)
      (by rw [r0, Inox.Bridge.resolve_all_empty hO1]; exact h1) (by rw [Inox.Bridge.resolve_all_empty hO1]; exact h2)
      cg
    rwa [r0] at this
  · refine encOracle_typesLams hO hTW hR hne hGi hGe hS hB.erased
      (fun O' hO' => KeysK.at keysK_sigOf hO' C.names (elemsAt C)) (fun ts u ks k hm => ?_) hcov0
      hcap (fun ps b ctx hm => hin ps b ctx (by
        obtain ⟨c, hc, e⟩ := List.mem_map.1 hm
        exact List.mem_map.2 ⟨c, hsub c hc, e⟩)) hnat (fun ts u ks k hm f f' hr hadf hrun => ?_)
      (fun ts u ks k hm f f' hr hadf ht => ?_)
    · have := hG _ (List.mem_filter.1 hm).1
      simp only [Bool.and_eq_true] at this
      exact tyEq_eq this.1.1
    · obtain ⟨hm, hg⟩ := List.mem_filter.1 hm
      obtain ⟨hg, hcf⟩ := Bool.and_eq_true_iff.1 hg
      simp only [congFn, Bool.or_eq_true, Bool.and_eq_true] at hcf
      rw [← hvo] at hr
      change RelE (varOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
        (sigOf C) (.fn ks k) f f' at hr
      rw [hE, hrel] at hr
      have he := hG _ hm
      simp only [Bool.and_eq_true] at he
      have he := tyEq_eq he.1.1
      obtain ⟨hft, hkf⟩ := fnsTy hg
      have hft := hft.mono (ok' := PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems)) (fun _ h => h.imp (fun _ h => h.1) fun _ h => h.1) (fun _ _ h => h) fun _ _ _ _ h => h
      obtain ⟨hgg, -, hts, hu⟩ := hft.fn_inv (coverCheck_fo_sigOf h).2
      have := fnTy_congr hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs)
        (hna fun _ _ h => by exact ⟨_, exactFns_sub _ h⟩) (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2
        (paramFo_of hpk) hFn.2.2.2 hs hcov hap hY.alike hp hadm same hdt hfw hY.det
        (hna (G := fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C)
          (fun _ _ h => ⟨_, exactFns_sub _ h⟩) ⟨_, _, _, hgg⟩)
        (hdt.imp id fun h => h _ _ _ _ hft he) hts hu he hkf
        hr
        (by rw [r0, hlS, ← hae]; exact hadf)
        (by rw [r0, Inox.Bridge.resolve_all_empty hO1]; exact (splice_answer_of (q := .function_has_type R0.program (.Env [] []) f ts u) rfl).trans hrun.typed)
        (by rw [Inox.Bridge.resolve_all_empty hO1]; exact (splice_answer_of (q := .function_terminates R0.program (.Env [] []) f ts) rfl).trans hrun.ends)
        crossSorts_ok (A' := .admitted O R0.program) (fun vs hv => by
          rw [Inox.Bridge.resolve_all_empty hO1] at hv ⊢
          exact hrun.args vs ((splice_answer_of (q := .have_types R0.program (.Env [] []) vs ts) rfl).symm.trans hv))
        (hcf.imp (fun ⟨⟨hks, hk1⟩, hk2⟩ => ⟨⟨hk1, elemsFo_mono (fun _ h => foElem_sigOf h) _ hk2⟩, hks⟩) fun ⟨hu, hm⟩ =>
          ⟨_, by rw [Inox.Bridge.resolve_all_empty hO1]; exact hm, fun vs ws hv hw hs => by
            have hag : AgreeAt R0.program O.answer (varOracle O C R0 Re Ls).answer := fun q hq =>
              (splice_answer_of hq).symm
            rw [Inox.Bridge.resolve_all_empty hO1] at hv hw hs
            simp only [← apply_oracle hO.toSoundRest hO1.toSoundRest hag,
              ← same_upto_oracle hO.toSoundRest hO1.toSoundRest hag, apply_with_answer', same_upto_with_answer] at hs ⊢
            exact hrun.mix hu vs ws ((splice_answer_of (q := .have_types R0.program (.Env [] []) vs ts) rfl).symm.trans hv)
              ((splice_answer_of (q := .have_types R0.program (.Env [] []) ws ts) rfl).symm.trans hw) hs⟩)
      exact (splice_answer_of (q := .congruent R0.program f) rfl).symm.trans this
    · obtain ⟨hm, hg⟩ := List.mem_filter.1 hm
      replace hg := (Bool.and_eq_true_iff.1 hg).1
      rw [← hvo] at hr hadf ht ⊢
      change RelE (varOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
        (sigOf C) (.fn ks k) f f' at hr
      rw [hE, hrel] at hr
      have he := hG _ hm
      simp only [Bool.and_eq_true] at he
      have he := tyEq_eq he.1.1
      obtain ⟨hft, hkf⟩ := fnsTy hg
      have := (fnTyAt_alike hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs)
        (hna fun _ _ h => by exact ⟨_, exactFns_sub _ h⟩) (coverCheck_fo_sigOf h).1
        (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hcov hap
        hY.alike
        (hft.mono (fun _ h => h.imp (fun _ h => h.1) fun _ h => h.1) (fun _ _ h => h) fun _ _ _ _ h => h) hp hadm he hkf).2.1 rfl
      rw [r0] at this
      exact (this [] []).pair f f' ⟨hr, hadf⟩ ht

/-- **The functions that `varOracle` admits at the types of `exactFns` give values of the type of their results**, where
the checks hold: such a function encodes one of the input whose results at values of the types of its parameters are of
the type of its results, and so are those of the encoding. It may be of no type of functions without refinements, as it
may not terminate at some of these values, where the one of the input is only of a type that refines the type. -/
theorem varOracle_typed (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C)) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hG : exactFnsCheck C = true) {ts : List Ty} {u : Ty}
    {k : Kind} (hm : (.FunctionType ts u, k) ∈ exactFns C) {f' : Value}
    (hv' : admitted (varOracle O C R0 Re Ls) Re.program (encTy C.names (.FunctionType ts u)) f' = true) :
    FnTyping.ParamsAre (varOracle O C R0 Re Ls) (.Env [] []) (encTys C.names ts) f' ∧
      (varOracle O C R0 Re Ls).function_has_type Re.program (.Env [] []) f' (encTys C.names ts) (encTy C.names u) = true ∧
      TypeDet (varOracle O C R0 Re Ls) Re.program (.TupleType (encTys C.names ts)) := by
  have hx : exactFns C ≠ [] := fun e => by rw [e] at hm; cases hm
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
  have hae := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hlS : (varOracle O C R0 Re Ls).lambdas R0.program = O.lambdas R0.program := by
    simp [varOracle, encOracle, Oracle.splice, Oracle.withAnswers, hne]
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  have hcov0 := tysAt_cover hO hTW hok h hi hc (Q := (sigOf C).quant)
  have hlt := cover_elems_lt h hc
  have hTe : typesBelow C C.elems = true := by
    simp only [typesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact fun p hp => ⟨hre p hp, hlt p hp⟩
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf C.elems) (elemTy C.elems) [] [] :=
    ⟨fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.1 i T h,
      fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.1 i T h, hcov.2.2.1,
      fun i T h hq => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.2.2 i T h hq⟩
  have r0 := Inox.Bridge.resolve_empty hO1
  -- the types of functions are their own types in the coverage
  have at0 : ∀ {ok : Ty → Prop} {X : Ty → Kind → Prop} {b : Bool} {t : Ty} {k : Kind},
      FnsTyAt (sigOf C) C.names (TeOf C.elems) ok X (fun b s args k => (b, s, args, k) ∈ argSorts C) b t k → erase t = t →
        t = atTy (elemTy C.elems) C.elems t :=
    fun hft he => by
      have := atTy_eq hO1 hre hT0 (fun b s args k h => (hY b s args k h).1 []) hft (by rw [r0]; exact he)
      rwa [r0] at this
  have hex := fun {ok X Y} hY {ts u ks k} =>
    @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ hTe hcov ok X Y hY ts u ks k
  have ex : exactFns C = C.fnKinds := (exactFns_or C).resolve_left hx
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
  have hW : ∀ d, (sigOf C).sorts C.names.wbag ≠ some d := fun d hd =>
    hpl _ (hB.sortsS _ d.1 d.2 hd).1
  have ownd : ∀ i ∈ C.own, OwnedC (varOracle O C R0 Re Ls) Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i ∧
      OwnedBack (varOracle O C R0 Re Ls) R0.program (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i :=
    fun i hi => ⟨own_of_check hbl hB hfx how i hi,
      ownedBack_of_checkedAt hbl hfx hB.toBaseCore (List.all_eq_true.1 how i hi)⟩
  have both := fun i hm => And.intro (elems_of_check hO1 hT1 hR1 hok h hi hc hbl hel i hm)
    (elemsBack_of_check hO1 hT1 hR1 hok h hi hc hbl hel hW i hm)
  have hel0 : elemsOk C.plain = true := by
    have h0 := h
    simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
    exact h0.1.1.1.1.1.1.1.2
  have same := elems_same hB.toBaseCore (coverCheck_fo_sigOf h).1 (fun i hi => ⟨κOf_fo hel0 (.inr hi), elemsFo_κOf hel0 i hi⟩)
  have hap := fun ks k f f' hr => apply_alike_base hB (fun _ _ => sigOf_noEqs hc) hSo hFn hR1 (ftOf_same hs) ht0 (ks := ks) (k := k)
    (f := f) (f' := f') hr
  have hp : ∀ t k, FnsTyAt (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems))
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C) false t k → erase t = t →
      plain (encTy C.names ((varOracle O C R0 Re Ls).resolve [] t)) :=
    fun t k hft => hk.plainA C.elems [] [] hcov t k hft
  have hadm : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems))
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C) (.FunctionType ts u) (.fn ks k) →
      (atTy (elemTy C.elems) C.elems (.FunctionType ts u), .fn ks k) ∈ exactFns C →
      ((sigOf C).cmpArgs ks = true → ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) (.fn ks k) :=
    fun ts u ks k hft hg hcmp he => hex (fun b s args k h => (hY b s args k h).1) hft hg hcmp he
  have fnsTy : ∀ {b t k}, argFnTyCheck C b (argSorts C) t k = true →
      FnsTyAt (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (sigOf C) (TeOf C.elems))
        (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C) b t k ∧ argFo (foOf C.sig) k = true :=
    fun hc => (argFnTyCheck_sound ownd both hc).imp (·.move (sigOf_extends hfa)) id
  have hg := hG _ hm
  split at hg
  swap
  · simp at hg
  next ts u ks k heq =>
  cases heq
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨he, -⟩, hg, -⟩ := hg
  have he := tyEq_eq he
  obtain ⟨hft, hkf⟩ := fnsTy hg
  obtain ⟨-, hcmp, hts, hu⟩ := hft.fn_inv (coverCheck_fo_sigOf h).2
  have he2 := he
  simp only [erase, Ty.FunctionType.injEq] at he2
  simp only [argFo, Bool.and_eq_true] at hkf
  have low : ∀ {b t k}, FnsTyAt (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program Re.program
      C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (sigOf C) (TeOf C.elems))
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C) b t k →
      FnsTyAt (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
      (sigOf C) (TeOf C.elems))
        (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C)
        b t k :=
    fun h => h.mono (fun _ h => h.imp (fun _ h => h.1) fun _ h => h.1) (fun _ _ h => h) fun _ _ _ _ h => h
  have hal := fun {b t k} hft => fnTyAt_alike hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs)
    (hna fun _ _ h => by exact ⟨_, exactFns_sub _ h⟩) (coverCheck_fo_sigOf h).1
    (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hcov hap hY.alike (low (b := b) (t := t) (k := k) hft) hp hadm
  have a1 := (hal hts (by simp only [erase, he2.1]) (by simp only [argFo]; exact hkf.1)).2.2.1
  have a2 := (hal hu he2.2 hkf.2).2.1 rfl
  rw [r0] at a1 a2
  have enc := (admitsEnc_of hO hTW hR hok hng h hi hc hne hf hx (t := .FunctionType ts u) (k := .fn ks k)
    ⟨exactFns_sub _ hm, he, C.elems, [], [], _, _, _, _, hcov, rfl, (r0 _).symm, hcmp⟩).enc
  obtain ⟨g, -, hfit, hrel⟩ := enc _ hv'
  have hte : erase_all (encTys C.names ts) = encTys C.names ts := by rw [erase_all_enc, he2.1]
  have hue : erase (encTy C.names u) = encTy C.names u := by rw [erase_enc, he2.2]
  -- the types of the arguments are of the coverage, so the typing of these is determined
  have hdet : TypeDet (varOracle O C R0 Re Ls) Re.program (.TupleType (encTys C.names ts)) := fun v => by
    have := (a1 [] []).wf v
    rwa [encTy] at this
  refine ⟨?_, ?_, hdet⟩
  · obtain ⟨vars, T, hfn, heT, hfT⟩ := hfit.results
    refine paramsAre_enc hO1 hrel ?_
    cases T <;> try exact hfn.elim
    · simp only [erase, Ty.FunctionType.injEq] at heT
      exact heT.1 ▸ (fn_parts hO1 hT1 hfT).1
    · simp only [erase, Ty.FunctionType.injEq] at heT
      exact heT.1 ▸ (FnTyping.pi_parts hO1 hT1 hfT).1
  have := fht_of_results (vars := []) (f := f') (u := encTy C.names u) hO1 hT1 hte hdet fun qa hqa vs n r hvs hr => ?_
  · rwa [hue] at this
  rw [hue]
  have tv : (varOracle O C R0 Re Ls).has_type Re.program (.Env [] []) (.TupleV vs)
      (encTy C.names (.TupleType ts)) = true := by
    rw [encTy]
    exact (tupleV_iff hO1 hT1).2 hvs
  obtain ⟨w, w1, w2, -⟩ := (a1 [] []).back _ tv
  obtain ⟨ws, _, rfl, -⟩ := rel_tuple_inv w2.1.choose_spec.1 rfl
  obtain ⟨m, r1, e1, h1⟩ := (apply_alike_ad hR1 hk.keeps hap ⟨hrel, admissible_of_admitted hv'⟩).back ws vs w2 qa hqa n r hr
  have := hfit.result hO1 hT1 hT1.hopeful_consistentC e1 ((tupleV_iff hO1 hT1).1 w1)
  exact (a2 [] []).pair _ _ h1 this

/-- **The results of the functions that `varOracle` admits hold functions that it admits**, where the checks hold: a
function that it admits at a type of `exactFns` encodes one of the input whose results at values of the types of its
parameters are of the type of its results, and so are those of the encoding. -/
theorem varOracle_resAdm (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C)) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hG : exactFns C ≠ [] → exactFnsCheck C = true) :
    ResAdm (varOracle O C R0 Re Ls) Re.program := by
  by_cases hx : exactFns C = []
  · exact (varOracle_admitsAll hng hx (hTWF _)).resAdm
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hG := hG hx
  have hGs := hG
  simp only [exactFnsCheck, Bool.and_eq_true] at hG
  have hG := fun p hp => List.all_eq_true.1 hG.2 p hp
  refine resAdm_of hO1 hT1 fun Ts U f hv => ?_
  obtain ⟨ps, b, e, rfl⟩ : ∃ ps b e, f = .ClosureV ps b e := by
    unfold admitted at hv
    cases f <;> simp only [Bool.and_false, Bool.false_eq_true] at hv
    exact ⟨_, _, _, rfl⟩
  by_cases hg : ∃ T k, (T, k) ∈ exactFns C ∧ erase (.FunctionType Ts U) = encTy C.names T
  · obtain ⟨T, k, hm, hT⟩ := hg
    have hg := hG _ hm
    split at hg
    swap
    · simp at hg
    next ts u ks k heq =>
    cases heq
    simp only [Bool.and_eq_true] at hg
    have he := tyEq_eq hg.1.1
    refine .inr (.inl fun qa hqa vs hvs n r hr => ?_)
    obtain ⟨-, h1, hdet⟩ := varOracle_typed hO hTW hR hok hng h hi hc hU hne htot hsc hbl how hel hpl hf hEx hY hk hGs hm
      (f' := .ClosureV ps b e) (by rwa [← admitted_erase (t := .FunctionType Ts U) (by rw [hT, erase_enc, he])])
    simp only [erase, encTy, Ty.FunctionType.injEq] at hT
    rw [hT.1] at hvs
    rw [hT.2]
    have hte : erase_all (encTys C.names ts) = encTys C.names ts := by rw [← hT.1, erase_all_erase_all]
    rw [Inox.Encoded.wfc_answer hT1 hqa (hT1.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (hdet (.TupleV vs)))] at hvs
    have := (Inox.Joined.fht_with hO1 hT1 h1 hqa hr).2 hvs
    exact this
  · by_cases hb : inert_expr b = true
    · exact .inl ⟨_, _, _, rfl, hb⟩
    have hee := erase_erase (.FunctionType Ts U)
    have ha : ¬∃ ts u k, (.FunctionType ts u, k) ∈ exactFns C ∧
        Held Re.program (encTy C.names (.FunctionType ts u)) (erase (.FunctionType Ts U)) := fun hh => by
      unfold admitted at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hv
      have := hv.2.resolve_left hb
      change encAdmits O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
        (sigOf C) (exactSet C R0) Re.program (erase (.FunctionType Ts U)) _ = true at this
      rw [exactSet_of_nil hng, encAdmits, ite_eq_right (fun h => hg h.2), ite_eq_left ⟨rfl, hh⟩] at this
      cases this
    refine .inr (.inr fun ts u ps b e hh hc => ?_)
    have het := hh.erased (erase_erase U)
    have hh' : Held Re.program (.FunctionType ts u) (erase (.FunctionType Ts U)) := by
      simp only [erase]; exact .res hh
    unfold admitted
    simp only [hc, Bool.true_and, Bool.or_eq_true]
    right
    change encAdmits O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) (exactSet C R0) Re.program (erase (.FunctionType ts u)) _ = true
    rw [het, exactSet_of_nil hng, encAdmits, ite_eq_right, ite_eq_right, tagAdmits_eq (by simp)]
    · exact hTWF _ _ _
    · rintro ⟨-, ts1, u1, k1, hm, h1⟩
      exact ha ⟨_, _, _, hm, h1.trans hh'⟩
    · rintro ⟨-, T, k, hm, h1⟩
      have hg := hG _ hm
      split at hg
      · next heq => cases heq; exact ha ⟨_, _, _, hm, h1 ▸ hh'⟩
      · simp at hg

end

end Inox.BagInput
