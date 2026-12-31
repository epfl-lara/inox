module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.PolyFns
public import Inox.CoverageMove
public import Inox.EncodesCl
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
# Solutions at the signature with every element

`solution_of` at `sigOf C`, the signature of the coverage with the elements of every other type past
those of the coverage, whose relation of elements is `relAt`: there the values of the input relate to
encodings that the encoder makes of them for any type of bags, such as those of the bags that closures
hold. `sigOfCheck` is what this takes of the coverage past `coverCheck`: it has, for
now, no functions at type arguments, its kinds are of its elements (`belowCheck`), and so are the
elements of the scopes of its functions (`scopesBelow`) and the types of elements of the quantifiers
over functions.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The relation of the elements of bags at `sigOf C`. -/
noncomputable def relAt (O : Oracle) (C : Coverage) (R0 Re : InputRead) : Nat → Value → Value → Prop :=
  elems O R0.program Re.program C.names (elemsAt C) (sigOf C) (κOf C)

/-- The functions of the coverage are at elements of the coverage, and so are the types of elements of
their bodies. -/
def scopesBelow (C : Coverage) : Bool :=
  (C.scopes.all fun (_, is, c) => is.all (· < top C) && c.types.all (·.1 < top C)) &&
    C.scopesAt.all fun (_, _, c) => c.types.all (·.1 < top C)

theorem scopesBelow_at {C : Coverage} (h : scopesBelow C = true) {f : Id} {is : List Nat} {c : Scope}
    (hc : entryAt C.scopes f is = some c) : (∀ i ∈ is, i < top C) ∧ ∀ p ∈ c.types, p.1 < top C := by
  simp only [scopesBelow, Bool.and_eq_true] at h
  have hb := List.all_eq_true.1 h.1 _ (entryAt_mem hc)
  simpa only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using hb

/-- The functions that the coverage reads at no elements have no type parameters, and it has no others that
have values where their encodings do. -/
def plainFuns (C : Coverage) : Bool :=
  C.sig.funs.all fun e => !e.2.1.isEmpty || ((C.defs.lookup e.1).all (·.1.isEmpty) &&
    (C.sig.sig.total e.1 [] || C.sig.totalAt.all (·.1 != e.1)))

theorem plainFuns_sound {C : Coverage} (h : plainFuns C = true) {f : Id} {ks : List Kind} {k : Kind}
    (hf : C.sig.sig.funs f [] = some (ks, k)) :
    (∀ d, C.defs.lookup f = some d → d.1 = []) ∧
      ∀ tps, (sigOf C).totalAt f tps = C.sig.sig.total f [] := by
  have hf := List.all_eq_true.1 h _ (entryAt_mem hf)
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, bne_iff_ne] at hf
  have hd : ∀ d, C.defs.lookup f = some d → d.1 = [] := fun d hd => by simpa [hd] using hf.1
  have hpo : polyOf C f = none := by
    unfold polyOf
    cases hl : C.defs.lookup f with
    | none => rfl
    | some d => simp [hd d hl]
  have hpa : ∀ tps, polyAt C f tps = none := fun tps => by
    unfold polyAt; split
    · exact polyEntry_none hpo _
    · rfl
  refine ⟨hd, fun tps => ?_⟩
  rcases hf.2 with ht | ht
  · simp only [sigOf, ht, Bool.true_or]
  · have : C.sig.sig.totalAt f tps = false := by
      simp only [CSig.sig, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
      exact fun e he hef => absurd hef (ht e he)
    simp only [sigOf, this, hpa, Option.isSome_none, Bool.false_and, Bool.or_false]

/-- What `solution_at` takes of the coverage past `coverCheck`. The coverage names no sort with an
equality (`CSig.eqs`): `coverCheck_base_sigOf` takes none, as quotient certificates await the laws of
the input that `Inox.Encoded.QuotPremises` states. -/
def sigOfCheck (C : Coverage) : Bool :=
  belowCheck C && keysCovCheck C && scopesBelow C && atsOk C &&
    (C.sig.fns.all fun f => f.1.all fun p => decide (p.1 < top C)) && plainFuns C &&
    (C.fnKinds.all fun p => match p.2 with | .fn _ (.elem i) => decide (i < top C) | _ => true) &&
    C.sig.eqs.isEmpty

section
variable {C : Coverage}

theorem sigOfCheck_sound (h : sigOfCheck C = true) :
    belowCheck C = true ∧ scopesBelow C = true ∧ AtsOk C ∧
      (∀ L k t t', (L, k, t, t') ∈ C.sig.fns → ∀ p ∈ L, p.1 < top C) ∧
      ∀ t ks i, (t, .fn ks (.elem i)) ∈ C.fnKinds → i < top C := by
  unfold sigOfCheck at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hb, -⟩, hf⟩, ha⟩, hn⟩, -⟩, hk⟩, -⟩ := h
  simp only [List.all_eq_true, decide_eq_true_eq] at hn hk
  exact ⟨hb, hf, atsOk_sound ha, fun L k t t' hm => hn _ hm, fun t ks i hm => by simpa using hk _ hm⟩

theorem sigOfCheck_keysCov (h : sigOfCheck C = true) : keysCovCheck C = true := by
  simp only [sigOfCheck, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.2

theorem sigOfCheck_plainFuns (h : sigOfCheck C = true) : plainFuns C = true := by
  simp only [sigOfCheck, Bool.and_eq_true] at h
  exact h.1.1.2

theorem sigOfCheck_eqs (h : sigOfCheck C = true) : C.sig.eqs = [] := by
  simp only [sigOfCheck, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.2

/-- Where `sigOfCheck` holds, no sort of the signature has an equality. -/
theorem sigOf_noEqs (h : sigOfCheck C = true) : ∀ s, (sigOf C).eqs s = none := fun s => by
  simp [sigOf, CSig.sig, sigOfCheck_eqs h]

theorem resElems_congr {Q : Nat → Bool} {T0 T1 : Nat → Ty} :
    ∀ {is : List Nat} {us : List Ty}, (∀ i ∈ is, T0 i = T1 i) → ResElems Q T0 is us → ResElems Q T1 is us
  | [], [], _, .nil => .nil
  | i :: _, _ :: _, h, .cons hu hr => by
    rw [h i (List.mem_cons_self ..)] at hu
    exact .cons hu (resElems_congr (fun j hj => h j (List.mem_cons_of_mem _ hj)) hr)

/-- The functions of the coverage at the elements of `sigOf C`, where their scopes are below `top C`
(`scopesBelow`). -/
theorem funsDefs_elemsAt {O : Oracle} {Ps P : Program} (hsb : scopesBelow C = true)
    (hF : C.FunsDefs O Ps P (elemTy C.elems)) :
    C.FunsDefs O Ps P (elemsAt C) := by
  refine ⟨fun f is ks k tparams params body body' c hl hd hc => ?_,
    fun f tps ks k tparams params body body' c hl hd hc => ?_⟩
  swap
  · have hb := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hsb).2 _ (entryOf_mem hc)
    simp only [List.all_eq_true, decide_eq_true_eq] at hb
    obtain ⟨h1, h2, h3⟩ := hF.2 f tps ks k tparams params body body' c hl hd hc
    refine ⟨h1, h2, fun tys => ⟨fun i T hiT => ?_, fun i T hiT hq => ?_⟩⟩
    · rw [elemsAt_lt (hb _ hiT)]; exact (h3 tys).1 i T hiT
    · rw [elemsAt_lt (hb _ hiT)]; exact (h3 tys).2 i T hiT hq
  obtain ⟨hbi, hbt⟩ := scopesBelow_at hsb hc
  obtain ⟨h1, h2, h3⟩ := hF.1 f is ks k tparams params body body' c hl hd hc
  refine ⟨h1, h2, fun Q tys tps hr => ?_⟩
  obtain ⟨e1, e2⟩ := h3 Q tys tps (resElems_congr (fun i hi => elemsAt_lt (hbi i hi)) hr)
  exact ⟨fun i T hiT => by rw [elemsAt_lt (hbt _ hiT)]; exact e1 i T hiT,
    fun i T hiT hq => by rw [elemsAt_lt (hbt _ hiT)]; exact e2 i T hiT hq⟩

/-- Types of elements that resolve exactly to erased ones resolve to them up to erasure, and exactly
where quantifiers range over the elements. -/
theorem resolve_exact_of {O : Oracle} {tparams : List Id} {tps : List Ty} {Tf : Nat → Ty → Prop}
    {T0 : Nat → Ty} (he : ∀ i, erase (T0 i) = T0 i) {Q : Nat → Bool}
    (h : ∀ tys i T, Tf i T → O.resolve (bind_types tparams tps tys) T = T0 i) :
    ∀ tys, (∀ i T, Tf i T → erase (O.resolve (bind_types tparams tps tys) T) = T0 i) ∧
      ∀ i T, Tf i T → Q i = true → O.resolve (bind_types tparams tps tys) T = T0 i :=
  fun tys => ⟨fun i T hT => by rw [h tys i T hT, he], fun i T hT _ => h tys i T hT⟩

/-- What `UnintsAt` says of the entry of `f` at the elements `is`, of the kinds `ks` and `k`. -/
abbrev UnintAt (C : Coverage) (Ps P : Program) (T0 : Nat → Ty) (f : Id) (is : List Nat) (ks : List Kind) (k : Kind) :
    Prop :=
    (∃ Tu params body body', InterpIn f (is.map T0) params body Ps ∧
      InterpIn f (is.map fun i => encTy C.names (T0 i)) params body' P ∧
      Encodes C.names (sigOf C) Tu ((sigOf C).total f is) (fun x => (params.zip ks).lookup x)
        body body' k ((sigOf C).flat f is) ∧
      ∀ (O : Oracle), O.Sound → (∀ i T, Tu i T → erase (O.resolve [] T) = T0 i) ∧
        ∀ i T, Tu i T → (sigOf C).quant i = true → O.resolve [] T = T0 i) ∨
    NoInterp f (is.map T0) Ps ∧ NoInterp f (is.map fun i => encTy C.names (T0 i)) P

/-- What `Funs` assumes of the uninterpreted functions at `sigOf C`, for any sound oracle: both
programs interpret them, the interpretation of the encoded program `P` encodes that of `Ps`, and
the types of elements of the encoding resolve to those of `T0`; or neither program interprets them
there. -/
abbrev UnintsAt (C : Coverage) (Ps P : Program) (T0 : Nat → Ty) : Prop :=
  ∀ f is ks k, (sigOf C).unint f is = some (ks, k) → UnintAt C Ps P T0 f is ks k

/-- `UnintsAt` where the coverage has no uninterpreted functions. -/
theorem unintsAt_nil (hu : C.sig.unint = []) {Ps P : Program} {T0 : Nat → Ty} : UnintsAt C Ps P T0 :=
  fun f is _ _ h => by
    have : unintTParams C f = none := by simp [unintTParams, hu]
    simp [sigOf, CSig.sig, hu, entryAt, polyUnint_none this] at h

/-- The functions of `sigOf C`, from the functions of the coverage (`Coverage.FunsDefs`) and its
uninterpreted functions at `sigOf C` (`UnintsAt`), where its entries at type arguments are of `polyAt`. -/
theorem funs_sigOf {O : Oracle} (hO : O.Sound) (hok : C.Ok) (hfa : AtsOk C)
    (hpf : plainFuns C = true) (hsb : scopesBelow C = true) {Ps P : Program}
    (hFs : C.FunsDefs O Ps P (elemsAt C)) (hU : UnintsAt C Ps P (elemsAt C)) :
    Funs O Ps P C.names (elemsAt C) (sigOf C) := by
  obtain ⟨h1, h3, h4⟩ := Coverage.funs_parts hok hFs
  have hX := sigOf_extends (C := C) hfa
  refine ⟨fun f is ks k h => ?_, fun f is ks k h => ?_, fun f tps ks k h => ?_, h4⟩
  · rw [sigOf_funs] at h
    cases hc : C.sig.sig.funs f is with
    | some x =>
      rw [hc, Option.some_or] at h
      cases h
      have ht : (sigOf C).total f is = C.sig.sig.total f is := by
        have : polyFuns C f is = none := by simp [polyFuns, hc]
        have hpu : polyUnint C f is = none := by simp [polyUnint, hc]
        rw [sigOf_total, this, hpu, Option.isSome_none, Bool.false_and, Bool.or_false, Bool.false_and, Bool.or_false]
      have hD := hok.2.1
      simp only [defsCheck, bodiesCheck, Bool.and_eq_true] at hD
      have hall := List.all_eq_true.1 hD.1.1 _ (entryAt_mem hc)
      dsimp only at hall
      split at hall
      · next tparams params body body' c hd hsc =>
        obtain ⟨i1, i2, hr⟩ := hFs.1 f is ks k tparams params body body' c hc hd hsc
        have hb := scopesBelow_at hsb hsc
        refine ⟨TeOf c.types, tparams, params, body, body', i1, i2,
          ht ▸ (encodesCheck_sound hall).move hX, fun tys tps hrs => ?_⟩
        obtain ⟨e1, e2⟩ := hr _ tys tps (hrs.mono hX.quantQ)
        refine ⟨e1, fun i T hiT hq => e2 i T hiT (.inl ⟨rfl, ?_⟩)⟩
        have hq' : quantOf C i = true := hq
        simpa only [quantOf, hb.2 _ hiT, ↓reduceIte] using hq'
      · cases hall
    | none =>
      rw [hc, Option.none_or] at h
      exact polyFuns_funs hO hok hfa hFs h
  · rcases hU f is ks k h with ⟨Tu, params, body, body', i1, i2, he, hr⟩ | hn
    · exact .inl ⟨Tu, params, body, body', i1, i2, he, hr O hO⟩
    · exact .inr hn
  · change ((C.sig.sig.funs f []).or (C.sig.sig.funsAt f tps)).or (polyAt C f tps) = some (ks, k) at h
    replace h : (C.sig.sig.funs f []).or (polyAt C f tps) = some (ks, k) := by
      cases hna : C.sig.sig.funsAt f tps with
      | none => rwa [hna, Option.or_none] at h
      | some x =>
        obtain ⟨h0, hp, -⟩ := hfa f tps x.1 x.2 (entryOf_mem hna)
        rw [hna, h0, Option.none_or, Option.some_or] at h
        rw [h0, Option.none_or, hp]; exact h
    cases hf : C.sig.sig.funs f [] with
    | none =>
      rw [hf, Option.none_or] at h
      have hel : elemsOk C.plain = true := by
        unfold polyAt at h
        split at h
        · next hc => simp only [Bool.and_eq_true] at hc; exact polyOk_elems hc.1.1
        · cases h
      obtain ⟨Tf, tparams, params, body, body', i1, i2, he, hr⟩ := polyAt_funs hO hok hfa hFs h
      exact ⟨Tf, tparams, params, body, body', i1, i2, he, resolve_exact_of (elemsAt_erase hel) hr⟩
    | some x =>
      rw [hf, Option.some_or] at h
      cases h
      obtain ⟨htp, hta⟩ := plainFuns_sound hpf hf
      have hD := hok.2.1
      simp only [defsCheck, bodiesCheck, Bool.and_eq_true] at hD
      have hall := List.all_eq_true.1 hD.1.1 _ (entryAt_mem hf)
      dsimp only at hall
      split at hall
      · next tparams params body body' c hd hc =>
        obtain ⟨i1, i2, hr⟩ := hFs.1 f [] ks k _ _ _ _ c hf hd hc
        obtain rfl : tparams = [] := htp _ hd
        refine ⟨TeOf c.types, [], params, body, body', i1, i2, ?_, fun tys => ?_⟩
        · rw [hta]
          exact (Encodes.move hX (encodesCheck_sound hall)).unflat
        · have h0 : ∀ tps, bind_types [] tps tys = [] := fun tps => by cases tps <;> simp [bind_types]
          rw [h0, ← h0 []]
          have hr' := hr C.sig.sig.quant tys [] (by rw [hO.resolve_all]; exact .nil)
          exact ⟨hr'.1, fun i T hT _ => hr'.2 i T hT (.inr rfl)⟩
      · cases hall

/-- The elements of the coverage are among those below `top C`. -/
theorem elems_lt (hel : elemsOk C = true) : ∀ i T, (i, T) ∈ C.elems → i < top C := by
  intro i T hm
  simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel
  exact (hel.1.1 _ hm).1

/-- `TysAt` at the types of the elements of `sigOf C`. -/
theorem tysAt_elemsAt {O : Oracle} {Q : Nat → Bool} {Te : Types} (hlt : ∀ p ∈ Te, p.1 < top C)
    {tys tys' : List TypeBinding} (hT : TysAt O C.names Q (TeOf Te) (elemTy C.elems) tys tys') :
    TysAt O C.names Q (TeOf Te) (elemsAt C) tys tys' :=
  ⟨fun i T h => by rw [elemsAt_lt (hlt _ h)]; exact hT.1 i T h,
    fun i T h => by rw [elemsAt_lt (hlt _ h)]; exact hT.2.1 i T h, hT.2.2.1,
    fun i T h hq => by rw [elemsAt_lt (hlt _ h)]; exact hT.2.2.2 i T h hq⟩

end

section
variable {O : Oracle}

/-- What `coverCheck` and `sigOfCheck` give at `sigOf C`: the functions of the coverage at the elements
`elemsAt C`, `Base`, and the typing at the types of elements that quantifiers may range over
(`ElemsFixed`). -/
theorem coverCheck_sigOf_fixed (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) {L : BagLink} {C : Coverage} (hok : C.Ok)
    {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) :
    C.FunsDefs O R0.program Re.program (elemsAt C) ∧
    Base O R0.program Re.program C.names
      (elems O R0.program Re.program C.names (elemsAt C) (sigOf C) (κOf C))
      (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
      L.inv L.bi L.eq L.b1 L.b2 ∧
    ElemsFixed O C Re := by
  obtain ⟨hbl, hsb, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hFs0, -⟩ := coverCheck_defs hO h
  have hFs := funsDefs_elemsAt hsb hFs0
  exact ⟨hFs, coverCheck_base_sigOf hO hTW hR hok h hbl (sigOfCheck_keysCov hc) hFs hi⟩

/-- What `coverCheck` and `sigOfCheck` give at `sigOf C`: the functions of the coverage at the elements
`elemsAt C`, and `Base`. -/
theorem coverCheck_sigOf (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) {L : BagLink} {C : Coverage} (hok : C.Ok)
    {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) :
    C.FunsDefs O R0.program Re.program (elemsAt C) ∧
    Base O R0.program Re.program C.names
      (elems O R0.program Re.program C.names (elemsAt C) (sigOf C) (κOf C))
      (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
      L.inv L.bi L.eq L.b1 L.b2 :=
  let ⟨h1, h2, _⟩ := coverCheck_sigOf_fixed hO hTW hR hok h hi hc
  ⟨h1, h2⟩

/-- A solution of the input with bags gives one of the encoded input, where the checks hold and the
functions that quantifiers range over correspond at `sigOf C` (`OneWay`). -/
theorem solution_at (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) {L : BagLink} {C : Coverage} (hok : C.Ok)
    {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hW : OneWay O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
      (elemsAt C) (sigOf C))
    (hV : VarsFwd O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
      (elemsAt C) (sigOf C) C.varFns)
    {vs : List Value} (hs : Solves O R0 vs) : ∃ vs', InputSolution O Re vs' := by
  obtain ⟨-, hsb, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨-, hT⟩ := coverCheck_defs hO h
  obtain ⟨hFs, hB⟩ := coverCheck_sigOf hO hTW hR hok h hi hc
  have h0 := h
  have hsk := coverCheck_skips h
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hel⟩, -⟩, hcs⟩, -⟩, -⟩, -⟩, hvars⟩, hqs⟩ := h0
  have hC := (Coverage.funs_parts hok hFs).2.2
  have hF := funs_sigOf hO hok hfa (sigOfCheck_plainFuns hc) hsb hFs hU
  have hX := sigOf_extends hfa
  have hT' := tysAt_elemsAt (C := C) (fun p hp => elems_lt (C := C.plain) hel p.1 p.2 hp) (hT (sigOf C).quant)
  obtain ⟨hty, bs, hbind, hq⟩ := hs
  obtain ⟨ws, ws', vs', bs', hE, hw, hbw, hbind', hrel, htys⟩ := vars_enc hX hB (sigOk_sound hok.1) hC
    hT' hW hV hcs _ _ _ vs bs hvars
    (by rw [typedVars_fst]; exact hbind) (by rw [typedVars_snd, ← bindsOf_eq hbind]; exact hty)
  rw [typedVars_fst] at hbw hbind'
  simp only [typedVars_snd] at htys
  have henc := Coverage.encoded_at hok hX hB hF hW hsk.1 hsk.2 (env := .Env [] ws') (env' := .Env [] bs') hT' hrel
    (fun p hp => let ⟨n, hn⟩ := hq p.1 (queries_fst _ _ _ hqs p hp); ⟨n, truth_evs hbind hbw hE hw hn⟩)
  refine ⟨vs', ?_, bs', hbind', ?_⟩
  · rw [bindsOf_eq hbind']
    exact htys
  · intro q hq'
    obtain ⟨p, hp, rfl⟩ := queries_snd _ _ _ hqs q hq'
    exact henc p hp

end

end Inox.BagInput
