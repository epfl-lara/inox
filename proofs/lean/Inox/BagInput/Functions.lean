/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.SolutionAt
public import Inox.FnInput
public import Inox.Rules.FRespectsGraph
public import Inox.Sums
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
# Inputs with bags whose quantifiers range over functions

The encoded program has functions that encode none of the input, so a solution of the input with
quantifiers over functions, or with functions that take functions, gives one of the encoded input for another
oracle, the one that admits in the encoded program the encodings of the functions of the input only
(`varOracle`, at the types `exactFns`). It answers the questions about the input as the given oracle does, so the
solution of the input is one for it too (`Solves.sameAt`), and the functions that quantifiers range over
correspond (`oneWay_of`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The types of functions of the coverage at which the encoded program admits only the encodings of the functions
of the input: all of them, where a quantifier ranges over functions or a function takes functions, and none
otherwise, where the types that `CSig.fns` gives have refinements but no functions. -/
def exactFns (C : Coverage) : List (Ty × Kind) :=
  if (C.sig.fns.all fun (_, k, t, _) => !tyEq (erase t) t && foKind (fun _ => true) k) && C.fnKinds.all fun p =>
      match p.2 with | .fn ks _ => foKind (fun _ => true) (.tuple ks) | _ => true
  then [] else C.fnKinds

theorem exactFns_or (C : Coverage) : exactFns C = [] ∨ exactFns C = C.fnKinds := by
  unfold exactFns; split <;> simp

theorem exactFns_sub {C : Coverage} : ∀ p ∈ exactFns C, p ∈ C.fnKinds := fun p h => by
  rcases exactFns_or C with e | e <;> rw [e] at h
  · cases h
  · exact h

theorem exactFns_of_mem {C : Coverage} {p : Ty × Kind} (h : p ∈ exactFns C) : exactFns C = C.fnKinds :=
  (exactFns_or C).resolve_left fun e => by rw [e] at h; cases h

theorem exactFns_of_fns {C : Coverage} {Te : Types} {k : Kind} {t t' : Ty} (h : (Te, k, t, t') ∈ C.sig.fns)
    (he : tyEq (erase t) t = true) : exactFns C = C.fnKinds := by
  unfold exactFns
  rw [ite_eq_right]
  simp only [Bool.and_eq_true, List.all_eq_true, not_and]
  exact fun hc => absurd (hc _ h).1 (by simp [he])

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- Each function that the input admits at the types that quantifiers range over is equivalent to one that has
an encoding that type checks, at `sigOf C`: the encoding is that of the value that `admissible`
picks. Where the encoder drops the keys of multiplicity 0 from the bags that functions give, the encodings of
functions that give bags are of `Sums`, under any sound oracle. -/
def FnsForward (O : Oracle) (C : Coverage) (R0 Re : InputRead) (L : List LambdaEntry) : Prop :=
  ∀ t k, (t, k) ∈ C.fnKinds → erase t = t → ∀ f,
    O.has_type R0.program (.Env [] []) f t = true ∨ admitted O R0.program t f = true →
    ∃ w f', equiv_value f w = true ∧ Encoded.Rel O Re.program C.names (relAt O C R0 Re)
      (fun _ => veq O R0.program) (elemsAt C) (sigOf C) k w f' ∧
        admissible O Re.program L (encTy C.names t) f' = true ∧
          (dropsAt C.names (sigOf C) t = true → ∀ O' : Oracle, O'.Sound → Sums O' Re.program C.names t f')

/-- The elements of the coverage are elements of the signature, where the checks hold. -/
theorem cover_elems_lt (h : coverCheck L C R0 Re = true) (hc : sigOfCheck C = true) :
    ∀ p ∈ C.elems, p.1 < top C := by
  obtain ⟨-, -, -, -, -⟩ := sigOfCheck_sound hc
  have h0 := h
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hel⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h0
  exact fun p hp => elems_lt (C := C.plain) hel p.1 p.2 hp

/-- The types of the elements of the coverage are those of `elemsAt C`, where the checks hold. -/
theorem tysAt_cover (hO : O.Sound) (_hTW : O.Answered) (_hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (_hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true) {Q : Nat → Bool} :
    TysAt O C.names Q (TeOf C.elems) (elemsAt C) [] [] := by
  obtain ⟨-, hT⟩ := coverCheck_defs hO h
  exact tysAt_elemsAt (cover_elems_lt h hc) (hT Q)

/-- Whether the input declares uninterpreted functions with type parameters. -/
def hasGenUnints (R0 : InputRead) : Bool := R0.unintTys.any fun p => !p.2.1.isEmpty

/-- The types of functions, without refinements or the datatype of the encoder, at their kinds (`kindOf`): those
at which the encoded program admits only encodings where the input has uninterpreted functions with type
parameters, whose instances may be at any of these types (`exactSet`). -/
def pastFns (C : Coverage) : Set (Ty × Kind) :=
  {p | (∃ ts u, p.1 = .FunctionType ts u) ∧ erase p.1 = p.1 ∧ noBag C.names p.1 = true ∧
    p.2 = Encoded.kindOf (K_of C) p.1}

/-- The types of functions at which the encoded program admits only the encodings of functions of the input:
`exactFns C`, and every type of functions of `pastFns` where the input has uninterpreted functions with type
parameters. -/
def exactSet (C : Coverage) (R0 : InputRead) : Set (Ty × Kind) :=
  {p | p ∈ exactFns C ∨ hasGenUnints R0 = true ∧ p ∈ pastFns C}

theorem exactSet_of_nil (hg : hasGenUnints R0 = false) : exactSet C R0 = ↑(exactFns C) := by
  ext p; simp [exactSet, hg]

theorem exactFns_of_exactSet (hg : hasGenUnints R0 = false) {p : Ty × Kind} (h : p ∈ exactSet C R0) :
    p ∈ exactFns C := by
  rw [exactSet_of_nil hg] at h; exact h

theorem exactSet_of_exactFns {p : Ty × Kind} (h : p ∈ exactFns C) : p ∈ exactSet C R0 := Or.inl h

/-- The oracle of the encoded input that lists the lambdas `Ls` for it. It admits only the encodings of the
functions of the input at the types `exactSet C R0`, and what `O` does elsewhere. -/
noncomputable def varOracle (O : Oracle) (C : Coverage) (R0 Re : InputRead) (Ls : List LambdaEntry) :
    Oracle :=
  encOracle O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
    (elemsAt C) (sigOf C) (exactSet C R0) Ls

theorem varOracle_admits (hng : hasGenUnints R0 = false) (hx : exactFns C = []) {Ls : List LambdaEntry} :
    (varOracle O C R0 Re Ls).admits = O.admits := by
  funext Q t v
  show encAdmits O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
    (elemsAt C) (sigOf C) (exactSet C R0) Q t v = O.admits Q t v
  rw [exactSet_of_nil hng]
  simp [encAdmits, hx]
  exact tagAdmits_nil (O := O) (P := Re.program) (N := C.names)

/-- `varOracle_admits`, where `O` admits every closure. -/
theorem varOracle_admitsAll (hng : hasGenUnints R0 = false) (hx : exactFns C = []) {Ls : List LambdaEntry}
    {Q : Program} (hQ : O.AdmitsAll Q) :
    (varOracle O C R0 Re Ls).AdmitsAll Q := fun t v => by rw [varOracle_admits hng hx]; exact hQ t v

/-- It admits every function where `O` does and no type of functions is of `exactFns`. -/
theorem varOracle_typingWF (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hne : R0.program ≠ Re.program) (hng : hasGenUnints R0 = false) (hx : exactFns C = []) {Ls : List LambdaEntry}
    {Q : Program} (hQ : O.AdmitsAll Q) : (varOracle O C R0 Re Ls).TypingFull Q :=
  (varOracle_admitsAll hng hx hQ).typingFull (encOracle_answered hO hTW hR hne)

/-- It admits the encodings of the functions that the input admits and that are as `FnFits` says. -/
theorem varOracle_adm (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.AdmitsAll Re.program)
    (hok : C.Ok) (hng : hasGenUnints R0 = false) (hne : R0.program ≠ Re.program) {Ls : List LambdaEntry} {ts : List Ty} {u : Ty} {ks : List Kind}
    {k : Kind} (hg : (.FunctionType ts u, .fn ks k) ∈ C.fnKinds)
    (he : erase (.FunctionType ts u) = .FunctionType ts u) {f f' : Value}
    (ha : admitted O R0.program (.FunctionType ts u) f = true)
    (hf : FnFits O R0.program (sigOf C) (.FunctionType ts u) f)
    (hr : RelE (varOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) (.fn ks k) f f')
    (hc : admissible (varOracle O C R0 Re Ls) Re.program ((varOracle O C R0 Re Ls).lambdas Re.program)
      (encTy C.names (.FunctionType ts u)) f' = true) :
    admitted (varOracle O C R0 Re Ls) Re.program (encTy C.names (.FunctionType ts u)) f' = true := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hro := rel_oracle hs1 (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
    (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C)
  obtain ⟨ps, b, e, rfl⟩ := relE_closure hO1 hr
  unfold admitted
  simp only [hc, Bool.true_and, Bool.or_eq_true]
  refine .inr ?_
  show encAdmits O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
    (elemsAt C) (sigOf C) (exactSet C R0) Re.program _ _ = true
  rw [exactSet_of_nil hng]
  unfold encAdmits
  split
  · next h =>
    obtain ⟨-, T, k', hm, e⟩ := h
    rw [erase_enc, he] at e
    have hf0 := C.fnKinds_sound hok hg
    cases encTy_inj hf0.1 (C.fnKinds_sound hok (exactFns_sub _ hm)).1 e
    cases hf0.2.1 _ (exactFns_sub _ hm)
    refine (@decide_eq_true_iff _ (Classical.propDecidable _)).2 ⟨_, _, f, hm, by rw [erase_enc, he], ha, hf, ?_⟩
    unfold RelE at hr ⊢
    rw [hro]; exact hr
  · next h =>
    split
    · next h' =>
      obtain ⟨-, _, _, k', hm, -⟩ := h'
      exact absurd ⟨rfl, _, _, exactFns_of_mem hm ▸ hg, by rw [erase_enc, he]⟩ h
    · rw [tagAdmits_eq (by simp [encTy, erase])]; exact hTWF _ _

end

end Inox.BagInput
