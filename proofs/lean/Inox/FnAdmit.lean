/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ConstFns
public import Inox.EquivTrans
public import Inox.RelOracle
public import Inox.AnswersAt
public import Inox.FnVars
public import Inox.Joined.HeldTypes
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
# The oracle of the encoded program

The encoded program has functions that encode no function of the input, such as one that tells two
encodings of a bag apart. `encOracle` is the oracle that admits the encodings of the functions of the
input, and no others, at what the encoder makes of the types `G` in the encoded program. It answers the questions about the
input as the oracle that it is made from (`encOracle_sameAt`), so that a solution of the input is one
for both, and the functions of a type of `G` correspond to those of what the encoder makes of it
(`encOracle_admits`), where each function of the type has an encoding that type checks.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

/-- The types of a list, as the set of types at which `encOracle` admits only encodings. -/
instance : Coe (List (Ty × Kind)) (Set (Ty × Kind)) := ⟨fun l => {p | p ∈ l}⟩

@[simp] theorem mem_listSet {l : List (Ty × Kind)} {p : Ty × Kind} :
    p ∈ (↑l : Set (Ty × Kind)) ↔ p ∈ l := Iff.rfl

section
variable (O : Oracle) (Ps P : Program) (N : Names)
  (R : Nat → Value → Value → Prop) (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (G : Set (Ty × Kind)) (L : List LambdaEntry)

/-- The value encodes a function that the input admits at a type of `G`, which the encoder makes `t` of, and that is as
`FnFits` says. -/
def EncodesFn (t : Ty) (f' : Value) : Prop :=
  ∃ T k f, (T, k) ∈ G ∧ t = encTy N T ∧ admitted O Ps T f = true ∧
    FnFits O Ps S T f ∧ RelE O P N R E T0 S k f f'

/-- The types at which the encoded program doesn't admit every closure that type checks: what the encoder makes of
the types of `G`, and the types whose values may hold functions of these. -/
def ExactAt (t : Ty) : Prop :=
  (∃ T k, (T, k) ∈ G ∧ t = encTy N T) ∨
    ∃ ts u k, (.FunctionType ts u, k) ∈ G ∧ Inox.Joined.Held P (encTy N (.FunctionType ts u)) t

open Classical in
/-- What `encOracle` admits where it isn't asked about encodings: what `O` does, and, for the types of functions
where it is, all closures at the type `Inox.Joined.opaqueTy` of these, and none at the second such type. This says
that all closures of these types are opaque (`Oracle.Opaque`). -/
noncomputable def tagAdmits (Q : Program) (t : Ty) (f' : Value) : Bool :=
  if Q = P ∧ ∃ x Ts U, t = .PiType [.Param x (.TupleType Ts)] U ∧ ExactAt P N G (erase (.FunctionType Ts U)) then
    decide (∃ Ts U, t = .PiType [.Param "$opaque" (.TupleType Ts)] U)
  else O.admits Q t f'

open Classical in
/-- The closures that `encOracle` admits: those of `EncodesFn` in the encoded program at what the encoder
makes of a type of `G`, none at the other types whose values may hold functions of these, and those of the oracle
`O` elsewhere (`tagAdmits`). Applying a function that it admits thus gives only functions that it admits. -/
noncomputable def encAdmits (Q : Program) (t : Ty) (f' : Value) : Bool :=
  if Q = P ∧ ∃ T k, (T, k) ∈ G ∧ t = encTy N T then decide (EncodesFn O Ps P N R E T0 S G t f')
  else if Q = P ∧ ∃ ts u k, (.FunctionType ts u, k) ∈ G ∧
    Inox.Joined.Held P (encTy N (.FunctionType ts u)) t then false else tagAdmits O P N G Q t f'

open Classical in
/-- The oracle of the encoded program of the lambdas `L`, which answers the questions about the input as
`O`. -/
noncomputable def encOracle : Oracle :=
  O.splice (admitting (encAdmits O Ps P N R E T0 S G) fun Q => if Q = P then L else O.lambdas Q) Ps
end

section
variable {O : Oracle} {Ps P : Program} {N : Names}
  {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {G : Set (Ty × Kind)} {L : List LambdaEntry}

/-- `tagAdmits` is what `O` admits at the types that values have. -/
theorem tagAdmits_eq {Q : Program} {t : Ty} {f' : Value} (h : ∀ ps U, t ≠ .PiType ps U) :
    tagAdmits O P N G Q t f' = O.admits Q t f' := by
  rw [tagAdmits, ite_eq_right fun ⟨_, _, _, _, e, _⟩ => h _ _ e]

theorem tagAdmits_of_ne {Q : Program} (hQ : Q ≠ P) {t : Ty} {f' : Value} :
    tagAdmits O P N G Q t f' = O.admits Q t f' := by
  rw [tagAdmits, ite_eq_right fun h => hQ h.1]

/-- Where `G` has no types, `tagAdmits` is what `O` admits. -/
theorem tagAdmits_nil {Q : Program} {t : Ty} {f' : Value} :
    tagAdmits O P N ∅ Q t f' = O.admits Q t f' := by
  rw [tagAdmits, ite_eq_right fun ⟨_, _, _, _, _, h⟩ => by simp [ExactAt] at h]

open Classical in
/-- At the type of the opaque closures of a type of functions of `ExactAt`, `tagAdmits` has all closures. -/
theorem tagAdmits_opaque {Ts : List Ty} {U : Ty} (h : ExactAt P N G (erase (.FunctionType Ts U))) {f' : Value} :
    tagAdmits O P N G P (.PiType [.Param "$opaque" (.TupleType Ts)] U) f' = true := by
  rw [tagAdmits, ite_eq_left ⟨rfl, _, _, _, rfl, h⟩]
  exact decide_eq_true ⟨_, _, rfl⟩

open Classical in
theorem tagAdmits_plain {Ts : List Ty} {U : Ty} (h : ExactAt P N G (erase (.FunctionType Ts U))) {f' : Value} :
    tagAdmits O P N G P (.PiType [.Param "$plain" (.TupleType Ts)] U) f' = false := by
  rw [tagAdmits, ite_eq_left ⟨rfl, _, _, _, rfl, h⟩]
  exact decide_eq_false fun ⟨_, _, e⟩ => by simp at e

/-- At the types of dependent functions, which no value has, `encOracle` admits what `tagAdmits` does. -/
theorem encAdmits_pi (hG : ∀ T k, (T, k) ∈ G → ∃ ts u, T = .FunctionType ts u) {Q : Program} {ps : List Param}
    {U : Ty} {f' : Value} :
    encAdmits O Ps P N R E T0 S G Q (.PiType ps U) f' = tagAdmits O P N G Q (.PiType ps U) f' := by
  rw [encAdmits, ite_eq_right, ite_eq_right]
  · rintro ⟨-, _, _, _, -, h⟩; cases h
  · rintro ⟨-, T, k, hm, e⟩
    obtain ⟨ts, u, rfl⟩ := hG _ _ hm
    simp [encTy] at e

theorem tagAdmits_closed (hR : O.Respects) : EquivClosed (tagAdmits O P N G) := by
  intro Q t v w h
  unfold tagAdmits
  split
  · rfl
  · have := hR.admits Q t v w
    simp only [respects_admits, h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

theorem encAdmits_closed (hR : O.Respects) : EquivClosed (encAdmits O Ps P N R E T0 S G) := by
  intro Q t v w h
  unfold encAdmits
  split
  · refine decide_eq_decide.2 ⟨?_, ?_⟩
    · rintro ⟨T, k, f, hm, ht, ha, hf, g, hr, hE⟩
      exact ⟨T, k, f, hm, ht, ha, hf, g, hr, Inox.Equivalent.eqv_trans hE h⟩
    · rintro ⟨T, k, f, hm, ht, ha, hf, g, hr, hE⟩
      exact ⟨T, k, f, hm, ht, ha, hf, g, hr, Inox.Equivalent.eqv_trans hE (Inox.Equivalent.eqv_symm h)⟩
  split
  · rfl
  · exact tagAdmits_closed hR Q t v w h

theorem encOracle_same (hO : O.Sound) : SameRest O (encOracle O Ps P N R E T0 S G L) :=
  hO.toSoundRest.same (splice_soundRest admitting_soundRest)

section
variable (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
include hO hT hR hne

theorem encOracle_answered : (encOracle O Ps P N R E T0 S G L).Answered :=
  splice_answered hO.toSoundRest admitting_soundRest hT (admitting_typingDet (encAdmits_closed hR))
    ⟨funext fun t => funext fun v => by simp [admitting_admits, encAdmits, tagAdmits_of_ne hne, hne], by simp [hne]⟩

theorem encOracle_sound : (encOracle O Ps P N R E T0 S G L).Sound :=
  (encOracle_answered hO hT hR hne).toSound (splice_soundRest admitting_soundRest)

theorem encOracle_respects : (encOracle O Ps P N R E T0 S G L).Respects :=
  splice_respects (encOracle_answered hO hT hR hne) (admitting_respects (encAdmits_closed hR))

omit hT in
theorem encOracle_extCoherent (hE : O.ExtCoherent) :
    (encOracle O Ps P N R E T0 S G L).ExtCoherent :=
  splice_extCoherent hO.toSoundRest admitting_soundRest hE
    (admitting_extCoherent (encAdmits_closed hR))
    ⟨funext fun t => funext fun v => by simp [admitting_admits, encAdmits, tagAdmits_of_ne hne, hne], by simp [hne]⟩

/-- The oracle of the encoded program is the oracle `O` on the input. -/
theorem encOracle_sameAt : O.SameAt (encOracle O Ps P N R E T0 S G L) Ps :=
  splice_same hO.toSoundRest admitting_soundRest hT (admitting_typingDet (encAdmits_closed hR))
    ⟨funext fun t => funext fun v => by simp [admitting_admits, encAdmits, tagAdmits_of_ne hne, hne], by simp [hne]⟩

end

open Classical in
/-- The oracle of the encoded program lists the lambdas `L` for it. -/
theorem encOracle_lambdas : (encOracle O Ps P N R E T0 S G L).lambdas P = L := by
  change (if P = P then L else O.lambdas P) = L
  simp

theorem encOracle_has_type (env : Env) (v : Value) (t : Ty) :
    (encOracle O Ps P N R E T0 S G L).has_type Ps env v t = O.has_type Ps env v t :=
  splice_answer_of (q := .has_type Ps env v t) rfl

theorem encOracle_fits {t : Ty} {f : Value} :
    FnFits (encOracle O Ps P N R E T0 S G L) Ps S t f ↔ FnFits O Ps S t f := by
  constructor
  · exact fun ⟨h1, vars, T, h2, h3, h4⟩ => ⟨fun a => by rw [← encOracle_has_type]; exact h1 a, vars, T, h2, h3, by
      rw [← encOracle_has_type]; exact h4⟩
  · exact fun ⟨h1, vars, T, h2, h3, h4⟩ => ⟨fun a => by rw [encOracle_has_type]; exact h1 a, vars, T, h2, h3, by
      rw [encOracle_has_type]; exact h4⟩

set_option smartUnfolding false in
theorem admissible_rest {a : Program → Ty → Value → Bool} {l : Program → List LambdaEntry}
    {qa : Question → Bool} : admissible ((O.withAdmits a l).withAnswers qa) = admissible O := by
  with_unfolding_all rfl

/-- Whether a value type checks doesn't depend on the answers of the oracle. -/
theorem admissible_oracle {O' : Oracle} (hO : O.SoundRest) (hO' : O'.SoundRest) :
    admissible O = admissible O' := by
  rw [hO.eq_base_admits, hO'.eq_base_admits, admissible_rest, admissible_rest]

theorem relE_closure {ks : List Kind} {k : Kind} {f f' : Value} (hO : O.Sound)
    (h : RelE O P N R E T0 S (.fn ks k) f f') : ∃ ps b e, f' = .ClosureV ps b e := by
  obtain ⟨g, hr, hE⟩ := h
  obtain ⟨_, _, _, _, ps, b, tys, vars, -, rfl, -⟩ := rel_fn_inv hO hr
  obtain ⟨qs, c, tys2, vars2, _, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
  exact ⟨_, _, _, rfl⟩

theorem encOracle_admits_eq :
    (encOracle O Ps P N R E T0 S G L).admits = encAdmits O Ps P N R E T0 S G := rfl

/-- The oracle of the encoded program admits in the input what `O` admits. -/
theorem encOracle_admitted_Ps (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    (t : Ty) (v : Value) :
    admitted (encOracle O Ps P N R E T0 S G L) Ps t v = admitted O Ps t v := by
  have hO1 := encOracle_sound (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO hT hR hne
  have hl : (encOracle O Ps P N R E T0 S G L).lambdas Ps = O.lambdas Ps := by
    simp [encOracle, Oracle.splice, Oracle.withAnswers, hne]
  have ha : (encOracle O Ps P N R E T0 S G L).admits Ps (erase t) v = O.admits Ps (erase t) v := by
    rw [encOracle_admits_eq, encAdmits, ite_eq_right (fun h => hne h.1), ite_eq_right (fun h => hne h.1),
      tagAdmits_of_ne hne]
  unfold admitted
  rw [hl, ← admissible_oracle hO.toSoundRest hO1.toSoundRest, ha]

/-- What the oracle of the encoded program admits at the encoding of the type of functions `t`: the encodings of the
functions that the input admits at `t` and that are as `FnFits` says, up to equivalence, and no others. Each function of the type has an encoding that type checks. -/
structure AdmitsEnc (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (t : Ty) (k : Kind) : Prop where
  adm : ∀ f f', admitted O Ps t f = true → FnFits O Ps S t f →
    RelE O P N R E T0 S k f f' → admissible O P (O.lambdas P) (encTy N t) f' = true →
      admitted O P (encTy N t) f' = true
  enc : ∀ f', admitted O P (encTy N t) f' = true → ∃ f, admitted O Ps t f = true ∧
    FnFits O Ps S t f ∧ RelE O P N R E T0 S k f f'
  fwd : ∀ f, O.has_type Ps (.Env [] []) f t = true → ∃ w f', equiv_value f w = true ∧
    Rel O P N R E T0 S k w f' ∧ admissible O P (O.lambdas P) (encTy N t) f' = true

open Classical in
/-- The oracle of the encoded program admits the encodings of the functions of a type of `G` (`AdmitsEnc`), where the types of `G` have one kind each and don't mention the
datatype of the encoder, and each function of the type has an encoding that type checks. -/
theorem encOracle_admits (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    (hG : ∀ t k k', (t, k) ∈ G → (t, k') ∈ G → k = k') (hn : ∀ t k, (t, k) ∈ G → noBag N t = true)
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hm : (.FunctionType ts u, .fn ks k) ∈ G)
    (he : erase (.FunctionType ts u) = .FunctionType ts u)
    (hty : S.cmpArgs ks = true → ArgTy S N (fun i T => T = T0 i) (.TupleType ts) (.tuple ks))
    (hk : ∀ b w k', constVal b = some (w, k') → u = constTy b → Rel O P N R E T0 S k w w)
    (hfwd : ∀ f, O.has_type Ps (.Env [] []) f (.FunctionType ts u) = true →
      ∃ w f', equiv_value f w = true ∧ Rel O P N R E T0 S (.fn ks k) w f' ∧
        admissible O P L (encTy N (.FunctionType ts u)) f' = true) :
    AdmitsEnc (encOracle O Ps P N R E T0 S G L) Ps P N R E T0 S (.FunctionType ts u) (.fn ks k) := by
  have hO1 := encOracle_sound (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO hT hR hne
  have hT1 := encOracle_answered (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO hT hR hne
  have hs := encOracle_same (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO
  have hty1 := encOracle_has_type (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) (O := O) (Ps := Ps)
  have hfit : ∀ f, FnFits O Ps S (.FunctionType ts u) f ↔
      FnFits (encOracle O Ps P N R E T0 S G L) Ps S (.FunctionType ts u) f := fun f => encOracle_fits.symm
  have ha := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hrel := rel_oracle hs (P := P) (N := N) (R := R) (E := E) (T0 := T0) (S := S)
  have hadm : (encOracle O Ps P N R E T0 S G L).admits = encAdmits O Ps P N R E T0 S G := rfl
  have hl : (encOracle O Ps P N R E T0 S G L).lambdas P = L := encOracle_lambdas
  have haP := encOracle_admitted_Ps (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO hT hR hne
  generalize encOracle O Ps P N R E T0 S G L = O1 at *
  have adm : ∀ f', encAdmits O Ps P N R E T0 S G P (erase (encTy N (.FunctionType ts u))) f' = true ↔
      EncodesFn O Ps P N R E T0 S G (erase (encTy N (.FunctionType ts u))) f' := fun f' => by
    unfold encAdmits
    rw [ite_eq_left ⟨rfl, _, _, hm, by rw [erase_enc, he]⟩]
    exact decide_eq_true_iff
  constructor
  · intro f f' ha1 hf hr hc
    obtain ⟨ps, b, e, rfl⟩ := relE_closure hO1 hr
    unfold admitted
    simp only [hc, Bool.true_and, Bool.or_eq_true, hadm, adm]
    refine .inr ⟨_, _, f, hm, by rw [erase_enc, he], by rw [← haP]; exact ha1, (hfit f).2 hf, ?_⟩
    unfold RelE at hr ⊢
    rw [hrel]; exact hr
  · intro f' h
    unfold admitted at h
    split at h
    · next ps b e =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, hadm, adm] at h
      obtain ⟨hc, h | ⟨T, k', f, hm', ht, ha1, hf, hr⟩⟩ := h
      · obtain ⟨f, h1, h2⟩ := const_back hO1 hT1 he hty (fun b w k' h h' => hrel ▸ hk b w k' h h') h hc
        have := FnTyping.typed_admitted hO1 hT1 h1
        rw [env_types, Inox.Bridge.resolve_empty hO1] at this
        exact ⟨f, this, .of_typed he h1, h2.toE⟩
      · rw [erase_enc, he] at ht
        cases encTy_inj (hn _ _ hm) (hn _ _ hm') ht
        cases hG _ _ _ hm hm'
        exact ⟨f, by rw [haP]; exact ha1, (hfit f).1 hf, by unfold RelE; rw [← hrel]; exact hr⟩
    · simp at h
  · intro f hf
    rw [hty1] at hf
    obtain ⟨w, f', e, h1, h2⟩ := hfwd f hf
    exact ⟨w, f', e, by rw [← hrel]; exact h1, by rw [← ha, hl]; exact h2⟩

end

end Inox.Encoded
