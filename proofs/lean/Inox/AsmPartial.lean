/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.AsmConverse
import all Inox.Semantics

@[expose] public section


/-!
# Encoded questions are determined as those of the input, with partial functions

`Inox/AsmConverse.lean` for programs whose functions may be partial (`PartialFunctions`). There, a
quantifier holds where every instance has a value that holds where it has one, and doesn't run out
of fuel at some fuel. That the encoding keeps the end of evaluations, in both directions, is a
hypothesis (`EndsFwd`, `EndsBack`), under assumptions answered so that, where one side stops, the
other stops too.

The steps of the induction give the assumptions in the definition of a quantifier other answers:
- `β = false`: an assumption holds where `E` doesn't answer it but answers that it doesn't fail,
  and fails where `E` answers neither (`dB`). Then where the encoded instance ends, the instance
  of the input ends (`EndsBack`), and where the instance of the input has a value, the encoded one
  has one or runs out of fuel at every fuel.
- `β = true`: the value of an instance is as in `AsmConverse`. For the end, an assumption holds
  where `E` answers that it fails and an encoded assumption holds, and doesn't fail where `E`
  doesn't answer (`dT`). Then where the instance of the input ends, the encoded one ends
  (`EndsFwd`).
-/

namespace Inox.AsmConverse

open Inox.Semantics Inox.Encoded Inox.QEquiv Inox.Classes Inox.Bags

/-! ## Assumptions that fail -/

/-- The question whether an assumption fails, for the question whether it holds. -/
def partner : Question → Question
  | .assumption_holds Q e p => .assumption_fails Q e p
  | q => q

theorem partner_qe {q q' : Question} (h : QE q q') : QE (partner q) (partner q') := by
  have h0 := h
  cases h <;> simp only [partner] <;> first | exact .assumption_fails ‹_› | exact h0

theorem partner_sq {q q' : Question} (h : SQ q q') : SQ (partner q) (partner q') := by
  rcases h with rfl | h
  · exact .inl rfl
  · refine .inr ?_
    induction h with
    | step h => exact .step (partner_qe h)
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Whether the class of a question has an answer `γ` in `E`. -/
def InE (E : Question → Bool → Prop) (r : Question) (γ : Bool) : Prop := ∃ r0, SQ r0 r ∧ E r0 γ

theorem inE_sq {E : Question → Bool → Prop} {r r' : Question} {γ : Bool} (h : SQ r r') :
    InE E r γ ↔ InE E r' γ :=
  ⟨fun ⟨r0, h0, e⟩ => ⟨r0, sq_equivalence.trans h0 h, e⟩,
    fun ⟨r0, h0, e⟩ => ⟨r0, sq_equivalence.trans h0 (sq_equivalence.symm h), e⟩⟩

open Classical in
/-- The defaults of a step that falsifies a quantifier with partial functions: an assumption holds
where its failing is answered `false`, and fails otherwise. -/
noncomputable def dB (E : Question → Bool → Prop) (r : Question) : Bool :=
  if qtag r = 13 then decide (InE E (partner r) false) else dflt false true r

theorem dB_sq (E : Question → Bool → Prop) {r r' : Question} (h : SQ r r') : dB E r = dB E r' := by
  unfold dB
  rw [sq_tag h]
  split
  · exact decide_eq_decide.2 (inE_sq (partner_sq h))
  · exact dflt_sq false true h

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

variable (O Ps P N R E T0 S) in
open Classical in
/-- The defaults of a step that shows that a quantifier with partial functions holds, given the
answers `qa'` of the encoded program: an assumption holds where its failing is answered `true` and
an encoded assumption holds, and nothing else fails. -/
noncomputable def dT (Ec : Question → Bool → Prop) (qa' : Question → Bool) (r : Question) : Bool :=
  if qtag r = 13 then
    decide (InE Ec (partner r) true ∧
      ∃ r1 r1', SQ r r1 ∧ QRel O Ps P N R E T0 S r1 r1' ∧ qa' r1' = true)
  else if qtag r = 14 then false
  else dflt true true r

theorem dT_sq (Ec : Question → Bool → Prop) (qa' : Question → Bool) {r r' : Question}
    (h : SQ r r') : dT O Ps P N R E T0 S Ec qa' r = dT O Ps P N R E T0 S Ec qa' r' := by
  unfold dT
  rw [sq_tag h]
  split
  · refine decide_eq_decide.2 (and_congr (inE_sq (partner_sq h)) ?_)
    exact ⟨fun ⟨r1, r1', h1, h2, h3⟩ => ⟨r1, r1', sq_equivalence.trans (sq_equivalence.symm h) h1, h2, h3⟩,
      fun ⟨r1, r1', h1, h2, h3⟩ => ⟨r1, r1', sq_equivalence.trans h h1, h2, h3⟩⟩
  · split
    · rfl
    · exact dflt_sq true true h

/-! ## The end of evaluations -/

/-- Where the answer `a` stops evaluation, `b` stops it too, and where `a` lets it go on, `b`
doesn't run out of fuel. -/
def Stops (a b : Option Bool) : Prop := (a = some true → b ≠ none) ∧ (a = some false → b = some false)

variable (O P N R E T0 S) in
/-- Assignments of the input and of the encoded program whose answers to the assumptions of
propositions and of their encodings relate by `Φ`. What they say of quantifiers doesn't matter, since
evaluation asks only for assumptions. -/
def AsmPairs (Φ : Option Bool → Option Bool → Prop) (A A' : Asm) : Prop :=
  ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
    Encodes N S Te true Γ p p' kp u → TruthKind kp p u true →
    ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' → Φ (A.as env p) (A'.as env' p')

variable (O Ps P N R E T0 S) in
/-- **Hypothesis.** Where an expression of the input ends (has a value or gets stuck), its encodings
with the converse end too, where the encoded assumptions stop evaluation where those of the input
do. -/
def EndsFwd : Prop :=
  ∀ A A', AsmPairs O P N R E T0 S Stops A A' →
    ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
      Encodes N S Te true Γ e e' k u → ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' →
        ∀ n, fevalA A noGraph O Ps n env e ≠ .OutOfFuel →
          ∃ m, fevalA A' noGraph O P m env' e' ≠ .OutOfFuel

variable (O Ps P N R E T0 S) in
/-- **Hypothesis.** Where an encoding with the converse ends, the expression of the input ends too,
where its assumptions stop evaluation where the encoded ones do. -/
def EndsBack : Prop :=
  ∀ A A', AsmPairs O P N R E T0 S (fun a b => Stops b a) A A' →
    ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
      Encodes N S Te true Γ e e' k u → ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' →
        ∀ n, fevalA A' noGraph O P n env' e' ≠ .OutOfFuel →
          ∃ m, fevalA A noGraph O Ps m env e ≠ .OutOfFuel

/-- That a quantifier holds, in a program with partial functions. -/
theorem rhs_forall_holds_p {qa : Question → Bool} {Q : Program}
    (hQ : ftOf Q = .PartialFunctions) {tys : List TypeBinding} {vq : List Binding}
    {ps : List Param} {body : Expr} :
    O.rhsWith qa (.prop_holds Q (.Env tys vq) (.Forall ps body)) = true ↔
      ∀ vs, qa (.params_have_types Q (.Env tys (cvars tys vq (.Forall ps (.BooleanLiteral true))))
          vs ps) = true →
        ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧
          (∀ n r, eval_with O qa Q true n (.Env tys (append_env bs (cvars tys vq (.Forall ps body))))
            body = .Ok r → value_holds_with O qa Q r = true) ∧
          ∃ n, eval_with O qa Q true n (.Env tys (append_env bs (cvars tys vq (.Forall ps body))))
            body ≠ .OutOfFuel := by
  obtain ⟨f1, f2, f3, f4, f5, ft⟩ := Q
  simp only [ftOf] at hQ
  subst hQ
  simp only [Oracle.rhsWith, capture_env, decide_eq_true_eq]
  constructor
  · intro h vs hp
    have h0 := h vs 0 (.BoolV true)
    simp only [hp, Bool.not_true, Bool.false_or] at h0
    split at h0
    · next bs hbs =>
      refine ⟨bs, hbs, fun n r hr => ?_, ?_⟩
      · have h1 := h vs n r
        simp only [hp, Bool.not_true, Bool.false_or, hbs, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at h1
        exact h1.1.resolve_left (fun h => h hr)
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not] at h0
        exact h0.2
    · cases h0
  · intro h vs n r
    cases hp : qa (.params_have_types (.Program f1 f2 f3 f4 f5 .PartialFunctions) (.Env tys (cvars tys vq (.Forall ps (.BooleanLiteral true))))
        vs ps)
    · simp
    · obtain ⟨bs, hbs, hv, ht⟩ := h vs hp
      simp only [Bool.not_true, Bool.false_or, hbs, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_false_iff_not, decide_eq_true_eq, Bool.not_eq_eq_eq_not]
      refine ⟨?_, ht⟩
      by_cases hr : eval_with O qa (.Program f1 f2 f3 f4 f5 .PartialFunctions) true n (.Env tys (append_env bs (cvars tys vq (.Forall ps body))))
          body = .Ok r
      · exact .inr (hv n r hr)
      · exact .inl hr

/-! ## Answers to assumptions -/

/-- An assignment's answer to an assumption, from the answers to whether it holds and fails. -/
def optA (a b : Bool) : Option Bool := if a then some true else if b then some false else none

theorem asmW_as (qa : Question → Bool) (Q : Program) (env : Env) (p : Expr) :
    (Inox.FMono.asmW qa Q).as env p =
      optA (qa (.assumption_holds Q (capture env p) p)) (qa (.assumption_fails Q (capture env p) p)) := by
  simp only [Inox.FMono.asmW, optA]

theorem stops_iff (a b x y : Bool) :
    Stops (optA a b) (optA x y) ↔
      (a = true → x = true ∨ y = true) ∧ (a = false → b = true → x = false ∧ y = true) := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp [Stops, optA]

/-- Where the input stops, by answers of a step to falsify a quantifier, the encoded program
stops. -/
theorem stops_dB {a b x y : Bool} {Ih If : Bool → Prop}
    (h1 : ∀ γ, Ih γ → a = γ ∧ x = γ) (h2 : ∀ γ, If γ → b = γ ∧ y = γ)
    (h3 : (¬∃ γ, Ih γ) → x = true → If false) (h3' : (¬∃ γ, Ih γ) → If false → x = true)
    (h4 : (¬∃ γ, If γ) → y = true) :
    Stops (optA a b) (optA x y) := by
  rw [stops_iff]
  constructor
  · intro ha
    by_cases hi : ∃ γ, Ih γ
    · obtain ⟨γ, hγ⟩ := hi
      obtain ⟨e1, e2⟩ := h1 γ hγ
      exact .inl (by rw [e2, ← e1, ha])
    · by_cases hf : If false
      · exact .inl (h3' hi hf)
      · by_cases hj : ∃ γ, If γ
        · obtain ⟨γ, hγ⟩ := hj
          cases γ
          · exact (hf hγ).elim
          · exact .inr (h2 true hγ).2
        · exact .inr (h4 hj)
  · intro ha hb
    constructor
    · by_cases hi : ∃ γ, Ih γ
      · obtain ⟨γ, hγ⟩ := hi
        obtain ⟨e1, e2⟩ := h1 γ hγ
        rw [e2, ← e1, ha]
      · cases hx : x
        · rfl
        · have := (h2 false (h3 hi hx)).1
          rw [hb] at this; cases this
    · by_cases hj : ∃ γ, If γ
      · obtain ⟨γ, hγ⟩ := hj
        obtain ⟨e1, e2⟩ := h2 γ hγ
        rw [e2, ← e1, hb]
      · exact h4 hj

/-- Where the input stops, by answers of a step that a quantifier holds, the encoded program
stops. -/
theorem stops_dT {a b x y : Bool} {Ih If : Bool → Prop}
    (h1 : ∀ γ, Ih γ → a = γ ∧ x = γ) (h2 : ∀ γ, If γ → b = γ ∧ y = γ)
    (h3 : (¬∃ γ, Ih γ) → x = true → If true) (h3' : (¬∃ γ, Ih γ) → If true → a = true → x = true)
    (h4 : (¬∃ γ, If γ) → y = false) :
    Stops (optA x y) (optA a b) := by
  rw [stops_iff]
  constructor
  · intro hx
    by_cases hi : ∃ γ, Ih γ
    · obtain ⟨γ, hγ⟩ := hi
      obtain ⟨e1, e2⟩ := h1 γ hγ
      exact .inl (by rw [e1, ← e2, hx])
    · exact .inr (h2 true (h3 hi hx)).1
  · intro hx hy
    have hf : If true := by
      by_cases hj : ∃ γ, If γ
      · obtain ⟨γ, hγ⟩ := hj
        have := (h2 γ hγ).2
        rw [hy] at this; subst this; exact hγ
      · rw [h4 hj] at hy; cases hy
    refine ⟨?_, (h2 true hf).1⟩
    by_cases hi : ∃ γ, Ih γ
    · obtain ⟨γ, hγ⟩ := hi
      obtain ⟨e1, e2⟩ := h1 γ hγ
      rw [e1, ← e2, hx]
    · cases ha : a
      · rfl
      · have := h3' hi hf ha
        rw [hx] at this; cases this

/-- Where the answers of a step to falsify a quantifier say that an assumption holds, answers that
say so where the encoded program doesn't say that it fails say so of the encoded assumption. -/
theorem holds_or {a b x : Bool} {Ih If : Bool → Prop}
    (h1 : ∀ γ, Ih γ → a = γ ∧ x = γ) (h2 : ∀ γ, If γ → b = γ)
    (h3 : (¬∃ γ, Ih γ) → x = true → If false) (hx : x = true) : (a || !b) = true := by
  by_cases hi : ∃ γ, Ih γ
  · obtain ⟨γ, hγ⟩ := hi
    obtain ⟨e1, e2⟩ := h1 γ hγ
    rw [e1, ← e2, hx]; rfl
  · rw [h2 false (h3 hi hx)]; simp

/-! ## The answers of a step -/

section Step
variable (hrhs : ∀ q q' qa, SQ q q' → Respecting SQ qa → O.rhsWith qa q = O.rhsWith qa q')
include hrhs

theorem stepD_class {Ec : Question → Bool → Prop} (hE : ClassFun SQ Ec) {d : Question → Bool}
    (hd : ∀ r r', SQ r r' → d r = d r') {r : Question} {γ : Bool} (h : InE Ec r γ) :
    stepAnswersD O Ec d r = γ := by
  obtain ⟨r0, h0, e⟩ := h
  have hs := stepAnswersD_spec hrhs hE hd
  rw [← hs.1 _ _ h0, hs.2.1 _ _ e]

theorem stepD_noclass {Ec : Question → Bool → Prop} (hE : ClassFun SQ Ec) {d : Question → Bool}
    (hd : ∀ r r', SQ r r' → d r = d r') {r : Question} (h : ¬∃ γ, InE Ec r γ)
    (hx : qaux r = false) : stepAnswersD O Ec d r = d r :=
  stepAnswersD_none hrhs hE hd (fun ⟨r0, γ0, h0, e⟩ => h ⟨γ0, r0, h0, e⟩)
    (fun h => by simp [hx] at h)

/-- Answers of steps whose defaults agree on a question agree on it. -/
theorem stepD_congr {Ec : Question → Bool → Prop} (hE : ClassFun SQ Ec) {d d' : Question → Bool}
    (hd : ∀ r r', SQ r r' → d r = d r') (hd' : ∀ r r', SQ r r' → d' r = d' r') {r : Question}
    (h : d r = d' r) : stepAnswersD O Ec d r = stepAnswersD O Ec d' r := by
  by_cases hn : ∃ r0 γ0, SQ r0 r ∧ Ec r0 γ0
  · obtain ⟨r0, γ0, h0, e⟩ := hn
    rw [stepD_class hrhs hE hd ⟨r0, h0, e⟩, stepD_class hrhs hE hd' ⟨r0, h0, e⟩]
  · by_cases hx : qaux r = true ∧ ∃ γ', O.DetC SQ r γ'
    · obtain ⟨hx, γ', hγ⟩ := hx
      rw [stepAnswersD_aux hrhs hE hd hn hx hγ, stepAnswersD_aux hrhs hE hd' hn hx hγ]
    · rw [stepAnswersD_none hrhs hE hd hn hx, stepAnswersD_none hrhs hE hd' hn hx, h]

omit hrhs in
/-- The answers of the encoded program to the encodings of a question that `Ec` answers. -/
theorem mot_inE {Ec : Question → Bool → Prop}
    (hM : ∀ r γ, Ec r γ → Mot O Ps P N R E T0 S r γ) {qa' : Question → Bool}
    (hqa' : O.ConsistentC qa') {r r' : Question} {γ : Bool} (h : InE Ec r γ)
    (hq : QRel O Ps P N R E T0 S r r') : qa' r' = γ := by
  obtain ⟨r0, h0, e⟩ := h
  exact hqa'.2 _ _ ((hM r0 γ e).2 r h0 r' hq)

end Step

/-- The failing of encoded assumptions and of those of the input relate. -/
theorem asm_qrel_fails {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind}
    {u : Bool} (hp : Encodes N S Te true Γ p p' kp u) (hkp : TruthKind kp p u true)
    {env env' : Env} (hE : EnvAlike O P N R E T0 S Te Γ env env') :
    QRel O Ps P N R E T0 S (.assumption_fails Ps (capture env p) p)
      (.assumption_fails P (capture env' p') p') := by
  obtain ⟨tys, vars⟩ := env
  obtain ⟨tys', vars'⟩ := env'
  rw [capture_env, capture_env]
  exact .asm_fails ⟨Te, Γ, kp, u, vars, vars', hp, by simpa using hkp.strict (.inr rfl), hE,
    Inox.Local.agree_capture p tys vars, Inox.Local.agree_capture p' tys' vars'⟩

/-- The answers of the encoded program that say that an assumption holds where they don't say
that it fails. -/
def qaHolds (qa' : Question → Bool) (q : Question) : Bool :=
  if qtag q = 13 then qa' q || !qa' (partner q) else qa' q

theorem asmW_le_holds (qa' : Question → Bool) (Q : Program) :
    (Inox.FMono.asmW qa' Q).Le (Inox.FMono.asmW (qaHolds qa') Q) := by
  refine ⟨fun _ _ _ _ h => by simp [Inox.FMono.asmW] at h, fun env p r h => ?_⟩
  rw [asmW_as] at h ⊢
  simp only [qaHolds, qtag, partner, ite_true] at h ⊢
  revert h
  cases qa' (.assumption_holds Q (capture env p) p) <;>
    cases qa' (.assumption_fails Q (capture env p) p) <;> simp [optA]

section Pairs
variable (hrhs : ∀ q q' qa, SQ q q' → Respecting SQ qa → O.rhsWith qa q = O.rhsWith qa q')
  {Ec : Question → Bool → Prop} (hE : ClassFun SQ Ec)
  (hM : ∀ r γ, Ec r γ → Mot O Ps P N R E T0 S r γ) {qa' : Question → Bool}
  (hqa' : O.ConsistentC qa')
include hrhs hE hM hqa'

open Classical in
/-- The answers of a step to falsify a quantifier stop where the encoded program stops. -/
theorem pairs_dB :
    AsmPairs O P N R E T0 S (fun a b => Stops b a)
      (Inox.FMono.asmW (stepAnswersD O Ec (dB Ec)) Ps) (Inox.FMono.asmW qa' P) := by
  intro Te Γ p p' kp u hp hkp env env' hEv
  have qh := asm_qrel (Ps := Ps) hp hkp hEv
  have qf := asm_qrel_fails (Ps := Ps) hp hkp hEv
  have hd := fun r r' (h : SQ r r') => dB_sq Ec h
  rw [asmW_as, asmW_as]
  refine stops_dB (Ih := InE Ec (.assumption_holds Ps (capture env _) _))
    (If := InE Ec (.assumption_fails Ps (capture env _) _))
    (fun γ h => ⟨mot_inE hM hqa' h qh, stepD_class hrhs hE hd h⟩)
    (fun γ h => ⟨mot_inE hM hqa' h qf, stepD_class hrhs hE hd h⟩)
    (fun hn hx => ?_) (fun hn hf => ?_) (fun hn => ?_)
  · rw [stepD_noclass hrhs hE hd hn rfl] at hx
    simp only [dB, qtag, partner, ite_true] at hx
    exact of_decide_eq_true hx
  · rw [stepD_noclass hrhs hE hd hn rfl]
    simp only [dB, qtag, partner, ite_true]
    exact decide_eq_true hf
  · rw [stepD_noclass hrhs hE hd hn rfl]
    rfl

open Classical in
/-- Where the answers of a step to falsify a quantifier say that an assumption holds, the encoded
program says so where it doesn't say that it fails. -/
theorem holds_dB {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind}
    {u : Bool} (hp : Encodes N S Te true Γ p p' kp u) (hkp : TruthKind kp p u true)
    (env env' : Env) (hEv : EnvAlike O P N R E T0 S Te Γ env env')
    (hx : stepAnswersD O Ec (dB Ec) (.assumption_holds Ps (capture env p) p) = true) :
    qaHolds qa' (.assumption_holds P (capture env' p') p') = true := by
  have qh := asm_qrel (Ps := Ps) hp hkp hEv
  have qf := asm_qrel_fails (Ps := Ps) hp hkp hEv
  have hd := fun r r' (h : SQ r r') => dB_sq Ec h
  simp only [qaHolds, qtag, partner, ite_true]
  by_cases hi : ∃ γ, InE Ec (.assumption_holds Ps (capture env p) p) γ
  · obtain ⟨γ, hγ⟩ := hi
    rw [stepD_class hrhs hE hd hγ] at hx
    subst hx
    rw [mot_inE hM hqa' hγ qh]; rfl
  · rw [stepD_noclass hrhs hE hd hi rfl] at hx
    have hf : InE Ec (.assumption_fails Ps (capture env p) p) false := by
      simp only [dB, qtag, partner, ite_true] at hx
      exact of_decide_eq_true hx
    rw [mot_inE hM hqa' hf qf]; simp

open Classical in
/-- The answers of a step that a quantifier holds stop where the encoded program stops. -/
theorem pairs_dT :
    AsmPairs O P N R E T0 S Stops
      (Inox.FMono.asmW (stepAnswersD O Ec (dT O Ps P N R E T0 S Ec qa')) Ps)
      (Inox.FMono.asmW qa' P) := by
  intro Te Γ p p' kp u hp hkp env env' hEv
  have qh := asm_qrel (Ps := Ps) hp hkp hEv
  have qf := asm_qrel_fails (Ps := Ps) hp hkp hEv
  have hd := fun r r' (h : SQ r r') => dT_sq (O := O) (Ps := Ps) (P := P) (N := N) (R := R)
    (E := E) (T0 := T0) (S := S) Ec qa' h
  rw [asmW_as, asmW_as]
  refine stops_dT (Ih := InE Ec (.assumption_holds Ps (capture env _) _))
    (If := InE Ec (.assumption_fails Ps (capture env _) _))
    (fun γ h => ⟨mot_inE hM hqa' h qh, stepD_class hrhs hE hd h⟩)
    (fun γ h => ⟨mot_inE hM hqa' h qf, stepD_class hrhs hE hd h⟩)
    (fun hn hx => ?_) (fun hn hf ha => ?_) (fun hn => ?_)
  · rw [stepD_noclass hrhs hE hd hn rfl] at hx
    simp only [dT, qtag, partner, ite_true] at hx
    exact (of_decide_eq_true hx).1
  · rw [stepD_noclass hrhs hE hd hn rfl]
    simp only [dT, qtag, partner, ite_true]
    exact decide_eq_true ⟨hf, _, _, .inl rfl, qh, ha⟩
  · rw [stepD_noclass hrhs hE hd hn rfl]
    rfl

end Pairs

/-! ## Instances of quantifiers -/

/-- Values hold alike with answers that agree but on the assumptions of propositions. -/
theorem holds_congr {qa qb : Question → Bool} (h : ∀ q, qtag q ≠ 13 → qa q = qb q) (Q : Program)
    (v : Value) : value_holds_with O qa Q v = value_holds_with O qb Q v := by
  cases v <;> simp [value_holds_with, h _ (by simp [qtag] : qtag (.prop_holds _ _ _) ≠ 13)]

theorem dB_eq (Ec : Question → Bool → Prop) {q : Question} (h : qtag q ≠ 13) :
    dB Ec q = dflt false true q := by
  simp [dB, h]

theorem dT_eq (Ec : Question → Bool → Prop) (qa' : Question → Bool) {q : Question}
    (h : qtag q ≠ 13) (h' : qtag q ≠ 14) :
    dT O Ps P N R E T0 S Ec qa' q = dflt true true q := by
  simp [dT, h, h']

/-- With an end, an evaluation that has a value with an assignment that says more has it. -/
theorem ends_ok {A A' : Asm} {Q : Program} (hO : O.Sound) (hA : A.Le A') {env : Env} {e : Expr}
    {n m : Int} {v : Value} (hn : fevalA A noGraph O Q n env e ≠ .OutOfFuel)
    (hv : ∀ n', m ≤ n' → fevalA A' noGraph O Q n' env e = .Ok v) :
    fevalA A noGraph O Q n env e = .Ok v := by
  rcases Inox.FMono.feval_mono_allA (G := noGraph) hO hA (Int.le_max_left n m) e env with h | h
  · exact absurd h hn
  · rw [← h]; exact hv _ (Int.le_max_right n m)

section Inst
variable (hrhs : ∀ q q' qa, SQ q q' → Respecting SQ qa → O.rhsWith qa q = O.rhsWith qa q')
  {Ec : Question → Bool → Prop} (hE : ClassFun SQ Ec)
  (hM : ∀ r γ, Ec r γ → Mot O Ps P N R E T0 S r γ) {qa' : Question → Bool}
  (hqa' : O.ConsistentC qa')
  {inv bi eq b1 b2 : Id} (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
  (hF : Funs O Ps P N T0 S) (hasms : S.asms = true)
include hrhs hE hM hqa' hB hSo hF hasms

/-- An instance of a quantifier that the input falsifies, with the answers of a step to falsify it,
where the encoded instance has a value that holds where it has one and ends. -/
theorem inst_false (hBk : EndsBack O Ps P N R E T0 S)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (he : Encodes N S Te true Γ e e' k u) (hk : k = .bool ∨ k = .prop)
    {tys tys' : List TypeBinding} {vars vars' cv cv' : List Binding}
    (hEv : EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars'))
    (g1 : Inox.Local.Agree e cv vars) (g2 : Inox.Local.Agree e' cv' vars')
    (hv' : ∀ n r, eval_with O qa' P true n (.Env tys' cv') e' = .Ok r →
      value_holds_with O qa' P r = true)
    (ht' : ∃ n, eval_with O qa' P true n (.Env tys' cv') e' ≠ .OutOfFuel) :
    (∀ n r, eval_with O (stepAnswersD O Ec (dB Ec)) Ps true n (.Env tys cv) e = .Ok r →
      value_holds_with O (stepAnswersD O Ec (dB Ec)) Ps r = true) ∧
    ∃ n, eval_with O (stepAnswersD O Ec (dB Ec)) Ps true n (.Env tys cv) e ≠ .OutOfFuel := by
  have hd := fun r r' (h : SQ r r') => dB_sq Ec h
  have hP0 := stepProps hrhs hE hM false true hqa'
  have hc : ∀ q, qtag q ≠ 13 → stepAnswersD O Ec (dB Ec) q = stepAnswers O Ec false true q :=
    fun q hq => stepD_congr hrhs hE hd (fun _ _ => dflt_sq false true) (dB_eq Ec hq)
  obtain ⟨n0, hn0⟩ := ht'
  rw [Inox.Local.eval_with_local g2, ← Inox.FMono.feval_with] at hn0
  refine ⟨fun n r hr => ?_, ?_⟩
  · rw [Inox.Local.eval_with_local g1] at hr
    obtain ⟨r', m, hRr, ev⟩ := eval_fwd hB hSo hF hasms
      (fun hp hkp env env' hEv h => holds_dB hrhs hE hM hqa' hp hkp env env' hEv h) he hEv hr
    have e0 := ends_ok hB.sound (asmW_le_holds qa' P) hn0
      (fun n' hn' => by rw [Inox.FMono.feval_with]; exact ev n' hn')
    rw [Inox.FMono.feval_with, ← Inox.Local.eval_with_local g2] at e0
    have h' := hv' n0 r' e0
    have := Sim.up (val_sim hasms hP0 hRr hk true) (by simpa [valT] using h')
    simpa [valT, holds_congr hc] using this
  · obtain ⟨m, hm⟩ := hBk _ _ (pairs_dB hrhs hE hM hqa') he _ _ hEv n0 hn0
    refine ⟨m, ?_⟩
    rw [Inox.FMono.feval_with, ← Inox.Local.eval_with_local g1] at hm
    exact hm

/-- An instance of a quantifier that the input shows to hold, with the answers of a step that it
holds and with those for its end. -/
theorem inst_true (hFw : EndsFwd O Ps P N R E T0 S)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (he : Encodes N S Te true Γ e e' k u) (hk : k = .bool ∨ k = .prop)
    {tys tys' : List TypeBinding} {vars vars' cv cv' : List Binding}
    (hEv : EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars'))
    (g1 : Inox.Local.Agree e cv vars) (g2 : Inox.Local.Agree e' cv' vars')
    (hv : ∀ n r, eval_with O (stepAnswers O Ec true true) Ps true n (.Env tys cv) e = .Ok r →
      value_holds_with O (stepAnswers O Ec true true) Ps r = true)
    (ht : ∃ n, eval_with O (stepAnswersD O Ec (dT O Ps P N R E T0 S Ec qa')) Ps true n
      (.Env tys cv) e ≠ .OutOfFuel) :
    (∀ n r', eval_with O qa' P true n (.Env tys' cv') e' = .Ok r' →
      value_holds_with O qa' P r' = true) ∧
    ∃ n, eval_with O qa' P true n (.Env tys' cv') e' ≠ .OutOfFuel := by
  have hP1 := stepProps hrhs hE hM true true hqa'
  refine ⟨fun n r' hr' => ?_, ?_⟩
  · obtain ⟨r, m, er, hRr⟩ := eval1_up hB hSo hF hasms hP1 rfl he hEv g1 g2 hr'
    have := hv m r er
    simpa [valT] using sim_pos (val_sim hasms hP1 hRr hk true) (by simpa [valT] using this)
  · obtain ⟨n, hn⟩ := ht
    rw [Inox.Local.eval_with_local g1, ← Inox.FMono.feval_with] at hn
    obtain ⟨m, hm⟩ := hFw _ _ (pairs_dT hrhs hE hM hqa') he _ _ hEv n hn
    refine ⟨m, ?_⟩
    rw [Inox.FMono.feval_with, ← Inox.Local.eval_with_local g2] at hm
    exact hm

/-- A quantifier that the input falsifies, with the answers of a step to falsify it, has
encodings that the encoded program falsifies. -/
theorem forall_false_p (hFt : ftOf Ps = .PartialFunctions) (hFt' : ftOf P = .PartialFunctions)
    (hH : Hyps O Ps P N R E T0 S) (hBk : EndsBack O Ps P N R E T0 S)
    {t t' : Expr} (hf : isForall t = true) {tys tys' : List TypeBinding} {vq vq' : List Binding}
    (hx : ExprAt O P N R E T0 S t t' tys tys' vq vq' true)
    (hX : O.rhsWith (stepAnswersD O Ec (dB Ec)) (.prop_holds Ps (.Env tys vq) t) = false) :
    O.rhsWith qa' (.prop_holds P (.Env tys' vq') t') = false := by
  have hd := fun r r' (h : SQ r r') => dB_sq Ec h
  have hP0 := stepProps hrhs hE hM false true hqa'
  have hc : ∀ q, qtag q ≠ 13 → stepAnswersD O Ec (dB Ec) q = stepAnswers O Ec false true q :=
    fun q hq => stepD_congr hrhs hE hd (fun _ _ => dflt_sq false true) (dB_eq Ec hq)
  apply Bool.eq_false_iff.2
  intro h
  suffices hs : O.rhsWith (stepAnswersD O Ec (dB Ec)) (.prop_holds Ps (.Env tys vq) t) = true by
    rw [hX] at hs; cases hs
  obtain ⟨Te, Γ, k, u, vars, vars', he, hk, hEv, h1, h2⟩ := hx
  simp only [ite_true] at hk
  subst hk
  cases he
  case forall_ hkb hcb hk hb hub hb2 =>
    obtain rfl := hcb (.inl rfl)
    obtain rfl := hb2 (.inr rfl)
    rename_i ps ps' body body' ks kb
    have P3 := hH.params (tys := tys) (tys' := tys') hEv.1 hk
      (cvars tys vq (.Forall ps (.BooleanLiteral true)))
      (cvars tys' vq' (.Forall ps' (.BooleanLiteral true)))
    rw [rhs_forall_holds_p hFt'] at h
    rw [rhs_forall_holds_p hFt]
    intro vs hvs
    rw [hc _ (by simp [qtag])] at hvs
    obtain ⟨vs', hd', hRv⟩ := P3.2.1 vs (hP0.paramsT hEv.1 hk hvs)
    obtain ⟨bs', hbs', hv', ht'⟩ := h vs' (hP0.cons.2 _ _ rfl hd')
    obtain ⟨bs, hbs⟩ := bind_len (param_ids ps) vs (by
      rw [← (paramsOk_ids hk).1, bind_all_len hbs', rel_tuple_len hRv])
    have hE' := used_alike hk hEv hRv hbs hbs'
    exact ⟨bs, hbs, inst_false hrhs hE hM hqa' hB hSo hF hasms hBk hb
      (kind_truth' hb (hkb.strict (.inr rfl))) hE' (agree_inst (tys := tys) hbs h1)
      (agree_inst (tys := tys') hbs' h2) hv' ht'⟩
  case forallUnused hps hkb hcb hb hub =>
    obtain rfl := hcb (.inl rfl)
    rename_i ps body body' kb
    have U := hH.unused (tys := tys) (tys' := tys') hEv.1 hps
      (cvars tys vq (.Forall ps (.BooleanLiteral true)))
      (cvars tys' vq' (.Forall ps (.BooleanLiteral true)))
    rw [rhs_forall_holds_p hFt'] at h
    rw [rhs_forall_holds_p hFt]
    intro vs hvs
    rw [hc _ (by simp [qtag])] at hvs
    have hd0 := hP0.paramsU hEv.1 hps hvs
    obtain ⟨vs', hd'⟩ := U.2.2.1
    obtain ⟨bs', hbs', hv', ht'⟩ := h vs' (hP0.cons.2 _ _ rfl hd')
    obtain ⟨bs, hbs⟩ := bind_len (param_ids ps) vs (by rw [param_ids_len, U.2.2.2.1 vs hd0])
    have hE' := unused_alike hEv hbs hbs'
    exact ⟨bs, hbs, inst_false hrhs hE hM hqa' hB hSo hF hasms hBk hb
      (kind_truth' hb (hkb.strict (.inr rfl))) hE' (agree_inst (tys := tys) hbs h1)
      (agree_inst (tys := tys') hbs' h2) hv' ht'⟩
  all_goals (try cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)
  all_goals simp [isForall] at hf

/-- A quantifier that the input shows to hold, with the answers of a step that it holds and with
those for the end of its instances, has encodings that the encoded program shows to hold. -/
theorem forall_true_p (hFt : ftOf Ps = .PartialFunctions) (hFt' : ftOf P = .PartialFunctions)
    (hH : Hyps O Ps P N R E T0 S) (hFw : EndsFwd O Ps P N R E T0 S)
    {t t' : Expr} (hf : isForall t = true) {tys tys' : List TypeBinding} {vq vq' : List Binding}
    (hx : ExprAt O P N R E T0 S t t' tys tys' vq vq' true)
    (hX : O.rhsWith (stepAnswers O Ec true true) (.prop_holds Ps (.Env tys vq) t) = true)
    (hT : O.rhsWith (stepAnswersD O Ec (dT O Ps P N R E T0 S Ec qa'))
      (.prop_holds Ps (.Env tys vq) t) = true) :
    O.rhsWith qa' (.prop_holds P (.Env tys' vq') t') = true := by
  have hd := fun r r' (h : SQ r r') => dT_sq (O := O) (Ps := Ps) (P := P) (N := N) (R := R)
    (E := E) (T0 := T0) (S := S) Ec qa' h
  have hP1 := stepProps hrhs hE hM true true hqa'
  have hc : ∀ q, qtag q ≠ 13 → qtag q ≠ 14 →
      stepAnswersD O Ec (dT O Ps P N R E T0 S Ec qa') q = stepAnswers O Ec true true q :=
    fun q hq hq' => stepD_congr hrhs hE hd (fun _ _ => dflt_sq true true) (dT_eq Ec qa' hq hq')
  obtain ⟨Te, Γ, k, u, vars, vars', he, hk, hEv, h1, h2⟩ := hx
  simp only [ite_true] at hk
  subst hk
  cases he
  case forall_ hkb hcb hk hb hub hb2 =>
    obtain rfl := hcb (.inl rfl)
    obtain rfl := hb2 (.inr rfl)
    rename_i ps ps' body body' ks kb
    have P3 := hH.params (tys := tys) (tys' := tys') hEv.1 hk
      (cvars tys vq (.Forall ps (.BooleanLiteral true)))
      (cvars tys' vq' (.Forall ps' (.BooleanLiteral true)))
    rw [rhs_forall_holds_p hFt] at hX hT
    rw [rhs_forall_holds_p hFt']
    intro vs' hvs'
    obtain ⟨vs, hd0, hRv⟩ := P3.2.2 vs' (detC_of_cons hP1 rfl (P3.1 vs') hvs')
    have hq := hP1.aux rfl hd0
    obtain ⟨bs, hbs, hv, -⟩ := hX vs hq
    obtain ⟨bs2, hbs2, -, ht⟩ := hT vs (by rw [hc _ (by simp [qtag]) (by simp [qtag])]; exact hq)
    rw [hbs] at hbs2
    cases hbs2
    obtain ⟨bs', hbs', -, -⟩ := rel_bind_app vars vars' hRv hbs
    rw [← (paramsOk_ids hk).1] at hbs'
    have hE' := used_alike hk hEv hRv hbs hbs'
    exact ⟨bs', hbs', inst_true hrhs hE hM hqa' hB hSo hF hasms hFw hb
      (kind_truth' hb (hkb.strict (.inr rfl))) hE' (agree_inst (tys := tys) hbs h1)
      (agree_inst (tys := tys') hbs' h2) hv ht⟩
  case forallUnused hps hkb hcb hb hub =>
    obtain rfl := hcb (.inl rfl)
    rename_i ps body body' kb
    have U := hH.unused (tys := tys) (tys' := tys') hEv.1 hps
      (cvars tys vq (.Forall ps (.BooleanLiteral true)))
      (cvars tys' vq' (.Forall ps (.BooleanLiteral true)))
    rw [rhs_forall_holds_p hFt] at hX hT
    rw [rhs_forall_holds_p hFt']
    intro vs' hvs'
    have hd' := detC_of_cons hP1 rfl (U.1 vs') hvs'
    obtain ⟨vs, hd0⟩ := U.2.1
    have hq := hP1.aux rfl hd0
    obtain ⟨bs, hbs, hv, -⟩ := hX vs hq
    obtain ⟨bs2, hbs2, -, ht⟩ := hT vs (by rw [hc _ (by simp [qtag]) (by simp [qtag])]; exact hq)
    rw [hbs] at hbs2
    cases hbs2
    obtain ⟨bs', hbs'⟩ := bind_len (param_ids ps) vs' (by rw [param_ids_len, U.2.2.2.2 vs' hd'])
    have hE' := unused_alike hEv hbs hbs'
    exact ⟨bs', hbs', inst_true hrhs hE hM hqa' hB hSo hF hasms hFw hb
      (kind_truth' hb (hkb.strict (.inr rfl))) hE' (agree_inst (tys := tys) hbs h1)
      (agree_inst (tys := tys') hbs' h2) hv ht⟩
  all_goals (try cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)
  all_goals simp [isForall] at hf

end Inst

/-! ## Determination -/

theorem sim_fin {β a b : Bool} (ha : a = β) (h : Sim β a b) : b = β := by
  subst ha
  rcases h with e | e
  · cases a <;> simp at e
  · exact e

section Main
variable {inv bi eq b1 b2 : Id}
  (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (hasms : S.asms = true) (hR : O.Respects) (hH : Hyps O Ps P N R E T0 S)
include hB hSo hF hasms hR hH

/-- **Determination is the same in the encoded program, with partial functions**, where the
encoding keeps the end of evaluations. -/
theorem detC_encoded_p (hFt : ftOf Ps = .PartialFunctions) (hFt' : ftOf P = .PartialFunctions)
    (hFw : EndsFwd O Ps P N R E T0 S) (hBk : EndsBack O Ps P N R E T0 S) :
    DetEnc O Ps P N R E T0 S := by
  intro q β h
  have hrhs := hB.typing.rhs_sq
  have key := Oracle.DetC.induct (S := SQ) (Mot O Ps P N R E T0 S) ?_ h
  · exact fun q' hq => key.2 q (Or.inl rfl) q' hq
  rintro q β ⟨Ec, hEc, hcf, hst⟩
  refine ⟨Oracle.DetC.closed ⟨Ec, fun r γ e => (hEc r γ e).1, hcf, hst⟩, fun q1 hq1 q1' hqr => ?_⟩
  apply Oracle.DetC.closed
  refine ⟨O.DetC SQ, fun _ _ h => h,
    fun r r' γ γ' hs d d' => Oracle.DetC.classFun sq_equivalence hrhs d hs d', fun qa' hres hag => ?_⟩
  have hqa' : O.ConsistentC qa' := ⟨hres, hag⟩
  have hall : ∀ d, (∀ r r', SQ r r' → d r = d r') → O.rhsWith (stepAnswersD O Ec d) q1 = β := by
    intro d hd
    have hsp := stepAnswersD_spec hrhs hcf hd
    have := hst _ hsp.1 hsp.2.1
    rwa [hrhs q q1 _ hq1 hsp.1] at this
  have hP := stepProps hrhs hcf hEc β (faOf q1) hqa'
  have h2 := hall (dflt β (faOf q1)) (fun _ _ => dflt_sq β (faOf q1))
  cases hqr with
  | holds hx => exact sim_fin h2 (truth_sim hB hSo hF hasms hP rfl hx true)
  | fails hx => exact sim_fin h2 (truth_sim hB hSo hF hasms hP rfl hx false)
  | asm_holds hx => exact sim_fin h2 (asm_sim hB hSo hF hasms hR hP rfl hx true)
  | asm_fails hx => exact sim_fin h2 (asm_sim hB hSo hF hasms hR hP rfl hx false)
  | @prop_holds t t' tys tys' vq vq' hx =>
    cases hf : isForall t
    · simp only [faOf, hf] at hP h2
      exact sim_fin h2 (prop_sim hB hSo hF hasms hH hP hf hx true)
    · cases β
      · exact forall_false_p hrhs hcf hEc hqa' hB hSo hF hasms hFt hFt' hH hBk hf hx
          (hall (dB Ec) (fun _ _ => dB_sq Ec))
      · exact forall_true_p hrhs hcf hEc hqa' hB hSo hF hasms hFt hFt' hH hFw hf hx
          (hall (dflt true true) (fun _ _ => dflt_sq true true))
          (hall _ (fun _ _ => dT_sq Ec qa'))
  | @prop_fails t t' tys tys' vq vq' hx =>
    cases hf : isForall t
    · exact sim_fin h2 (prop_sim hB hSo hF hasms hH hP hf hx false)
    · exact sim_fin h2 (forall_fails_sim hH hP hf hx)

/-- **Determination is the same in the encoded program**, for programs with the same function
types, where the encoding keeps the end of evaluations if they are partial. -/
theorem detEnc (hFt : ftOf P = ftOf Ps)
    (hEnds : ftOf Ps = .PartialFunctions →
      EndsFwd O Ps P N R E T0 S ∧ EndsBack O Ps P N R E T0 S) :
    DetEnc O Ps P N R E T0 S := by
  cases h : ftOf Ps
  · rw [h] at hFt
    obtain ⟨hFw, hBk⟩ := hEnds h
    exact detC_encoded_p hB hSo hF hasms hR hH h hFt hFw hBk
  · rw [h] at hFt
    exact fun q β hq => detC_encoded hB hSo hF hasms h hFt hR hH hq

end Main

end Inox.AsmConverse
