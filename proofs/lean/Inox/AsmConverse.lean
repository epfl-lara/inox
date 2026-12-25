/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodedBack
public import Inox.Hopeful
public import Inox.Bridge.Complete
public import Inox.EncodedBackEv
import all Inox.Semantics

@[expose] public section


/-!
# Encoded questions are determined as those of the input

Where the bodies of functions may assume propositions (`Sig.asms`), an encoded function has a
value only where its assumptions hold, and the converse of the encoding (`encodes_back`) needs
the assumptions of the input to hold where those of the encoded program do. This module shows that
determination is the same in both programs: a question of the input that determination answers
`β` (`Oracle.DetC`) has encoded questions that it answers `β` too (`detC_encoded`). In particular,
an assumption that is determined to hold, or not to hold, in the input is determined alike in the
encoded program (`asm_encoded`). So, where an encoded expression or function has a value with
answers of the encoded program that agree with its determination, the expression or function of the
input has a value that relates with the hopeful answers (`eval_encoded`, `apply_encoded`).

The questions are those of the truth of encoded expressions with the converse (`cl = true`) in
environments whose values relate (`QRel`): whether they hold or fail, whether propositions that
relate hold or fail, and whether the propositions that they assume hold or fail.

The proof goes by induction on determination in the input, for both answers at once. At a step,
the definition of a question gives `β` with all the answers that respect the classes of questions
and agree with a relation `E` below the induction's motive. Given answers `qa'` of the encoded
program that agree with its determination and under which the definition of an encoded question
gives `!β`, the answers `qa` of the input that agree with `E` and otherwise give `!β` to truths
(`stepAnswers`) give `!β` to its definition too: a truth of the input that `E` answers has
encoded truths that the motive answers alike, and `qa'` answers them so. Evaluation goes back from
the encoded program with `encodes_back`, where `qa` says of more assumptions that they hold than
`qa'` (when `β = false`), and forward with `encodes_both`, where it says of fewer (when
`β = true`). The instances of a quantifier go the other way, so `qa` gives the assumptions in the
definition of a quantifier `β` instead (`fa`).

The program's typing of the parameters of quantifiers and the extensional equalities of values that
relate are hypotheses (`Hyps`): where the input's typing of a value is determined to be `true`, the
encoded program's typing of an encoding of the value is too, and conversely; the encoded program's
typing is determined; and the equalities are determined alike. Propositions that relate are
encodings with the converse (`Rel.prop`, where `Sig.asms` holds).

Here the programs have total functions (`detC_encoded`); the corollaries take determination as a
hypothesis (`DetEnc`). Under `PartialFunctions`, a quantifier also needs its instances not to run
out of fuel, which `encodes_back` and `encodes_both` say nothing of: `Inox/AsmPartial.lean` covers
that case and both together (`detEnc`).
-/

namespace Inox.AsmConverse

open Inox.Semantics Inox.Encoded Inox.QEquiv Inox.Classes

/-- The function types of a program. -/
def ftOf : Program → FunctionTypes
  | .Program _ _ _ _ _ ft => ft

/-- The environments `env` and `env'` relate for the encodings of the types of elements `Te` and the
kinds of variables `Γ`. -/
def EnvAlike (O : Oracle) (P : Program) (N : Inox.Bags.Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)
    (Te : Nat → Ty → Prop) (Γ : Id → Option Kind) (env env' : Env) : Prop :=
  TysAt O N S.quant Te T0 (env_types env) (env_types env') ∧
    ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v'

section
variable (O : Oracle) (Ps P : Program) (N : Inox.Bags.Names) (R : Nat → Value → Value → Prop)
  (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)

/-- An expression `e` of the input in the variables `vq` and an encoding `e'` of it with the
converse in `vq'`, where these agree, on the free variables of `e` and `e'`, with environments
that relate. -/
def ExprAt (e e' : Expr) (tys tys' : List TypeBinding) (vq vq' : List Binding) (prop : Bool) :
    Prop :=
  ∃ (Te : Nat → Ty → Prop) (Γ : Id → Option Kind) (k : Kind) (u : Bool) (vars vars' : List Binding),
    Encodes N S Te true Γ e e' k u ∧ (if prop then k = .prop else k = .bool ∨ Inox.FMono.propForm e = true) ∧
    EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars') ∧
    Inox.Local.Agree e vq vars ∧ Inox.Local.Agree e' vq' vars'

/-- The questions of the input and the encoded ones that the theorem relates: whether an expression
holds or fails, whether a proposition holds or fails, and whether the assumption of a proposition
holds or fails. -/
inductive QRel : Question → Question → Prop
  | holds {e e' : Expr} {tys tys' : List TypeBinding} {vq vq' : List Binding}
      (h : ExprAt O P N R E T0 S e e' tys tys' vq vq' false) :
      QRel (.holds Ps (.Env tys vq) e) (.holds P (.Env tys' vq') e')
  | fails {e e' : Expr} {tys tys' : List TypeBinding} {vq vq' : List Binding}
      (h : ExprAt O P N R E T0 S e e' tys tys' vq vq' false) :
      QRel (.fails Ps (.Env tys vq) e) (.fails P (.Env tys' vq') e')
  | prop_holds {t t' : Expr} {tys tys' : List TypeBinding} {vq vq' : List Binding}
      (h : ExprAt O P N R E T0 S t t' tys tys' vq vq' true) :
      QRel (.prop_holds Ps (.Env tys vq) t) (.prop_holds P (.Env tys' vq') t')
  | prop_fails {t t' : Expr} {tys tys' : List TypeBinding} {vq vq' : List Binding}
      (h : ExprAt O P N R E T0 S t t' tys tys' vq vq' true) :
      QRel (.prop_fails Ps (.Env tys vq) t) (.prop_fails P (.Env tys' vq') t')
  | asm_holds {p p' : Expr} {tys tys' : List TypeBinding} {vq vq' : List Binding}
      (h : ExprAt O P N R E T0 S p p' tys tys' vq vq' false) :
      QRel (.assumption_holds Ps (.Env tys vq) p) (.assumption_holds P (.Env tys' vq') p')
  | asm_fails {p p' : Expr} {tys tys' : List TypeBinding} {vq vq' : List Binding}
      (h : ExprAt O P N R E T0 S p p' tys tys' vq vq' false) :
      QRel (.assumption_fails Ps (.Env tys vq) p) (.assumption_fails P (.Env tys' vq') p')

/-- What the theorem assumes of the typing of the parameters of quantifiers and of the extensional
equalities of values that relate. -/
structure Hyps : Prop where
  /-- The parameters of quantifiers whose types the encoder encodes. -/
  params : ∀ {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} {ps ps' : List Param}
    {ks : List Kind} {Γp : Id → Option Kind}, TysAt O N S.quant Te T0 tys tys' → ParamsOk S N Te true Γp ps ps' ks →
    ∀ (vars vars' : List Binding),
      (∀ vs', ∃ β, O.DetC SQ (.params_have_types P (.Env tys' vars') vs' ps') β) ∧
      (∀ vs, O.DetC SQ (.params_have_types Ps (.Env tys vars) vs ps) true →
        ∃ vs', O.DetC SQ (.params_have_types P (.Env tys' vars') vs' ps') true ∧
          Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) ∧
      (∀ vs', O.DetC SQ (.params_have_types P (.Env tys' vars') vs' ps') true →
        ∃ vs, O.DetC SQ (.params_have_types Ps (.Env tys vars) vs ps) true ∧
          Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
  /-- The parameters of quantifiers that the body doesn't read, whose types are inhabited. -/
  unused : ∀ {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} {ps : List Param},
    TysAt O N S.quant Te T0 tys tys' → (∀ p ∈ ps, Inhab S Te (Inox.Typing.paramTy p)) →
    ∀ (vars vars' : List Binding),
      (∀ vs', ∃ β, O.DetC SQ (.params_have_types P (.Env tys' vars') vs' ps) β) ∧
      (∃ vs, O.DetC SQ (.params_have_types Ps (.Env tys vars) vs ps) true) ∧
      (∃ vs', O.DetC SQ (.params_have_types P (.Env tys' vars') vs' ps) true) ∧
      (∀ vs, O.DetC SQ (.params_have_types Ps (.Env tys vars) vs ps) true → vs.length = ps.length) ∧
      (∀ vs', O.DetC SQ (.params_have_types P (.Env tys' vars') vs' ps) true → vs'.length = ps.length)
  /-- The extensional equalities of the kinds that the input compares. -/
  ext : ∀ {k : Kind}, CmpExt S k → ∀ {a a' b b' : Value}, Rel O P N R E T0 S k a a' →
    Rel O P N R E T0 S k b b' →
      ∃ β, O.DetC SQ (.ext_equal Ps a b) β ∧ O.DetC SQ (.ext_equal P a' b') β

end

/-! ## The answers of a step -/

/-- The questions whose answers the hypotheses determine in both programs: the typings and the
extensional equalities. -/
def qaux : Question → Bool
  | .holds .. | .fails .. | .prop_holds .. | .prop_fails .. | .assumption_holds ..
  | .assumption_fails .. => false
  | _ => true

/-- The constructor of a question. -/
def qtag : Question → Nat
  | .has_type .. => 0
  | .holds .. => 1
  | .invariant_holds .. => 2
  | .function_has_type .. => 3
  | .pi_has_type .. => 4
  | .function_terminates .. => 5
  | .pi_terminates .. => 6
  | .sigma_has_type .. => 7
  | .have_types .. => 8
  | .params_have_types .. => 9
  | .all_have_type .. => 10
  | .bag_has_type .. => 11
  | .map_has_type .. => 12
  | .assumption_holds .. => 13
  | .assumption_fails .. => 14
  | .prop_holds .. => 15
  | .prop_fails .. => 16
  | .fails .. => 17
  | .ext_equal .. => 18
  | .congruent .. => 19

theorem qe_tag {q q' : Question} (h : QE q q') : qtag q = qtag q' := by
  cases h <;> rfl

theorem sq_tag {q q' : Question} (h : SQ q q') : qtag q = qtag q' := by
  rcases h with rfl | h
  · rfl
  · induction h with
    | step h => exact qe_tag h
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem aux_of_tag {q q' : Question} (h : qtag q = qtag q') : qaux q = qaux q' := by
  cases q <;> cases q' <;> simp_all [qtag, qaux]

/-- The answers that a step gives to the questions that `E` doesn't answer: `!β` to truths, and to
the assumptions of propositions also where `fa = false`, but `β` where `fa = true`. -/
def dflt (β fa : Bool) : Question → Bool
  | .assumption_holds .. => if fa then β else !β
  | .holds .. | .fails .. | .prop_holds .. | .prop_fails .. | .assumption_fails .. => !β
  | _ => false

theorem dflt_of_tag (β fa : Bool) {q q' : Question} (h : qtag q = qtag q') :
    dflt β fa q = dflt β fa q' := by
  cases q <;> cases q' <;> simp_all [qtag, dflt]

section Step
variable {O : Oracle} {Ps : Program}
  (hrhs : ∀ q q' qa, SQ q q' → Respecting SQ qa → O.rhsWith qa q = O.rhsWith qa q')

/-- Where `E` doesn't answer a class: the determination of the input for the typings and the
equalities, and `d` otherwise. -/
def rest (O : Oracle) (E : Question → Bool → Prop) (d : Question → Bool) (r : Question) (γ : Bool) :
    Prop :=
  (¬∃ r0 γ0, SQ r0 r ∧ E r0 γ0) ∧
    ((qaux r = true ∧ O.DetC SQ r γ) ∨ (¬(qaux r = true ∧ ∃ γ', O.DetC SQ r γ') ∧ γ = d r))

open Classical in
/-- The answers that agree with `E`, and with `d` where neither `E` nor determination of the
typings and the equalities answers. -/
noncomputable def stepAnswersD (O : Oracle) (E : Question → Bool → Prop) (d : Question → Bool) :
    Question → Bool :=
  classAnswers SQ E (rest O E d)

/-- The answers of a step. -/
noncomputable abbrev stepAnswers (O : Oracle) (E : Question → Bool → Prop) (β fa : Bool) :
    Question → Bool :=
  stepAnswersD O E (dflt β fa)

/-- The defaults of a step answer equivalent questions alike. -/
theorem dflt_sq (β fa : Bool) {r r' : Question} (h : SQ r r') : dflt β fa r = dflt β fa r' :=
  dflt_of_tag β fa (sq_tag h)

include hrhs in
theorem rest_classFun {E : Question → Bool → Prop} {d : Question → Bool}
    (hd : ∀ r r', SQ r r' → d r = d r') :
    ClassFun SQ (rest O E d) := by
  intro r r' γ γ' hr ⟨_, h⟩ ⟨_, h'⟩
  have ha := aux_of_tag (sq_tag hr)
  rcases h with ⟨hx, hd0⟩ | ⟨hn, rfl⟩ <;> rcases h' with ⟨hx', hd'⟩ | ⟨hn', rfl⟩
  · exact Oracle.DetC.classFun sq_equivalence hrhs hd0 hr hd'
  · exact (hn' ⟨ha ▸ hx, γ, hd0.inv hrhs hr⟩).elim
  · exact (hn ⟨ha.symm ▸ hx', γ', hd'.inv hrhs (sq_equivalence.symm hr)⟩).elim
  · exact hd r r' hr

include hrhs in
theorem stepAnswersD_spec {E : Question → Bool → Prop} (hE : ClassFun SQ E) {d : Question → Bool}
    (hd : ∀ r r', SQ r r' → d r = d r') :
    Respecting SQ (stepAnswersD O E d) ∧ (∀ r γ, E r γ → stepAnswersD O E d r = γ) ∧
      (∀ r γ, rest O E d r γ → stepAnswersD O E d r = γ) :=
  classAnswers_spec sq_equivalence hE (rest_classFun hrhs hd)
    (fun r _ _ _ hr e ⟨hn, _⟩ => absurd ⟨r, _, hr, e⟩ hn)

include hrhs in
theorem stepAnswers_spec {E : Question → Bool → Prop} (hE : ClassFun SQ E) (β fa : Bool) :
    Respecting SQ (stepAnswers O E β fa) ∧ (∀ r γ, E r γ → stepAnswers O E β fa r = γ) ∧
      (∀ r γ, rest O E (dflt β fa) r γ → stepAnswers O E β fa r = γ) :=
  stepAnswersD_spec hrhs hE (fun _ _ => dflt_sq β fa)

include hrhs in
/-- The answer to a typing or an equality that `E` doesn't answer the class of, and that
determination answers. -/
theorem stepAnswersD_aux {E : Question → Bool → Prop} (hE : ClassFun SQ E) {d : Question → Bool}
    (hd : ∀ r r', SQ r r' → d r = d r')
    {r : Question} (hn : ¬∃ r0 γ0, SQ r0 r ∧ E r0 γ0) (hx : qaux r = true) {γ : Bool}
    (hd0 : O.DetC SQ r γ) : stepAnswersD O E d r = γ :=
  (stepAnswersD_spec hrhs hE hd).2.2 _ _ ⟨hn, .inl ⟨hx, hd0⟩⟩

include hrhs in
/-- The answer to a question that determination doesn't answer if it is a typing or an equality,
and that `E` doesn't answer the class of. -/
theorem stepAnswersD_none {E : Question → Bool → Prop} (hE : ClassFun SQ E) {d : Question → Bool}
    (hd : ∀ r r', SQ r r' → d r = d r')
    {r : Question} (hn : ¬∃ r0 γ0, SQ r0 r ∧ E r0 γ0) (hx : ¬(qaux r = true ∧ ∃ γ', O.DetC SQ r γ')) :
    stepAnswersD O E d r = d r :=
  (stepAnswersD_spec hrhs hE hd).2.2 _ _ ⟨hn, .inr ⟨hx, rfl⟩⟩

include hrhs in
/-- The answer of a step to a typing or an equality that `E` doesn't answer the class of, and that
determination answers. -/
theorem stepAnswers_aux {E : Question → Bool → Prop} (hE : ClassFun SQ E) (β fa : Bool)
    {r : Question} (hn : ¬∃ r0 γ0, SQ r0 r ∧ E r0 γ0) (hx : qaux r = true) {γ : Bool}
    (hd : O.DetC SQ r γ) : stepAnswers O E β fa r = γ :=
  stepAnswersD_aux hrhs hE (fun _ _ => dflt_sq β fa) hn hx hd

include hrhs in
/-- The answer of a step to a typing or an equality that determination doesn't answer and `E`
doesn't answer the class of. -/
theorem stepAnswers_aux_none {E : Question → Bool → Prop} (hE : ClassFun SQ E) (β fa : Bool)
    {r : Question} (hn : ¬∃ r0 γ0, SQ r0 r ∧ E r0 γ0) (hd : ¬∃ γ', O.DetC SQ r γ') :
    stepAnswers O E β fa r = dflt β fa r :=
  stepAnswersD_none hrhs hE (fun _ _ => dflt_sq β fa) hn (fun h => hd h.2)

include hrhs in
/-- The answer of a step to a truth that `E` doesn't answer the class of. -/
theorem stepAnswers_truth {E : Question → Bool → Prop} (hE : ClassFun SQ E) (β fa : Bool)
    {r : Question} (hn : ¬∃ r0 γ0, SQ r0 r ∧ E r0 γ0) (hx : qaux r = false) :
    stepAnswers O E β fa r = dflt β fa r :=
  stepAnswersD_none hrhs hE (fun _ _ => dflt_sq β fa) hn (fun h => by simp [hx] at h)

end Step

/-! ## The motive and the truths of a step -/

section Motive
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

variable (O Ps P N R E T0 S) in
/-- The motive of the induction: a question determined `γ`, whose equivalent questions have encoded
questions determined `γ`. -/
def Mot (r : Question) (γ : Bool) : Prop :=
  O.DetC SQ r γ ∧ ∀ r1, SQ r r1 → ∀ r1', QRel O Ps P N R E T0 S r1 r1' → O.DetC SQ r1' γ

theorem qrel_aux {r r' : Question} (h : QRel O Ps P N R E T0 S r r') : qaux r = false := by
  cases h <;> rfl

variable (hrhs : ∀ q q' qa, SQ q q' → Respecting SQ qa → O.rhsWith qa q = O.rhsWith qa q')
include hrhs

/-- A truth of the input that the answers of a step don't give their default has encoded truths
that answers which agree with determination answer alike. -/
theorem sim {Ec : Question → Bool → Prop} (hE : ClassFun SQ Ec)
    (hM : ∀ r γ, Ec r γ → Mot O Ps P N R E T0 S r γ) (β fa : Bool) {qa' : Question → Bool}
    (hqa' : O.ConsistentC qa') {r r' : Question} (hq : QRel O Ps P N R E T0 S r r') :
    stepAnswers O Ec β fa r = dflt β fa r ∨ qa' r' = stepAnswers O Ec β fa r := by
  have hs := stepAnswers_spec hrhs hE β fa
  by_cases hn : ∃ r0 γ0, SQ r0 r ∧ Ec r0 γ0
  · obtain ⟨r0, γ0, h0, he⟩ := hn
    refine .inr ?_
    rw [← hs.1 _ _ h0, hs.2.1 _ _ he]
    exact hqa'.2 _ _ ((hM r0 γ0 he).2 r h0 r' hq)
  · exact .inl (stepAnswers_truth hrhs hE β fa hn (qrel_aux hq))

end Motive

theorem sim_neg {β a b : Bool} (h : a = !β ∨ b = a) (hb : b = !β) : a = !β := by
  rcases h with h | h
  · exact h
  · exact h ▸ hb

theorem sim_pos {β a b : Bool} (h : a = !β ∨ b = a) (ha : a = β) : b = β := by
  rcases h with h | h
  · subst ha; cases a <;> simp at h
  · exact h ▸ ha

/-! ## Evaluation with the answers of both programs -/

/-- The answers `qa` that say of no assumption that it fails. -/
def holdsOnly (qa : Question → Bool) : Question → Bool
  | .assumption_fails .. => false
  | r => qa r

theorem holdsOnly_holds (qa : Question → Bool) (Q : Program) (env : Env) (p : Expr) :
    holdsOnly qa (.assumption_holds Q env p) = qa (.assumption_holds Q env p) := rfl

/-- The assignment by which all assumptions hold. -/
def allHold : Asm := ⟨fun _ _ _ => none, fun _ _ => some true⟩

theorem asmW_holdsOnly {qa : Question → Bool} {Q : Program} {env : Env} {p : Expr} {r : Bool}
    (h : (Inox.FMono.asmW (holdsOnly qa) Q).as env p = some r) :
    r = true ∧ qa (.assumption_holds Q (capture env p) p) = true := by
  simp only [Inox.FMono.asmW, holdsOnly] at h
  by_cases hh : qa (.assumption_holds Q (capture env p) p) = true
  · simp [hh] at h; subst h; exact ⟨rfl, hh⟩
  · simp [hh] at h

section Eval
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}
  (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (hasms : S.asms = true)
include hB hSo hF hasms

/-- Where an encoded expression with the converse has a value with answers that say of fewer
assumptions that they hold than `qa`, the expression of the input has a value that relates, at some
fuel. -/
theorem eval_back {qa qa' : Question → Bool}
    (hsim : ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
      Encodes N S Te true Γ p p' kp u → TruthKind kp p u true →
      ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' →
        qa' (.assumption_holds P (capture env' p') p') = true →
        qa (.assumption_holds Ps (capture env p) p) = true)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (he : Encodes N S Te true Γ e e' k u) {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') {n : Int} {v' : Value}
    (h : eval_with O qa' P true n env' e' = .Ok v') :
    ∃ v m, eval_with O qa Ps true m env e = .Ok v ∧ Rel O P N R E T0 S k v v' := by
  have h' : fevalA (Inox.FMono.asmW (holdsOnly qa') P) noGraph O P n env' e' = .Ok v' := by
    rw [Inox.FMono.feval_with]
    exact eval_more (qa := qa') (qa' := holdsOnly qa') (fun _ _ h => h) h
  have hA : AsmFwd true (Inox.FMono.asmW (holdsOnly qa) Ps) allHold O Ps P N R E T0 S :=
    ⟨fun _ _ _ _ _ _ _ hr => by simp [Inox.FMono.asmW] at hr,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r hr => by
        obtain ⟨rfl, -⟩ := asmW_holdsOnly hr; rfl,
      nofun, nofun⟩
  have hle : (Inox.FMono.asmW (holdsOnly qa') P).Le allHold :=
    ⟨fun _ _ _ _ hr => by simp [Inox.FMono.asmW] at hr,
      fun _ _ r hr => by obtain ⟨rfl, -⟩ := asmW_holdsOnly hr; rfl⟩
  have hA' : AsmBack true (Inox.FMono.asmW (holdsOnly qa) Ps) (Inox.FMono.asmW (holdsOnly qa') P)
      O P N R E T0 S :=
    ⟨fun _ _ _ _ _ _ r hr => by simp [Inox.FMono.asmW] at hr,
      fun _ Te cl Γ p p' kp u hp _ hcl hkp env env' hT hΓ r hr => by
        obtain ⟨rfl, hh⟩ := asmW_holdsOnly hr
        obtain rfl := hcl hasms
        have := hsim hp hkp env env' ⟨hT, hΓ⟩ hh
        exact ⟨true, by simp [Inox.FMono.asmW, holdsOnly, this]⟩⟩
  have hu : Conv S true u true := ⟨.inr rfl, fun _ => rfl⟩
  obtain ⟨m, v, hv⟩ := (encodes_back_ev hB hSo hF hA hle hA' n.toNat he hu).1 env env' hE.1 hE.2 n
    (Int.self_le_toNat n) v' h'
  refine ⟨v, m, ?_, fwd_rel hB hSo hF hA hle he hu hE.1 hE.2 hv h'⟩
  rw [Inox.FMono.feval_with] at hv
  exact eval_more (qa := holdsOnly qa) (qa' := qa) (fun _ _ h => h) hv

/-- Where an expression of the input with the converse has a value with answers that say of fewer
assumptions that they hold than `qa'`, its encoding has a value that relates with enough fuel. -/
theorem eval_fwd {qa qa' : Question → Bool}
    (hsim : ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
      Encodes N S Te true Γ p p' kp u → TruthKind kp p u true →
      ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' →
        qa (.assumption_holds Ps (capture env p) p) = true →
        qa' (.assumption_holds P (capture env' p') p') = true)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (he : Encodes N S Te true Γ e e' k u) {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') {n : Int} {v : Value}
    (h : eval_with O qa Ps true n env e = .Ok v) :
    ∃ v' m, Rel O P N R E T0 S k v v' ∧
      ∀ n', m ≤ n' → eval_with O qa' P true n' env' e' = .Ok v' := by
  have h' : fevalA (Inox.FMono.asmW (holdsOnly qa) Ps) noGraph O Ps n env e = .Ok v := by
    rw [Inox.FMono.feval_with]
    exact eval_more (qa := qa) (qa' := holdsOnly qa) (fun _ _ h => h) h
  obtain ⟨v', m, _, hR, ev⟩ := (encodes_both (w := true) (A := Inox.FMono.asmW (holdsOnly qa) Ps)
    (A' := Inox.FMono.asmW qa' P) hB hSo hF
    (fun _ _ _ _ _ _ _ hr => by simp [Inox.FMono.asmW] at hr) nofun nofun
    (fun _ _ _ _ _ _ _ _ hp hcl hkp env env' hT hΓ r hr => by
      obtain ⟨rfl, hh⟩ := asmW_holdsOnly hr
      obtain rfl := hcl hasms
      have := hsim hp hkp env env' ⟨hT, hΓ⟩ hh
      simp [Inox.FMono.asmW, this])
    n.toNat he (fun _ => rfl)).1 env env' hE.1 hE.2 n (Int.self_le_toNat n) v h'
  exact ⟨v', m, hR, fun n' hn' => by rw [← Inox.FMono.feval_with]; exact ev n' hn'⟩

end Eval

/-! ## The properties of the answers of a step -/

section Props
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

variable (O Ps P N R E T0 S) in
/-- What the proof reads of the answers `qa` of the input and `qa'` of the encoded program: both
answer equivalent questions alike and the typings and the equalities as determination does, a
truth that `qa` doesn't give its default has encoded truths that `qa'` answers alike, and `qa`
types parameters only where determination does. -/
structure StepProps (qa qa' : Question → Bool) (β fa : Bool) : Prop where
  cons : Respecting SQ qa' ∧ ∀ r γ, qaux r = true → O.DetC SQ r γ → qa' r = γ
  resp : Respecting SQ qa
  truth : ∀ {r r'}, QRel O Ps P N R E T0 S r r' → qa r = dflt β fa r ∨ qa' r' = qa r
  aux : ∀ {r γ}, qaux r = true → O.DetC SQ r γ → qa r = γ
  paramsT : ∀ {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} {ps ps' : List Param}
    {ks : List Kind} {Γp : Id → Option Kind}, TysAt O N S.quant Te T0 tys tys' → ParamsOk S N Te true Γp ps ps' ks →
    ∀ {vars : List Binding} {vs : List Value}, qa (.params_have_types Ps (.Env tys vars) vs ps) = true →
      O.DetC SQ (.params_have_types Ps (.Env tys vars) vs ps) true
  paramsU : ∀ {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} {ps : List Param},
    TysAt O N S.quant Te T0 tys tys' → (∀ p ∈ ps, Inhab S Te (Inox.Typing.paramTy p)) →
    ∀ {vars : List Binding} {vs : List Value}, qa (.params_have_types Ps (.Env tys vars) vs ps) = true →
      O.DetC SQ (.params_have_types Ps (.Env tys vars) vs ps) true

theorem stepProps (hrhs : ∀ q q' qa, SQ q q' → Respecting SQ qa → O.rhsWith qa q = O.rhsWith qa q')
    {Ec : Question → Bool → Prop} (hE : ClassFun SQ Ec)
    (hM : ∀ r γ, Ec r γ → Mot O Ps P N R E T0 S r γ) (β fa : Bool) {qa' : Question → Bool}
    (hqa' : O.ConsistentC qa') :
    StepProps O Ps P N R E T0 S (stepAnswers O Ec β fa) qa' β fa := by
  have hs := stepAnswers_spec hrhs hE β fa
  have hT : ∀ {env vs ps}, stepAnswers O Ec β fa (.params_have_types Ps env vs ps) = true →
      O.DetC SQ (.params_have_types Ps env vs ps) true := by
    intro env vs ps h
    by_cases hd : ∃ γ, O.DetC SQ (.params_have_types Ps env vs ps) γ
    · obtain ⟨γ, hγ⟩ := hd
      by_cases hn : ∃ r0 γ0, SQ r0 (.params_have_types Ps env vs ps) ∧ Ec r0 γ0
      · obtain ⟨r0, γ0, h0, he⟩ := hn
        rw [← hs.1 _ _ h0, hs.2.1 _ _ he] at h
        subst h
        exact (hM r0 _ he).1.inv hrhs h0
      · rw [stepAnswers_aux hrhs hE β fa hn rfl hγ] at h
        subst h; exact hγ
    · by_cases hn : ∃ r0 γ0, SQ r0 (.params_have_types Ps env vs ps) ∧ Ec r0 γ0
      · obtain ⟨r0, γ0, h0, he⟩ := hn
        exact (hd ⟨γ0, (hM r0 γ0 he).1.inv hrhs h0⟩).elim
      · rw [stepAnswers_aux_none hrhs hE β fa hn hd] at h
        simp [dflt] at h
  refine ⟨⟨hqa'.1, fun r γ _ h => hqa'.2 r γ h⟩, hs.1, fun hq => sim hrhs hE hM β fa hqa' hq,
    fun {r γ} hx hd => ?_, fun _ _ _ _ h => hT h, fun _ _ _ _ h => hT h⟩
  · by_cases hn : ∃ r0 γ0, SQ r0 r ∧ Ec r0 γ0
    · obtain ⟨r0, γ0, h0, he⟩ := hn
      rw [← hs.1 _ _ h0, hs.2.1 _ _ he]
      exact Oracle.DetC.classFun sq_equivalence hrhs (hM r0 γ0 he).1 h0 hd
    · exact stepAnswers_aux hrhs hE β fa hn hx hd

end Props

/-- The variables that a quantifier captures, which its parameters are bound in front of. -/
abbrev cvars (tys : List TypeBinding) (vq : List Binding) (e : Expr) : List Binding :=
  env_vars (capture (.Env tys vq) e)

theorem capture_env (tys : List TypeBinding) (vq : List Binding) (e : Expr) :
    capture (.Env tys vq) e = .Env tys (cvars tys vq e) := by
  simp [cvars, capture, env_vars]

/-! ## Truths -/

/-- A proposition is encoded as a proposition. -/
theorem propForm_kind {N : Inox.Bags.Names} {S : Sig} {Te : Nat → Ty → Prop} {cl : Bool}
    {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (h : Encodes N S Te cl Γ e e' k u) (hp : Inox.FMono.propForm e = true) : k = .prop := by
  cases h <;> simp_all [Inox.FMono.propForm]
  case primOp hp' _ _ => cases hp' <;> simp_all

/-- The value whose truth a question reads. -/
def valT (O : Oracle) (qa : Question → Bool) (Q : Program) (pos : Bool) (v : Value) : Bool :=
  if pos then value_holds_with O qa Q v else value_fails_with O qa Q v

theorem rhs_holds_iff {O : Oracle} {qa : Question → Bool} {Q : Program} {env : Env} {e : Expr}
    (pos : Bool) :
    O.rhsWith qa (if pos then .holds Q env e else .fails Q env e) = true ↔
      ∃ n v, eval_with O qa Q true n env e = .Ok v ∧ valT O qa Q pos v = true := by
  cases pos <;> simp [Oracle.rhsWith, valT]

section Truths
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {qa qa' : Question → Bool} {β fa : Bool}

/-- Values that relate, of the kinds of truths, have truths that a step's answers don't give their
default or that the encoded program's answers give alike. -/
theorem val_sim (hasms : S.asms = true) (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    {k : Kind} {v v' : Value} (hR : Rel O P N R E T0 S k v v') (hk : k = .bool ∨ k = .prop)
    (pos : Bool) : valT O qa Ps pos v = !β ∨ valT O qa' P pos v' = valT O qa Ps pos v := by
  rcases hk with rfl | rfl
  · cases hR
    exact .inr rfl
  · cases hR with
    | @prop Te cl Γ u p p' env env' he hcl hT hd hr =>
      obtain rfl := hcl hasms
      obtain ⟨tys, vars⟩ := env
      obtain ⟨tys', vars'⟩ := env'
      rw [capture_env, capture_env]
      have hx : ExprAt O P N R E T0 S p p' tys tys' (cvars tys vars p) (cvars tys' vars' p') true :=
        ⟨Te, Γ, .prop, u, vars, vars', he, by simp, ⟨hT, fun x k hx =>
          let ⟨v, v', h1, h2⟩ := hd x k hx; ⟨v, v', h1, h2, hr x k v v' hx h1 h2⟩⟩,
          Inox.Local.agree_capture p tys vars, Inox.Local.agree_capture p' tys' vars'⟩
      cases pos
      · exact hP.truth (.prop_fails hx)
      · exact hP.truth (.prop_holds hx)

end Truths

/-! ## Answers that are alike up to their default -/

/-- `a` is the default `!β` or `b`. -/
def Sim (β a b : Bool) : Prop := a = !β ∨ b = a

theorem Sim.refl (β a : Bool) : Sim β a a := .inr rfl

theorem Sim.and {β a1 a2 b1 b2 : Bool} (h1 : Sim β a1 b1) (h2 : Sim β a2 b2) :
    Sim β (a1 && a2) (b1 && b2) := by
  cases β <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all [Sim]

theorem Sim.or {β a1 a2 b1 b2 : Bool} (h1 : Sim β a1 b1) (h2 : Sim β a2 b2) :
    Sim β (a1 || a2) (b1 || b2) := by
  cases β <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all [Sim]

theorem Sim.of_up {a b : Bool} (h : b = true → a = true) : Sim false a b := by
  cases a <;> cases b <;> simp_all [Sim]

theorem Sim.of_down {a b : Bool} (h : a = true → b = true) : Sim true a b := by
  cases a <;> cases b <;> simp_all [Sim]

theorem Sim.up {a b : Bool} (h : Sim false a b) (hb : b = true) : a = true := by
  cases a <;> cases b <;> simp_all [Sim]

theorem Sim.down {a b : Bool} (h : Sim true a b) (ha : a = true) : b = true := by
  cases a <;> cases b <;> simp_all [Sim]

/-! ## The definitions of the questions -/

/-- The truth of the assumption of a proposition is that of the proposition in what it captures,
with answers that respect the classes of questions. -/
theorem rhs_asm {O : Oracle} {Q : Program} {qa : Question → Bool} (hR : O.Respects)
    (hqa : Respecting SQ qa) (pos : Bool) (env : Env) (p : Expr) :
    O.rhsWith qa (if pos then .assumption_holds Q env p else .assumption_fails Q env p) =
      O.rhsWith qa (if pos then .holds Q (capture env p) p else .fails Q (capture env p) p) := by
  apply Bool.eq_iff_iff.2
  constructor
  · intro h
    cases pos <;> simp only [ite_true, Bool.false_eq_true, ite_false, Oracle.rhsWith,
      decide_eq_true_eq, Bool.and_eq_true] at h
    all_goals
      obtain ⟨vs, env2, q, n, v, hc, hv, hh⟩ := h
    · have hq : O.rhsWith qa (.fails Q (capture env2 q) q) = true := by
        simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
        refine ⟨n, v, ?_, hh⟩
        rw [Inox.Local.eval_with_capture (fun _ h => h)]
        simpa using hv
      exact (Inox.Complete.holds_chain hR hqa false hc).trans hq
    · have hq : O.rhsWith qa (.holds Q (capture env2 q) q) = true := by
        simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
        refine ⟨n, v, ?_, hh⟩
        rw [Inox.Local.eval_with_capture (fun _ h => h)]
        simpa using hv
      exact (Inox.Complete.holds_chain hR hqa true hc).trans hq
  · intro h
    cases pos <;> simp only [ite_true, Bool.false_eq_true, ite_false, Oracle.rhsWith,
      decide_eq_true_eq, Bool.and_eq_true] at h ⊢
    all_goals
      obtain ⟨n, v, hv, hh⟩ := h
      refine ⟨[], env, p, n, v, by simp [equiv_chain, Inox.Equivalent.eqv_refl], ?_, hh⟩
      rw [Inox.Local.eval_with_capture (fun _ h => h)] at hv
      simpa using hv

/-- That a quantifier holds, in a program with total functions. -/
theorem rhs_forall_holds {O : Oracle} {qa : Question → Bool} {Q : Program}
    (hQ : ftOf Q = .TotalFunctions) {tys : List TypeBinding} {vq : List Binding}
    {ps : List Param} {body : Expr} :
    O.rhsWith qa (.prop_holds Q (.Env tys vq) (.Forall ps body)) = true ↔
      ∀ vs, qa (.params_have_types Q (.Env tys (cvars tys vq (.Forall ps (.BooleanLiteral true))))
          vs ps) = true →
        ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧
          qa (.holds Q (.Env tys (append_env bs (cvars tys vq (.Forall ps body)))) body) = true ∧
          ∀ n r, eval_with O qa Q true n (.Env tys (append_env bs (cvars tys vq (.Forall ps body))))
            body = .Ok r → value_holds_with O qa Q r = true := by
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
      refine ⟨bs, hbs, ?_, fun n r hr => ?_⟩
      · simp only [Bool.and_eq_true] at h0; exact h0.2
      · have h1 := h vs n r
        simp only [hp, Bool.not_true, Bool.false_or, hbs, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at h1
        exact h1.1.resolve_left (fun h => h hr)
    · cases h0
  · intro h vs n r
    cases hp : qa (.params_have_types (.Program f1 f2 f3 f4 f5 .TotalFunctions) (.Env tys (cvars tys vq (.Forall ps (.BooleanLiteral true))))
        vs ps)
    · simp
    · obtain ⟨bs, hbs, hh, hv⟩ := h vs hp
      simp only [Bool.not_true, Bool.false_or, hbs, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, hh, and_true]
      by_cases hr : eval_with O qa (.Program f1 f2 f3 f4 f5 .TotalFunctions) true n (.Env tys (append_env bs (cvars tys vq (.Forall ps body))))
          body = .Ok r
      · exact .inr (hv n r hr)
      · exact .inl hr

/-- That a quantifier fails. -/
theorem rhs_forall_fails {O : Oracle} {qa : Question → Bool} {Q : Program}
    {tys : List TypeBinding} {vq : List Binding} {ps : List Param} {body : Expr} :
    O.rhsWith qa (.prop_fails Q (.Env tys vq) (.Forall ps body)) = true ↔
      ∃ vs bs, qa (.params_have_types Q (.Env tys (cvars tys vq (.Forall ps (.BooleanLiteral true))))
          vs ps) = true ∧ bind_all (param_ids ps) vs = .Ok bs ∧
          qa (.fails Q (.Env tys (append_env bs (cvars tys vq (.Forall ps body)))) body) = true := by
  simp only [Oracle.rhsWith, capture_env, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨vs, hp, h⟩
    split at h
    · next bs hbs => exact ⟨vs, bs, hp, hbs, h⟩
    · cases h
  · rintro ⟨vs, bs, hp, hbs, h⟩
    exact ⟨vs, hp, by simp only [hbs]; exact h⟩

theorem paramsOk_ids {S : Sig} {N : Inox.Bags.Names} {Te : Nat → Ty → Prop} {b : Bool} :
    ∀ {Γ : Id → Option Kind} {ps ps' : List Param} {ks : List Kind}, ParamsOk S N Te b Γ ps ps' ks →
      param_ids ps' = param_ids ps ∧ ks.length = ps.length
  | _, _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, _, .cons _ hr => by
    obtain ⟨h1, h2⟩ := paramsOk_ids hr
    simp [param_ids, h1, h2]
  | _, _, _, _, .oneWay _ _ _ hr => by
    obtain ⟨h1, h2⟩ := paramsOk_ids hr
    simp [param_ids, h1, h2]

/-- The instances of a quantifier in what it captures agree with those in environments that agree
with it. -/
theorem agree_inst {ps : List Param} {body : Expr} {vs : List Value} {bs : List Binding}
    (hbs : bind_all (param_ids ps) vs = .Ok bs) {tys : List TypeBinding} {vq vars : List Binding}
    (h1 : Inox.Local.Agree (.Forall ps body) vq vars) :
    Inox.Local.Agree body (append_env bs (cvars tys vq (.Forall ps body))) (append_env bs vars) := by
  simp only [Inox.FLocal.append_env_eq]
  refine ((Inox.Local.agree_capture _ tys vq).trans h1).append bs fun z hz hn => ?_
  cases hm : mem_id z (param_ids ps)
  · simp [occurs_free, hz, hm]
  · obtain ⟨b', hb', hz'⟩ := Inox.FLocal.bind_all_covers hbs z hm
    cases b'
    exact absurd hz'.symm (hn _ hb')

/-- Agreement on a part of an expression, in what the expression captures. -/
theorem agree_part {e a : Expr} {tys : List TypeBinding} {vq vars : List Binding}
    (h1 : Inox.Local.Agree e vq vars) (hs : ∀ z, occurs_free z a = true → occurs_free z e = true) :
    Inox.Local.Agree a (cvars tys vq e) vars :=
  ((Inox.Local.agree_capture e tys vq).trans h1).sub hs

/-! ## Evaluation at a step -/

section Sims
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {qa qa' : Question → Bool} {β fa : Bool}

/-- The assumptions of encoded propositions and those of the input relate. -/
theorem asm_qrel {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool}
    (hp : Encodes N S Te true Γ p p' kp u) (hkp : TruthKind kp p u true)
    {env env' : Env} (hE : EnvAlike O P N R E T0 S Te Γ env env') :
    QRel O Ps P N R E T0 S (.assumption_holds Ps (capture env p) p)
      (.assumption_holds P (capture env' p') p') := by
  obtain ⟨tys, vars⟩ := env
  obtain ⟨tys', vars'⟩ := env'
  rw [capture_env, capture_env]
  exact .asm_holds ⟨Te, Γ, kp, u, vars, vars', hp, by simpa using hkp.strict (.inr rfl), hE,
    Inox.Local.agree_capture p tys vars, Inox.Local.agree_capture p' tys' vars'⟩

theorem hsim_up (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    (hd : (if fa then β else !β) = true) :
    ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
      Encodes N S Te true Γ p p' kp u → TruthKind kp p u true →
      ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' →
        qa' (.assumption_holds P (capture env' p') p') = true →
        qa (.assumption_holds Ps (capture env p) p) = true := by
  intro _ _ _ _ _ _ hp hkp env env' hE h
  rcases hP.truth (asm_qrel hp hkp hE) with h1 | h1
  · rw [h1]; simpa [dflt] using hd
  · rw [← h1]; exact h

theorem hsim_down (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    (hd : (if fa then β else !β) = false) :
    ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
      Encodes N S Te true Γ p p' kp u → TruthKind kp p u true →
      ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' →
        qa (.assumption_holds Ps (capture env p) p) = true →
        qa' (.assumption_holds P (capture env' p') p') = true := by
  intro _ _ p _ _ _ hp hkp env env' hE h
  rcases hP.truth (asm_qrel hp hkp hE) with h1 | h1
  · have : dflt β fa (.assumption_holds Ps (capture env p) p) = false := by simpa [dflt] using hd
    rw [h1, this] at h; cases h
  · rw [h1]; exact h

/-- An atom of a proposition: the answers of a step to whether a part holds or fails, and the
encoded ones. -/
theorem atom_sim (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {a a' : Expr} {ka : Kind} {u : Bool}
    (ha : Encodes N S Te true Γ a a' ka u) (hka : TruthKind ka a u true)
    {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (hE : EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars'))
    {t t' : Expr} {vq vq' : List Binding} (h1 : Inox.Local.Agree t vq vars)
    (h2 : Inox.Local.Agree t' vq' vars')
    (hs : ∀ z, occurs_free z a = true → occurs_free z t = true)
    (hs' : ∀ z, occurs_free z a' = true → occurs_free z t' = true) (pos : Bool) :
    Sim β (qa (if pos then .holds Ps (.Env tys (cvars tys vq t)) a
        else .fails Ps (.Env tys (cvars tys vq t)) a))
      (qa' (if pos then .holds P (.Env tys' (cvars tys' vq' t')) a'
        else .fails P (.Env tys' (cvars tys' vq' t')) a')) := by
  have hx : ExprAt O P N R E T0 S a a' tys tys' (cvars tys vq t) (cvars tys' vq' t') false :=
    ⟨Te, Γ, ka, u, vars, vars', ha, by simpa using hka.strict (.inr rfl), hE, agree_part h1 hs, agree_part h2 hs'⟩
  cases pos
  · rcases hP.truth (.fails hx) with h | h
    · exact .inl h
    · exact .inr h
  · rcases hP.truth (.holds hx) with h | h
    · exact .inl h
    · exact .inr h

variable {inv bi eq b1 b2 : Id}
  (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (hasms : S.asms = true)
include hB hSo hF hasms

theorem eval1_up (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    (hd : (if fa then β else !β) = true)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (he : Encodes N S Te true Γ e e' k u) {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (hE : EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars'))
    {cv cv' : List Binding} (h1 : Inox.Local.Agree e cv vars) (h2 : Inox.Local.Agree e' cv' vars')
    {n : Int} {v' : Value} (h : eval_with O qa' P true n (.Env tys' cv') e' = .Ok v') :
    ∃ v m, eval_with O qa Ps true m (.Env tys cv) e = .Ok v ∧ Rel O P N R E T0 S k v v' := by
  rw [Inox.Local.eval_with_local h2] at h
  obtain ⟨v, m, hv, hr⟩ := eval_back hB hSo hF hasms (hsim_up hP hd) he hE h
  exact ⟨v, m, by rw [Inox.Local.eval_with_local h1]; exact hv, hr⟩

theorem eval1_down (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    (hd : (if fa then β else !β) = false)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (he : Encodes N S Te true Γ e e' k u) {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (hE : EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars'))
    {cv cv' : List Binding} (h1 : Inox.Local.Agree e cv vars) (h2 : Inox.Local.Agree e' cv' vars')
    {n : Int} {v : Value} (h : eval_with O qa Ps true n (.Env tys cv) e = .Ok v) :
    ∃ v' m, Rel O P N R E T0 S k v v' ∧
      ∀ n', m ≤ n' → eval_with O qa' P true n' (.Env tys' cv') e' = .Ok v' := by
  rw [Inox.Local.eval_with_local h1] at h
  obtain ⟨v', m, hr, hv'⟩ := eval_fwd hB hSo hF hasms (hsim_down hP hd) he hE h
  exact ⟨v', m, hr, fun n' hn => by rw [Inox.Local.eval_with_local h2]; exact hv' n' hn⟩

omit hB hSo hF hasms in
theorem kind_truth' {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (he : Encodes N S Te true Γ e e' k u) (hk : k = .bool ∨ Inox.FMono.propForm e = true) :
    k = .bool ∨ k = .prop :=
  hk.imp_right (propForm_kind he)

/-- Whether an expression holds or fails. -/
theorem truth_sim (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    (hd : (if fa then β else !β) = !β) {e e' : Expr} {tys tys' : List TypeBinding}
    {vq vq' : List Binding} (hx : ExprAt O P N R E T0 S e e' tys tys' vq vq' false) (pos : Bool) :
    Sim β (O.rhsWith qa (if pos then .holds Ps (.Env tys vq) e else .fails Ps (.Env tys vq) e))
      (O.rhsWith qa' (if pos then .holds P (.Env tys' vq') e' else .fails P (.Env tys' vq') e')) := by
  obtain ⟨Te, Γ, k, u, vars, vars', he, hk, hE, h1, h2⟩ := hx
  have hk' := kind_truth' he (by simpa using hk)
  cases β
  · apply Sim.of_up
    intro h
    obtain ⟨_, v', hv', hh⟩ := (rhs_holds_iff pos).1 h
    obtain ⟨v, m, hv, hr⟩ := eval1_up hB hSo hF hasms hP (by simpa using hd) he hE h1 h2 hv'
    exact (rhs_holds_iff pos).2 ⟨m, v, hv, by simpa using sim_neg (val_sim hasms hP hr hk' pos) hh⟩
  · apply Sim.of_down
    intro h
    obtain ⟨n, v, hv, hh⟩ := (rhs_holds_iff pos).1 h
    obtain ⟨v', m, hr, hv'⟩ := eval1_down hB hSo hF hasms hP (by simpa using hd) he hE h1 h2 hv
    exact (rhs_holds_iff pos).2 ⟨m, v', hv' m (Int.le_refl m), sim_pos (val_sim hasms hP hr hk' pos) hh⟩

/-- Whether the assumption of an expression holds or fails. -/
theorem asm_sim (hR : O.Respects)
    (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    (hd : (if fa then β else !β) = !β) {p p' : Expr} {tys tys' : List TypeBinding}
    {vq vq' : List Binding} (hx : ExprAt O P N R E T0 S p p' tys tys' vq vq' false) (pos : Bool) :
    Sim β (O.rhsWith qa (if pos then .assumption_holds Ps (.Env tys vq) p
        else .assumption_fails Ps (.Env tys vq) p))
      (O.rhsWith qa' (if pos then .assumption_holds P (.Env tys' vq') p'
        else .assumption_fails P (.Env tys' vq') p')) := by
  rw [rhs_asm hR hP.resp, rhs_asm hR hP.cons.1, capture_env, capture_env]
  obtain ⟨Te, Γ, k, u, vars, vars', he, hk, hE, h1, h2⟩ := hx
  exact truth_sim hB hSo hF hasms hP hd
    ⟨Te, Γ, k, u, vars, vars', he, hk, hE, agree_part h1 (fun _ h => h),
      agree_part h2 (fun _ h => h)⟩ pos

omit hB hSo hF hasms in
/-- The conjunctions and disjunctions of parts of a proposition. -/
theorem list_sim (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {u : Bool}
    {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (hE : EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars'))
    {t t' : Expr} {vq vq' : List Binding} (h1 : Inox.Local.Agree t vq vars)
    (h2 : Inox.Local.Agree t' vq' vars') (and : Bool) :
    ∀ {es es' : List Expr},
      Encodes N S Te true Γ (if and then .PropAnd es else .PropOr es)
        (if and then .PropAnd es' else .PropOr es') .prop u →
      (∀ z, occurs_free_exprs z es = true → occurs_free z t = true) →
      (∀ z, occurs_free_exprs z es' = true → occurs_free z t' = true) →
      Sim β (all_hold_with O qa Ps (.Env tys (cvars tys vq t)) es)
          (all_hold_with O qa' P (.Env tys' (cvars tys' vq' t')) es') ∧
        Sim β (some_fails_with O qa Ps (.Env tys (cvars tys vq t)) es)
          (some_fails_with O qa' P (.Env tys' (cvars tys' vq' t')) es') ∧
        Sim β (some_holds_with O qa Ps (.Env tys (cvars tys vq t)) es)
          (some_holds_with O qa' P (.Env tys' (cvars tys' vq' t')) es') ∧
        Sim β (all_fail_with O qa Ps (.Env tys (cvars tys vq t)) es)
          (all_fail_with O qa' P (.Env tys' (cvars tys' vq' t')) es')
  | [], es', he, _, _ => by
    cases and <;> cases he
    all_goals first
      | exact ⟨.refl _ _, .refl _ _, .refl _ _, .refl _ _⟩
      | cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›
  | a :: es, es', he, hs, hs' => by
    cases and
    · cases he
      all_goals try cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›
      rename_i a' es' ka hka ha hr
      have ih := list_sim hP hE h1 h2 false hr (fun z hz => hs z (by simp [occurs_free_exprs, hz]))
        (fun z hz => hs' z (by simp [occurs_free_exprs, hz]))
      have A := atom_sim hP ha hka hE h1 h2 (fun z hz => hs z (by simp [occurs_free_exprs, hz]))
        (fun z hz => hs' z (by simp [occurs_free_exprs, hz]))
      simp only [all_hold_with, some_fails_with, some_holds_with, all_fail_with]
      exact ⟨Sim.and (A true) ih.1, Sim.or (A false) (Sim.and (A true) ih.2.1),
        Sim.or (A true) (Sim.and (A false) ih.2.2.1), Sim.and (A false) ih.2.2.2⟩
    · cases he
      all_goals try cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›
      rename_i a' es' ka hka ha hr
      have ih := list_sim hP hE h1 h2 true hr (fun z hz => hs z (by simp [occurs_free_exprs, hz]))
        (fun z hz => hs' z (by simp [occurs_free_exprs, hz]))
      have A := atom_sim hP ha hka hE h1 h2 (fun z hz => hs z (by simp [occurs_free_exprs, hz]))
        (fun z hz => hs' z (by simp [occurs_free_exprs, hz]))
      simp only [all_hold_with, some_fails_with, some_holds_with, all_fail_with]
      exact ⟨Sim.and (A true) ih.1, Sim.or (A false) (Sim.and (A true) ih.2.1),
        Sim.or (A true) (Sim.and (A false) ih.2.2.1), Sim.and (A false) ih.2.2.2⟩

omit hB hSo hF hasms in
/-- Extensional equalities of values that relate. -/
theorem ext_eq (hH : Hyps O Ps P N R E T0 S) (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    {k : Kind} (hc : CmpExt S k) {a a' b b' : Value} (ha : Rel O P N R E T0 S k a a')
    (hb : Rel O P N R E T0 S k b b') :
    qa (.ext_equal Ps a b) = qa' (.ext_equal P a' b') := by
  obtain ⟨γ, d1, d2⟩ := hH.ext hc ha hb
  rw [hP.aux rfl d1, hP.cons.2 _ _ rfl d2]

omit hB hSo hF hasms in
theorem member_eq (hH : Hyps O Ps P N R E T0 S) (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    {k : Kind} (hc : CmpExt S k) {a a' : Value} (ha : Rel O P N R E T0 S k a a') :
    ∀ {xs xs' : List Value}, Inox.SetOps.Each (Rel O P N R E T0 S k) xs xs' →
      ext_member_with O qa Ps xs a = ext_member_with O qa' P xs' a'
  | _, _, .nil => rfl
  | _, _, .cons hx hr => by
    simp only [ext_member_with, ext_eq hH hP hc ha hx, member_eq hH hP hc ha hr]

omit hB hSo hF hasms in
theorem subset_eq (hH : Hyps O Ps P N R E T0 S) (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    {k : Kind} (hc : CmpExt S k) {ys ys' : List Value}
    (hy : Inox.SetOps.Each (Rel O P N R E T0 S k) ys ys') :
    ∀ {xs xs' : List Value}, Inox.SetOps.Each (Rel O P N R E T0 S k) xs xs' →
      ext_subset_with O qa Ps xs ys = ext_subset_with O qa' P xs' ys'
  | _, _, .nil => rfl
  | _, _, .cons hx hr => by
    simp only [ext_subset_with, member_eq hH hP hc hx hy, subset_eq hH hP hc hy hr]

/-- Two parts of a proposition evaluate back from the encoded program, at some fuel. -/
theorem eval2_up (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    (hd : (if fa then β else !β) = true)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {l l' r r' : Expr} {k1 k2 : Kind} {u : Bool}
    (hl : Encodes N S Te true Γ l l' k1 u) (hr : Encodes N S Te true Γ r r' k2 u)
    {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (hE : EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars'))
    {t t' : Expr} {vq vq' : List Binding} (h1 : Inox.Local.Agree t vq vars)
    (h2 : Inox.Local.Agree t' vq' vars')
    (hsl : ∀ z, occurs_free z l = true → occurs_free z t = true)
    (hsl' : ∀ z, occurs_free z l' = true → occurs_free z t' = true)
    (hsr : ∀ z, occurs_free z r = true → occurs_free z t = true)
    (hsr' : ∀ z, occurs_free z r' = true → occurs_free z t' = true)
    {n : Int} {a' b' : Value}
    (ha : eval_with O qa' P true n (.Env tys' (cvars tys' vq' t')) l' = .Ok a')
    (hb : eval_with O qa' P true n (.Env tys' (cvars tys' vq' t')) r' = .Ok b') :
    ∃ m a b, eval_with O qa Ps true m (.Env tys (cvars tys vq t)) l = .Ok a ∧
      eval_with O qa Ps true m (.Env tys (cvars tys vq t)) r = .Ok b ∧
      Rel O P N R E T0 S k1 a a' ∧ Rel O P N R E T0 S k2 b b' := by
  obtain ⟨a, m1, ea, hra⟩ := eval1_up hB hSo hF hasms hP hd hl hE (agree_part h1 hsl)
    (agree_part h2 hsl') ha
  obtain ⟨b, m2, eb, hrb⟩ := eval1_up hB hSo hF hasms hP hd hr hE (agree_part h1 hsr)
    (agree_part h2 hsr') hb
  exact ⟨max m1 m2, a, b, (Inox.BridgeWith.eval_mono_all hB.sound (Int.le_max_left _ _) _ _).ok ea,
    (Inox.BridgeWith.eval_mono_all hB.sound (Int.le_max_right _ _) _ _).ok eb, hra, hrb⟩

/-- Two parts of a proposition evaluate forward to the encoded program with enough fuel. -/
theorem eval2_down (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    (hd : (if fa then β else !β) = false)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {l l' r r' : Expr} {k1 k2 : Kind} {u : Bool}
    (hl : Encodes N S Te true Γ l l' k1 u) (hr : Encodes N S Te true Γ r r' k2 u)
    {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (hE : EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars'))
    {t t' : Expr} {vq vq' : List Binding} (h1 : Inox.Local.Agree t vq vars)
    (h2 : Inox.Local.Agree t' vq' vars')
    (hsl : ∀ z, occurs_free z l = true → occurs_free z t = true)
    (hsl' : ∀ z, occurs_free z l' = true → occurs_free z t' = true)
    (hsr : ∀ z, occurs_free z r = true → occurs_free z t = true)
    (hsr' : ∀ z, occurs_free z r' = true → occurs_free z t' = true)
    {n : Int} {a b : Value}
    (ha : eval_with O qa Ps true n (.Env tys (cvars tys vq t)) l = .Ok a)
    (hb : eval_with O qa Ps true n (.Env tys (cvars tys vq t)) r = .Ok b) :
    ∃ m a' b', eval_with O qa' P true m (.Env tys' (cvars tys' vq' t')) l' = .Ok a' ∧
      eval_with O qa' P true m (.Env tys' (cvars tys' vq' t')) r' = .Ok b' ∧
      Rel O P N R E T0 S k1 a a' ∧ Rel O P N R E T0 S k2 b b' := by
  obtain ⟨a', m1, hra, ea⟩ := eval1_down hB hSo hF hasms hP hd hl hE (agree_part h1 hsl)
    (agree_part h2 hsl') ha
  obtain ⟨b', m2, hrb, eb⟩ := eval1_down hB hSo hF hasms hP hd hr hE (agree_part h1 hsr)
    (agree_part h2 hsr') hb
  exact ⟨max m1 m2, a', b', ea _ (Int.le_max_left _ _), eb _ (Int.le_max_right _ _), hra, hrb⟩

/-- Whether an expression is a quantifier. -/
def isForall : Expr → Bool
  | .Forall .. => true
  | _ => false

/-- Whether a proposition holds or fails, but for quantifiers. -/
theorem prop_sim (hH : Hyps O Ps P N R E T0 S) (hP : StepProps O Ps P N R E T0 S qa qa' β false)
    {t t' : Expr} (hnf : isForall t = false) {tys tys' : List TypeBinding} {vq vq' : List Binding}
    (hx : ExprAt O P N R E T0 S t t' tys tys' vq vq' true) (pos : Bool) :
    Sim β (O.rhsWith qa (if pos then .prop_holds Ps (.Env tys vq) t else .prop_fails Ps (.Env tys vq) t))
      (O.rhsWith qa' (if pos then .prop_holds P (.Env tys' vq') t'
        else .prop_fails P (.Env tys' vq') t')) := by
  obtain ⟨Te, Γ, k, u, vars, vars', he, hk, hE, h1, h2⟩ := hx
  simp only [ite_true] at hk
  subst hk
  have he0 := he
  cases he
  case forall_ => simp [isForall] at hnf
  case forallUnused => simp [isForall] at hnf
  case propNot hka ha =>
    have A := atom_sim hP ha hka hE h1 h2 (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz])
    cases pos <;> simp only [Oracle.rhsWith, capture_env, ite_true, Bool.false_eq_true, ite_false]
    · exact A true
    · exact A false
  case propImplies hka hkb ha hb =>
    have A := atom_sim hP ha hka hE h1 h2 (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz])
    have B := atom_sim hP hb hkb hE h1 h2 (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz])
    cases pos <;> simp only [Oracle.rhsWith, capture_env, ite_true, Bool.false_eq_true, ite_false]
    · exact Sim.and (A true) (B false)
    · exact Sim.or (A false) (Sim.and (A true) (B true))
  case propEquals hka hkb ha hb =>
    have A := atom_sim hP ha hka hE h1 h2 (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz])
    have B := atom_sim hP hb hkb hE h1 h2 (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz])
    cases pos <;> simp only [Oracle.rhsWith, capture_env, ite_true, Bool.false_eq_true, ite_false]
    · exact Sim.or (Sim.and (A true) (B false)) (Sim.and (A false) (B true))
    · exact Sim.or (Sim.and (A true) (B true)) (Sim.and (A false) (B false))
  case propIf hkc hka hkb hc ha hb =>
    have C := atom_sim hP hc hkc hE h1 h2 (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz])
    have A := atom_sim hP ha hka hE h1 h2 (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz])
    have B := atom_sim hP hb hkb hE h1 h2 (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz])
    cases pos <;> simp only [Oracle.rhsWith, capture_env, ite_true, Bool.false_eq_true, ite_false]
    · exact Sim.or (Sim.and (C true) (A false)) (Sim.and (C false) (B false))
    · exact Sim.or (Sim.and (C true) (A true)) (Sim.and (C false) (B true))
  case propAndNil | propAndCons =>
    have L := list_sim hP hE h1 h2 true he0 (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz])
    cases pos <;> simp only [Oracle.rhsWith, capture_env, ite_true, Bool.false_eq_true, ite_false]
    · exact L.2.1
    · exact L.1
  case propOrNil | propOrCons =>
    have L := list_sim hP hE h1 h2 false he0 (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz])
    cases pos <;> simp only [Oracle.rhsWith, capture_env, ite_true, Bool.false_eq_true, ite_false]
    · exact L.2.2.2
    · exact L.2.2.1
  case extEquals hc ha hb =>
    cases β
    all_goals cases pos <;> simp only [Oracle.rhsWith, capture_env, ite_true, Bool.false_eq_true,
      ite_false]
    all_goals first
      | (apply Sim.of_up
         simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
         rintro ⟨_, a', b', ⟨ea', eb'⟩, hq'⟩
         obtain ⟨m, a, b, ea, eb, hra, hrb⟩ := eval2_up hB hSo hF hasms hP rfl ha hb hE h1 h2
           (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) ea' eb'
         exact ⟨m, a, b, ⟨ea, eb⟩, by rw [ext_eq hH hP hc hra hrb]; exact hq'⟩)
      | (apply Sim.of_down
         simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
         rintro ⟨n, a, b, ⟨ea, eb⟩, hq⟩
         obtain ⟨m, a', b', ea', eb', hra, hrb⟩ := eval2_down hB hSo hF hasms hP rfl ha hb hE h1 h2
           (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) ea eb
         exact ⟨m, a', b', ⟨ea', eb'⟩, by rw [← ext_eq hH hP hc hra hrb]; exact hq⟩)
  case extMember hc ha hb =>
    cases β
    all_goals cases pos <;> simp only [Oracle.rhsWith, capture_env, ite_true, Bool.false_eq_true,
      ite_false]
    all_goals first
      | (apply Sim.of_up
         simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
         rintro ⟨_, a', base', xs', ⟨ea', eb'⟩, hq'⟩
         obtain ⟨m, a, b, ea, eb, hra, hrb⟩ := eval2_up hB hSo hF hasms hP rfl ha hb hE h1 h2
           (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) ea' eb'
         obtain ⟨t1, t1', xs, xs'', rfl, hs, hX, -⟩ := rel_set_inv hrb
         cases hs
         exact ⟨m, a, t1, xs, ⟨ea, eb⟩, by rw [member_eq hH hP hc hra hX]; exact hq'⟩)
      | (apply Sim.of_down
         simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
         rintro ⟨n, a, base, xs, ⟨ea, eb⟩, hq⟩
         obtain ⟨m, a', b', ea', eb', hra, hrb⟩ := eval2_down hB hSo hF hasms hP rfl ha hb hE h1 h2
           (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) ea eb
         obtain ⟨t1, t1', xs0, xs', hs, rfl, hX, -⟩ := rel_set_inv hrb
         cases hs
         exact ⟨m, a', t1', xs', ⟨ea', eb'⟩, by rw [← member_eq hH hP hc hra hX]; exact hq⟩)
  case extSubset hc ha hb =>
    cases β
    all_goals cases pos <;> simp only [Oracle.rhsWith, capture_env, ite_true, Bool.false_eq_true,
      ite_false]
    all_goals first
      | (apply Sim.of_up
         simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
         rintro ⟨_, b1', xs', b2', ys', ⟨ea', eb'⟩, hq'⟩
         obtain ⟨m, a, b, ea, eb, hra, hrb⟩ := eval2_up hB hSo hF hasms hP rfl ha hb hE h1 h2
           (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) ea' eb'
         obtain ⟨t1, t1', xs, xs'', rfl, hs, hX, -⟩ := rel_set_inv hra
         cases hs
         obtain ⟨t2, t2', ys, ys'', rfl, hs, hY, -⟩ := rel_set_inv hrb
         cases hs
         exact ⟨m, t1, xs, t2, ys, ⟨ea, eb⟩, by rw [subset_eq hH hP hc hY hX]; exact hq'⟩)
      | (apply Sim.of_down
         simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
         rintro ⟨n, b1, xs, b2, ys, ⟨ea, eb⟩, hq⟩
         obtain ⟨m, a', b', ea', eb', hra, hrb⟩ := eval2_down hB hSo hF hasms hP rfl ha hb hE h1 h2
           (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) (fun z hz => by simp [occurs_free, hz]) ea eb
         obtain ⟨t1, t1', xs0, xs', hs, rfl, hX, -⟩ := rel_set_inv hra
         cases hs
         obtain ⟨t2, t2', ys0, ys', hs, rfl, hY, -⟩ := rel_set_inv hrb
         cases hs
         exact ⟨m, t1', xs', t2', ys', ⟨ea', eb'⟩, by rw [← subset_eq hH hP hc hY hX]; exact hq⟩)
  all_goals (try cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)
  all_goals (cases pos <;> simp only [Oracle.rhsWith, ite_true, Bool.false_eq_true, ite_false] <;>
    exact Sim.refl _ _)

omit hB hSo hF hasms in
theorem detC_of_cons (hP : StepProps O Ps P N R E T0 S qa qa' β fa) {r : Question}
    (hx : qaux r = true) (hd : ∃ γ, O.DetC SQ r γ) (h : qa' r = true) : O.DetC SQ r true := by
  obtain ⟨γ, hγ⟩ := hd
  have := hP.cons.2 _ _ hx hγ
  rw [h] at this
  subst this
  exact hγ

omit hB hSo hF hasms in
theorem param_ids_len : ∀ (ps : List Param), (param_ids ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_ids_len ps]

omit hB hSo hF hasms in
/-- The environments of instances of quantifiers whose parameters the body reads relate. -/
theorem used_alike {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {ps ps' : List Param}
    {ks : List Kind} {b : Bool} {Γp : Id → Option Kind} (hk : ParamsOk S N Te b Γp ps ps' ks)
    {tys tys' : List TypeBinding}
    {vars vars' : List Binding}
    (hE : EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars')) {vs vs' : List Value}
    (hR : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) {bs bs' : List Binding}
    (hbs : bind_all (param_ids ps) vs = .Ok bs) (hbs' : bind_all (param_ids ps') vs' = .Ok bs') :
    EnvAlike O P N R E T0 S Te (fun x => (((param_ids ps).zip ks).lookup x).or (Γ x))
      (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars')) := by
  obtain ⟨bs'', hbs'', hl, hn⟩ := rel_bind_app vars vars' hR hbs
  rw [(paramsOk_ids hk).1, hbs''] at hbs'
  cases hbs'
  refine ⟨hE.1, fun x kx hx => ?_⟩
  simp only [env_vars]
  rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
  · exact hl x _ hz
  · obtain ⟨u1, u1', g1, g2, g3⟩ := hE.2 x kx hx
    obtain ⟨n1, n2⟩ := hn x hz
    exact ⟨u1, u1', by rw [n1]; exact g1, by rw [n2]; exact g2, g3⟩

omit hB hSo hF hasms in
/-- The environments of instances of quantifiers whose parameters the body doesn't read relate. -/
theorem unused_alike {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {ps : List Param}
    {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (hE : EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars')) {vs vs' : List Value}
    {bs bs' : List Binding}
    (hbs : bind_all (param_ids ps) vs = .Ok bs) (hbs' : bind_all (param_ids ps) vs' = .Ok bs') :
    EnvAlike O P N R E T0 S Te (fun x => if x ∈ param_ids ps then none else Γ x)
      (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars')) := by
  refine ⟨hE.1, fun x kx hx => ?_⟩
  simp only [env_vars]
  simp only [] at hx
  split at hx
  · cases hx
  · next hxn =>
    obtain ⟨u1, u1', g1, g2, g3⟩ := hE.2 x kx hx
    exact ⟨u1, u1', by rw [lookup_other hbs vars x hxn]; exact g1,
      by rw [lookup_other hbs' vars' x hxn]; exact g2, g3⟩

/-- Whether a quantifier holds, with answers of a step that give its assumptions `β`. -/
theorem forall_holds_sim (hFt : ftOf Ps = .TotalFunctions) (hFt' : ftOf P = .TotalFunctions)
    (hH : Hyps O Ps P N R E T0 S) (hP : StepProps O Ps P N R E T0 S qa qa' β true)
    {t t' : Expr} (hf : isForall t = true) {tys tys' : List TypeBinding} {vq vq' : List Binding}
    (hx : ExprAt O P N R E T0 S t t' tys tys' vq vq' true) :
    Sim β (O.rhsWith qa (.prop_holds Ps (.Env tys vq) t))
      (O.rhsWith qa' (.prop_holds P (.Env tys' vq') t')) := by
  obtain ⟨Te, Γ, k, u, vars, vars', he, hk, hE, h1, h2⟩ := hx
  simp only [ite_true] at hk
  subst hk
  cases he
  case forall_ hkb hcb hk hb hub hb2 =>
    obtain rfl := hcb (.inl rfl)
    obtain rfl := hb2 (.inr rfl)
    rename_i ps ps' body body' ks kb
    have P3 := hH.params (tys := tys) (tys' := tys') hE.1 hk
      (cvars tys vq (.Forall ps (.BooleanLiteral true)))
      (cvars tys' vq' (.Forall ps' (.BooleanLiteral true)))
    cases β
    · apply Sim.of_up
      intro h
      rw [rhs_forall_holds hFt'] at h
      rw [rhs_forall_holds hFt]
      intro vs hvs
      obtain ⟨vs', hd', hRv⟩ := P3.2.1 vs (hP.paramsT hE.1 hk hvs)
      obtain ⟨bs', hbs', hh', hv'⟩ := h vs' (hP.cons.2 _ _ rfl hd')
      obtain ⟨bs, hbs⟩ := bind_len (param_ids ps) vs (by
        rw [← (paramsOk_ids hk).1, bind_all_len hbs', rel_tuple_len hRv])
      have hE' := used_alike hk hE hRv hbs hbs'
      have g1 := agree_inst (tys := tys) hbs h1
      have g2 := agree_inst (tys := tys') hbs' h2
      refine ⟨bs, hbs, ?_, fun n r hr => ?_⟩
      · rcases hP.truth (.holds ⟨Te, _, kb, _, _, _, hb, by simpa using hkb.strict (.inr rfl), hE', g1, g2⟩) with e | e
        · rw [e]; rfl
        · rw [← e]; exact hh'
      · obtain ⟨r', m, hRr, ev⟩ := eval1_down hB hSo hF hasms hP rfl hb hE' g1 g2 hr
        have := hv' m r' (ev m (Int.le_refl m))
        simpa [valT] using
          sim_neg (val_sim hasms hP hRr (kind_truth' hb (hkb.strict (.inr rfl))) true) (by simpa [valT] using this)
    · apply Sim.of_down
      intro h
      rw [rhs_forall_holds hFt] at h
      rw [rhs_forall_holds hFt']
      intro vs' hvs'
      obtain ⟨vs, hd, hRv⟩ := P3.2.2 vs' (detC_of_cons hP rfl (P3.1 vs') hvs')
      obtain ⟨bs, hbs, hh, hv⟩ := h vs (hP.aux rfl hd)
      obtain ⟨bs', hbs', -, -⟩ := rel_bind_app vars vars' hRv hbs
      rw [← (paramsOk_ids hk).1] at hbs'
      have hE' := used_alike hk hE hRv hbs hbs'
      have g1 := agree_inst (tys := tys) hbs h1
      have g2 := agree_inst (tys := tys') hbs' h2
      refine ⟨bs', hbs', ?_, fun n r' hr' => ?_⟩
      · rcases hP.truth (.holds ⟨Te, _, kb, _, _, _, hb, by simpa using hkb.strict (.inr rfl), hE', g1, g2⟩) with e | e
        · rw [e] at hh; cases hh
        · rw [e]; exact hh
      · obtain ⟨r, m, er, hRr⟩ := eval1_up hB hSo hF hasms hP rfl hb hE' g1 g2 hr'
        have := hv m r er
        simpa [valT] using
          sim_pos (val_sim hasms hP hRr (kind_truth' hb (hkb.strict (.inr rfl))) true) (by simpa [valT] using this)
  case forallUnused hps hkb hcb hb hub =>
    obtain rfl := hcb (.inl rfl)
    rename_i ps body body' kb
    have U := hH.unused (tys := tys) (tys' := tys') hE.1 hps
      (cvars tys vq (.Forall ps (.BooleanLiteral true)))
      (cvars tys' vq' (.Forall ps (.BooleanLiteral true)))
    cases β
    · apply Sim.of_up
      intro h
      rw [rhs_forall_holds hFt'] at h
      rw [rhs_forall_holds hFt]
      intro vs hvs
      have hd := hP.paramsU hE.1 hps hvs
      obtain ⟨vs', hd'⟩ := U.2.2.1
      obtain ⟨bs', hbs', hh', hv'⟩ := h vs' (hP.cons.2 _ _ rfl hd')
      obtain ⟨bs, hbs⟩ := bind_len (param_ids ps) vs (by rw [param_ids_len, U.2.2.2.1 vs hd])
      have hE' := unused_alike hE hbs hbs'
      have g1 := agree_inst (tys := tys) hbs h1
      have g2 := agree_inst (tys := tys') hbs' h2
      refine ⟨bs, hbs, ?_, fun n r hr => ?_⟩
      · rcases hP.truth (.holds ⟨Te, _, kb, _, _, _, hb, by simpa using hkb.strict (.inr rfl), hE', g1, g2⟩) with e | e
        · rw [e]; rfl
        · rw [← e]; exact hh'
      · obtain ⟨r', m, hRr, ev⟩ := eval1_down hB hSo hF hasms hP rfl hb hE' g1 g2 hr
        have := hv' m r' (ev m (Int.le_refl m))
        simpa [valT] using
          sim_neg (val_sim hasms hP hRr (kind_truth' hb (hkb.strict (.inr rfl))) true) (by simpa [valT] using this)
    · apply Sim.of_down
      intro h
      rw [rhs_forall_holds hFt] at h
      rw [rhs_forall_holds hFt']
      intro vs' hvs'
      have hd' := detC_of_cons hP rfl (U.1 vs') hvs'
      obtain ⟨vs, hd⟩ := U.2.1
      obtain ⟨bs, hbs, hh, hv⟩ := h vs (hP.aux rfl hd)
      obtain ⟨bs', hbs'⟩ := bind_len (param_ids ps) vs' (by rw [param_ids_len, U.2.2.2.2 vs' hd'])
      have hE' := unused_alike hE hbs hbs'
      have g1 := agree_inst (tys := tys) hbs h1
      have g2 := agree_inst (tys := tys') hbs' h2
      refine ⟨bs', hbs', ?_, fun n r' hr' => ?_⟩
      · rcases hP.truth (.holds ⟨Te, _, kb, _, _, _, hb, by simpa using hkb.strict (.inr rfl), hE', g1, g2⟩) with e | e
        · rw [e] at hh; cases hh
        · rw [e]; exact hh
      · obtain ⟨r, m, er, hRr⟩ := eval1_up hB hSo hF hasms hP rfl hb hE' g1 g2 hr'
        have := hv m r er
        simpa [valT] using
          sim_pos (val_sim hasms hP hRr (kind_truth' hb (hkb.strict (.inr rfl))) true) (by simpa [valT] using this)
  all_goals (try cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)
  all_goals simp [isForall] at hf

omit hB hSo hF hasms in
/-- Whether a quantifier fails. -/
theorem forall_fails_sim (hH : Hyps O Ps P N R E T0 S)
    (hP : StepProps O Ps P N R E T0 S qa qa' β fa)
    {t t' : Expr} (hf : isForall t = true) {tys tys' : List TypeBinding} {vq vq' : List Binding}
    (hx : ExprAt O P N R E T0 S t t' tys tys' vq vq' true) :
    Sim β (O.rhsWith qa (.prop_fails Ps (.Env tys vq) t))
      (O.rhsWith qa' (.prop_fails P (.Env tys' vq') t')) := by
  obtain ⟨Te, Γ, k, u, vars, vars', he, hk, hE, h1, h2⟩ := hx
  simp only [ite_true] at hk
  subst hk
  cases he
  case forall_ hkb hcb hk hb hub hb2 =>
    obtain rfl := hcb (.inl rfl)
    obtain rfl := hb2 (.inr rfl)
    rename_i ps ps' body body' ks kb
    have P3 := hH.params (tys := tys) (tys' := tys') hE.1 hk
      (cvars tys vq (.Forall ps (.BooleanLiteral true)))
      (cvars tys' vq' (.Forall ps' (.BooleanLiteral true)))
    cases β
    · apply Sim.of_up
      rw [rhs_forall_fails, rhs_forall_fails]
      rintro ⟨vs', bs', hvs', hbs', hf'⟩
      obtain ⟨vs, hd, hRv⟩ := P3.2.2 vs' (detC_of_cons hP rfl (P3.1 vs') hvs')
      obtain ⟨bs, hbs⟩ := bind_len (param_ids ps) vs (by
        rw [← (paramsOk_ids hk).1, bind_all_len hbs', rel_tuple_len hRv])
      have hE' := used_alike hk hE hRv hbs hbs'
      refine ⟨vs, bs, hP.aux rfl hd, hbs, ?_⟩
      rcases hP.truth (.fails ⟨Te, _, kb, _, _, _, hb, by simpa using hkb.strict (.inr rfl), hE',
        agree_inst (tys := tys) hbs h1, agree_inst (tys := tys') hbs' h2⟩) with e | e
      · rw [e]; rfl
      · rw [← e]; exact hf'
    · apply Sim.of_down
      rw [rhs_forall_fails, rhs_forall_fails]
      rintro ⟨vs, bs, hvs, hbs, hf⟩
      obtain ⟨vs', hd', hRv⟩ := P3.2.1 vs (hP.paramsT hE.1 hk hvs)
      obtain ⟨bs', hbs', -, -⟩ := rel_bind_app vars vars' hRv hbs
      rw [← (paramsOk_ids hk).1] at hbs'
      have hE' := used_alike hk hE hRv hbs hbs'
      refine ⟨vs', bs', hP.cons.2 _ _ rfl hd', hbs', ?_⟩
      rcases hP.truth (.fails ⟨Te, _, kb, _, _, _, hb, by simpa using hkb.strict (.inr rfl), hE',
        agree_inst (tys := tys) hbs h1, agree_inst (tys := tys') hbs' h2⟩) with e | e
      · rw [e] at hf; cases hf
      · rw [e]; exact hf
  case forallUnused hps hkb hcb hb hub =>
    obtain rfl := hcb (.inl rfl)
    rename_i ps body body' kb
    have U := hH.unused (tys := tys) (tys' := tys') hE.1 hps
      (cvars tys vq (.Forall ps (.BooleanLiteral true)))
      (cvars tys' vq' (.Forall ps (.BooleanLiteral true)))
    cases β
    · apply Sim.of_up
      rw [rhs_forall_fails, rhs_forall_fails]
      rintro ⟨vs', bs', hvs', hbs', hf'⟩
      obtain ⟨vs, hd⟩ := U.2.1
      obtain ⟨bs, hbs⟩ := bind_len (param_ids ps) vs (by rw [param_ids_len, U.2.2.2.1 vs hd])
      have hE' := unused_alike hE hbs hbs'
      refine ⟨vs, bs, hP.aux rfl hd, hbs, ?_⟩
      rcases hP.truth (.fails ⟨Te, _, kb, _, _, _, hb, by simpa using hkb.strict (.inr rfl), hE',
        agree_inst (tys := tys) hbs h1, agree_inst (tys := tys') hbs' h2⟩) with e | e
      · rw [e]; rfl
      · rw [← e]; exact hf'
    · apply Sim.of_down
      rw [rhs_forall_fails, rhs_forall_fails]
      rintro ⟨vs, bs, hvs, hbs, hf⟩
      obtain ⟨vs', hd'⟩ := U.2.2.1
      obtain ⟨bs', hbs'⟩ := bind_len (param_ids ps) vs' (by rw [param_ids_len, U.2.2.2.2 vs' hd'])
      have hE' := unused_alike hE hbs hbs'
      refine ⟨vs', bs', hP.cons.2 _ _ rfl hd', hbs', ?_⟩
      rcases hP.truth (.fails ⟨Te, _, kb, _, _, _, hb, by simpa using hkb.strict (.inr rfl), hE',
        agree_inst (tys := tys) hbs h1, agree_inst (tys := tys') hbs' h2⟩) with e | e
      · rw [e] at hf; cases hf
      · rw [e]; exact hf
  all_goals (try cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)
  all_goals simp [isForall] at hf

end Sims

/-! ## Determination -/

/-- Where the answers of a step give the assumptions `β`: in the definitions of quantifiers that
hold. -/
def faOf : Question → Bool
  | .prop_holds _ _ t => isForall t
  | _ => false

section Main
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}
  (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (hasms : S.asms = true) (hFt : ftOf Ps = .TotalFunctions) (hFt' : ftOf P = .TotalFunctions)
  (hR : O.Respects) (hH : Hyps O Ps P N R E T0 S)
include hB hSo hF hasms hFt hFt' hR hH

/-- The definitions of questions that relate, with the answers of a step and answers of the
encoded program that agree with its determination. -/
theorem qrel_sim {qa qa' : Question → Bool} {β : Bool} {q q' : Question}
    (hq : QRel O Ps P N R E T0 S q q') (hP : StepProps O Ps P N R E T0 S qa qa' β (faOf q)) :
    Sim β (O.rhsWith qa q) (O.rhsWith qa' q') := by
  cases hq with
  | holds hx => exact truth_sim hB hSo hF hasms hP rfl hx true
  | fails hx => exact truth_sim hB hSo hF hasms hP rfl hx false
  | asm_holds hx => exact asm_sim hB hSo hF hasms hR hP rfl hx true
  | asm_fails hx => exact asm_sim hB hSo hF hasms hR hP rfl hx false
  | @prop_holds t t' tys tys' vq vq' hx =>
    simp only [faOf] at hP
    cases hf : isForall t
    · rw [hf] at hP
      exact prop_sim hB hSo hF hasms hH hP hf hx true
    · rw [hf] at hP
      exact forall_holds_sim hB hSo hF hasms hFt hFt' hH hP hf hx
  | @prop_fails t t' tys tys' vq vq' hx =>
    cases hf : isForall t
    · exact prop_sim hB hSo hF hasms hH hP hf hx false
    · exact forall_fails_sim hH hP hf hx

/-- **Determination is the same in the encoded program.** A question of the input that
determination answers `β` has encoded questions that it answers `β`. -/
theorem detC_encoded {q : Question} {β : Bool} (h : O.DetC SQ q β) :
    ∀ q', QRel O Ps P N R E T0 S q q' → O.DetC SQ q' β := by
  have hrhs := hB.typing.rhs_sq
  have key := Oracle.DetC.induct (S := SQ) (Mot O Ps P N R E T0 S) ?_ h
  · exact fun q' hq => key.2 q (Or.inl rfl) q' hq
  rintro q β ⟨Ec, hEc, hcf, hst⟩
  refine ⟨Oracle.DetC.closed ⟨Ec, fun r γ e => (hEc r γ e).1, hcf, hst⟩, fun q1 hq1 q1' hqr => ?_⟩
  apply Oracle.DetC.closed
  refine ⟨O.DetC SQ, fun _ _ h => h,
    fun r r' γ γ' hs d d' => Oracle.DetC.classFun sq_equivalence hrhs d hs d', fun qa' hres hag => ?_⟩
  have hqa' : O.ConsistentC qa' := ⟨hres, hag⟩
  have hsp := stepAnswers_spec hrhs hcf β (faOf q1)
  have h2 := hst _ hsp.1 hsp.2.1
  rw [hrhs q q1 _ hq1 hsp.1] at h2
  have hs := qrel_sim hB hSo hF hasms hFt hFt' hR hH hqr (stepProps hrhs hcf hEc β (faOf q1) hqa')
  rw [h2] at hs
  rcases hs with e | e
  · cases β <;> simp at e
  · exact e

end Main

variable (O Ps P N R E T0 S) in
/-- That determination is the same in the encoded program: a question of the input that
determination answers `β` has encoded questions that it answers `β`. -/
def DetEnc : Prop :=
  ∀ q β, O.DetC SQ q β → ∀ q', QRel O Ps P N R E T0 S q q' → O.DetC SQ q' β

section Cor
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}
  (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (hasms : S.asms = true) (hD : DetEnc O Ps P N R E T0 S)

include hD in
/-- An assumption that is determined to hold, or not to hold, in the input is determined alike
in the encoded program. -/
theorem asm_encoded {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind}
    {u : Bool} (hp : Encodes N S Te true Γ p p' kp u)
    (hkp : TruthKind kp p u true) {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') {β : Bool}
    (h : O.DetC SQ (.assumption_holds Ps (capture env p) p) β) :
    O.DetC SQ (.assumption_holds P (capture env' p') p') β :=
  hD _ _ h _ (asm_qrel hp hkp hE)

include hB hSo hF hasms hD in
/-- Where an encoded expression with the converse has a value with answers of the encoded
program that agree with its determination, the expression of the input has a value that relates
with the hopeful answers. -/
theorem eval_encoded {qa' : Question → Bool} (hqa' : O.ConsistentC qa')
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (he : Encodes N S Te true Γ e e' k u) {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') {n : Int} {v' : Value}
    (h : eval_with O qa' P true n env' e' = .Ok v') :
    ∃ v m, eval_with O O.hopeful Ps true m env e = .Ok v ∧ Rel O P N R E T0 S k v v' := by
  refine eval_back hB hSo hF hasms (fun hp hkp env env' hE hq => ?_) he hE h
  simp only [Oracle.hopeful, decide_eq_true_eq]
  intro hd
  have := hqa'.2 _ _ (asm_encoded hD hp hkp hE hd)
  rw [hq] at this
  cases this

include hB hSo hF hasms hD in
/-- **Where an encoded function has a value, the function of the input has one**, with the hopeful
answers, given answers of the encoded program that agree with its determination. -/
theorem apply_encoded (htot : S.totalFns = true) {qa' : Question → Bool} (hqa' : O.ConsistentC qa')
    {ks : List Kind} {k : Kind} {f f' : Value} (hf : Rel O P N R E T0 S (.fn ks k) f f')
    {vs vs' : List Value} (hvs : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
    {n : Int} {v' : Value} (h : apply_with O qa' P true n f' vs' = .Ok v') :
    ∃ v m, apply_with O O.hopeful Ps true m f vs = .Ok v ∧ Rel O P N R E T0 S k v v' := by
  cases hf with
  | @closure Tc cb ub hub hcb Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
      hv1 hv2 =>
    obtain rfl := hcb htot
    rw [apply_with] at h
    by_cases hf0 : n ≤ 0
    · rw [dite_eq_left_of_eq_true (eq_true hf0)] at h
      cases h
    · rw [dite_eq_right_of_eq_false (eq_false hf0)] at h
      split at h
      · next bs' hbs' =>
        obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := param_ids ps) (vs := vs)
          (by rw [hp, bind_all_len hbs', rel_tuple_len hvs])
        obtain ⟨bs'', hbs'', hl, hn⟩ := rel_bind_app vars vars' hvs hbs
        rw [hp, hbs'] at hbs''
        cases hbs''
        have hE : EnvAlike O P N R E T0 S Tc (fun x => ((param_ids ps).zip ks ++ Γ0).lookup x)
            (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars')) := by
          refine ⟨by simpa [env_types] using hTc, fun x kx hx => ?_⟩
          simp only [List.lookup_append] at hx
          simp only [env_vars]
          rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
          · exact hl x _ hz
          · obtain ⟨u, u', h1, h2, h3⟩ := rel_lookups hr hv1 hv2 x kx hx
            obtain ⟨g1, g2⟩ := hn x hz
            exact ⟨u, u', by rw [g1, h1], by rw [g2, h2], h3⟩
        obtain ⟨v, m, ev, hrv⟩ := eval_encoded hB hSo hF hasms hD hqa' hb hE h
        refine ⟨v, max m 0 + 1, ?_, hrv⟩
        rw [apply_with, dite_eq_right_of_eq_false (eq_false (by omega))]
        simp only [hbs]
        exact (Inox.BridgeWith.eval_mono_all hB.sound (by omega) _ _).ok ev
      · cases h
      · cases h
  | @const b w k _ hb hw _ ps ps' _ _ _ _ hp =>
    rw [apply_with] at h
    by_cases hf0 : n ≤ 0
    · rw [dite_eq_left_of_eq_true (eq_true hf0)] at h
      cases h
    · rw [dite_eq_right_of_eq_false (eq_false hf0)] at h
      split at h
      · next bs' hbs' =>
        obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := param_ids ps) (vs := vs)
          (by rw [hp, bind_all_len hbs', rel_tuple_len hvs])
        have hv : v' = w ∧ ∀ env, eval_with O O.hopeful Ps true (n - 1) env b = .Ok w := by
          cases b <;> simp only [constVal, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hb <;>
            obtain ⟨rfl, rfl⟩ := hb <;> simp only [eval_with, Result.Ok.injEq] at h ⊢ <;>
            exact ⟨h.symm, fun _ => trivial⟩
        obtain ⟨rfl, ev⟩ := hv
        refine ⟨v', n, ?_, hw⟩
        rw [apply_with, dite_eq_right_of_eq_false (eq_false hf0)]
        simp only [hbs]
        exact ev _
      · cases h
      · cases h

end Cor

end Inox.AsmConverse
