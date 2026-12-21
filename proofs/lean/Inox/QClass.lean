/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Equivalent

/-!
# Equivalent questions and determination by answers that respect them

The definitions that the proofs read the classes of questions with, apart from what they prove of
them: the least equivalence relation of a relation (`Gen`); determination by answers that respect
an equivalence of questions (`Oracle.DetC`, which `Founded.lean` proves determines what
determination does); and the equivalence of questions that ask the same of equivalent values
(`QEquiv.SQ`, `QEquiv.lean` proves that their definitions are the same).
-/

namespace Inox.Classes

/-- The least equivalence relation that holds where `R` does. -/
inductive Gen {α : Type} (R : α → α → Prop) : α → α → Prop
  | step {a b : α} : R a b → Gen R a b
  | symm {a b : α} : Gen R a b → Gen R b a
  | trans {a b c : α} : Gen R a b → Gen R b c → Gen R a c

end Inox.Classes

namespace Inox.Semantics

variable {O : Oracle} {S : Question → Question → Prop}

/-- Answers that answer equivalent questions alike. -/
def Respecting (S : Question → Question → Prop) (qa : Question → Bool) : Prop :=
  ∀ r r', S r r' → qa r = qa r'

/-- A relation that gives equivalent questions at most one answer. -/
def ClassFun (S : Question → Question → Prop) (E : Question → Bool → Prop) : Prop :=
  ∀ r r' γ γ', S r r' → E r γ → E r' γ' → γ = γ'

/-- `O.detStepC S D q β`: the definition of `q` gives `β` with all the answers that respect `S`
and agree with `D`. -/
def Oracle.detStepC (O : Oracle) (S : Question → Question → Prop) (D : Question → Bool → Prop)
    (q : Question) (β : Bool) : Prop :=
  ∀ qa, Respecting S qa → (∀ r γ, D r γ → qa r = γ) → O.rhsWith qa q = β

/-- A step of determination with answers that respect `S`, from a relation below `D`. -/
def Oracle.stepC (O : Oracle) (S : Question → Question → Prop) (D : Question → Bool → Prop)
    (q : Question) (β : Bool) : Prop :=
  ∃ E : Question → Bool → Prop, (∀ q β, E q β → D q β) ∧ ClassFun S E ∧ O.detStepC S E q β

/-- Determination with answers that respect `S`: the least relation closed under its steps. -/
def Oracle.DetC (O : Oracle) (S : Question → Question → Prop) (q : Question) (β : Bool) : Prop :=
  ∀ D : Question → Bool → Prop, (∀ q β, O.stepC S D q β → D q β) → D q β

theorem Oracle.stepC_mono {D D' : Question → Bool → Prop} (h : ∀ q β, D q β → D' q β)
    {q : Question} {β : Bool} : O.stepC S D q β → O.stepC S D' q β
  | ⟨E, hE, hf, hs⟩ => ⟨E, fun q β e => h q β (hE q β e), hf, hs⟩

theorem Oracle.DetC.induct (M : Question → Bool → Prop) (hM : ∀ q β, O.stepC S M q β → M q β)
    {q : Question} {β : Bool} (h : O.DetC S q β) : M q β :=
  h M hM

theorem Oracle.DetC.closed {q : Question} {β : Bool} (h : O.stepC S (O.DetC S) q β) :
    O.DetC S q β :=
  fun D hD => hD q β (by
    obtain ⟨E, hE, hf, hs⟩ := h
    exact ⟨E, fun r γ e => hE r γ e D hD, hf, hs⟩)

theorem Oracle.DetC.unfold {q : Question} {β : Bool} (h : O.DetC S q β) :
    O.stepC S (O.DetC S) q β :=
  Oracle.DetC.induct (O.stepC S (O.DetC S))
    (fun _ _ hs => Oracle.stepC_mono (fun _ _ => Oracle.DetC.closed) hs) h

/-- A question whose definition is that of a determined question, with all answers, is determined
alike. -/
theorem Oracle.DetC.of_rhs {q q' : Question} {β : Bool} (h : O.DetC S q β)
    (e : ∀ qa, O.rhsWith qa q' = O.rhsWith qa q) : O.DetC S q' β :=
  let ⟨E, hE, hf, hs⟩ := h.unfold
  Oracle.DetC.closed ⟨E, hE, hf, fun qa hr he => (e qa).trans (hs qa hr he)⟩

/-- A question whose definition is `true` wherever that of a question determined `true` is, is
determined `true`. -/
theorem Oracle.DetC.of_rhs_true {q q' : Question} (h : O.DetC S q true)
    (e : ∀ qa, O.rhsWith qa q = true → O.rhsWith qa q' = true) : O.DetC S q' true :=
  let ⟨E, hE, hf, hs⟩ := h.unfold
  Oracle.DetC.closed ⟨E, hE, hf, fun qa hr he => e qa (hs qa hr he)⟩

section
variable (hS : Equivalence S)
  (hrhs : ∀ q q' qa, S q q' → Respecting S qa → O.rhsWith qa q = O.rhsWith qa q')
include hrhs

/-- Determination with answers that respect `S` is the same for equivalent questions. -/
theorem Oracle.DetC.inv {q q' : Question} {β : Bool} (h : O.DetC S q β) (hq : S q q') :
    O.DetC S q' β :=
  let ⟨E, hE, hf, hs⟩ := h.unfold
  Oracle.DetC.closed ⟨E, hE, hf, fun qa hqa he => (hrhs q q' qa hq hqa).symm.trans (hs qa hqa he)⟩

include hS

open Classical in
/-- Answers that respect `S` and agree with `E`, then with `E'`, on the classes of their
questions. -/
noncomputable def classAnswers (S : Question → Question → Prop) (E E' : Question → Bool → Prop)
    (r : Question) : Bool :=
  if h : ∃ r0 β, S r0 r ∧ E r0 β then (Classical.choose (Classical.choose_spec h))
  else if h' : ∃ r0 β, S r0 r ∧ E' r0 β then (Classical.choose (Classical.choose_spec h'))
  else false

omit hrhs in
theorem classAnswers_spec {E E' : Question → Bool → Prop} (hE : ClassFun S E)
    (hE' : ClassFun S E')
    (hx : ∀ r r' β γ, S r r' → E r β → E' r' γ → β = γ) :
    Respecting S (classAnswers S E E') ∧ (∀ r β, E r β → classAnswers S E E' r = β) ∧
      (∀ r γ, E' r γ → classAnswers S E E' r = γ) := by
  -- The answer of a question is that of any question of its class in `E`, else in `E'`.
  have key : ∀ r, (∀ r0 β, S r0 r → E r0 β → classAnswers S E E' r = β) ∧
      ((¬∃ r0 β, S r0 r ∧ E r0 β) → ∀ r0 γ, S r0 r → E' r0 γ → classAnswers S E E' r = γ) ∧
      (∀ r0 γ, S r0 r → E' r0 γ → classAnswers S E E' r = γ) := by
    intro r
    have h1 : ∀ r0 β, S r0 r → E r0 β → classAnswers S E E' r = β := by
      intro r0 β hr he
      have h : ∃ r0 β, S r0 r ∧ E r0 β := ⟨r0, β, hr, he⟩
      unfold classAnswers
      rw [dite_eq_left h]
      obtain ⟨hs, he'⟩ := Classical.choose_spec (Classical.choose_spec h)
      exact hE _ _ _ _ (hS.trans hs (hS.symm hr)) he' he
    have h2 : (¬∃ r0 β, S r0 r ∧ E r0 β) → ∀ r0 γ, S r0 r → E' r0 γ →
        classAnswers S E E' r = γ := by
      intro hn r0 γ hr he
      have h' : ∃ r0 γ, S r0 r ∧ E' r0 γ := ⟨r0, γ, hr, he⟩
      unfold classAnswers
      rw [dite_eq_right hn, dite_eq_left h']
      obtain ⟨hs, he'⟩ := Classical.choose_spec (Classical.choose_spec h')
      exact hE' _ _ _ _ (hS.trans hs (hS.symm hr)) he' he
    refine ⟨h1, h2, fun r0 γ hr he => ?_⟩
    by_cases hn : ∃ r0 β, S r0 r ∧ E r0 β
    · obtain ⟨r1, β, hr1, he1⟩ := hn
      rw [h1 r1 β hr1 he1]
      exact hx r1 r0 β γ (hS.trans hr1 (hS.symm hr)) he1 he
    · exact h2 hn r0 γ hr he
  refine ⟨fun r r' hr => ?_, fun r β he => (key r).1 r β (hS.refl r) he,
    fun r γ he => (key r).2.2 r γ (hS.refl r) he⟩
  by_cases hn : ∃ r0 β, S r0 r ∧ E r0 β
  · obtain ⟨r0, β, hr0, he⟩ := hn
    rw [(key r).1 r0 β hr0 he, (key r').1 r0 β (hS.trans hr0 hr) he]
  · by_cases hn' : ∃ r0 γ, S r0 r ∧ E' r0 γ
    · obtain ⟨r0, γ, hr0, he⟩ := hn'
      have hn2 : ¬∃ r0 β, S r0 r' ∧ E r0 β := fun ⟨r1, β, h1, h2⟩ =>
        hn ⟨r1, β, hS.trans h1 (hS.symm hr), h2⟩
      rw [(key r).2.1 hn r0 γ hr0 he, (key r').2.1 hn2 r0 γ (hS.trans hr0 hr) he]
    · have hn2 : ¬∃ r0 β, S r0 r' ∧ E r0 β := fun ⟨r1, β, h1, h2⟩ =>
        hn ⟨r1, β, hS.trans h1 (hS.symm hr), h2⟩
      have hn2' : ¬∃ r0 γ, S r0 r' ∧ E' r0 γ := fun ⟨r1, γ, h1, h2⟩ =>
        hn' ⟨r1, γ, hS.trans h1 (hS.symm hr), h2⟩
      unfold classAnswers
      rw [dite_eq_right hn, dite_eq_right hn', dite_eq_right hn2, dite_eq_right hn2']

/-- Determination with answers that respect `S` gives equivalent questions one answer. -/
theorem Oracle.DetC.classFun {q q' : Question} {β γ : Bool} (h : O.DetC S q β) (hq : S q q')
    (h' : O.DetC S q' γ) : β = γ := by
  have := Oracle.DetC.induct (S := S)
    (fun q β => O.DetC S q β ∧ ∀ q' γ, S q q' → O.DetC S q' γ → β = γ) ?_ h
  · exact this.2 q' γ hq h'
  rintro q β ⟨E, hE, hf, hs⟩
  refine ⟨Oracle.DetC.closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩, fun q' γ hq h' => ?_⟩
  obtain ⟨E', hE', hf', hs'⟩ := h'.unfold
  obtain ⟨hres, hl, hr⟩ := classAnswers_spec hS hf hf'
    (fun r r' β γ hrr e e' => (hE r β e).2 r' γ hrr (hE' r' γ e'))
  exact (hs _ hres hl).symm.trans ((hrhs q q' _ hq hres).trans (hs' _ hres hr))

end

end Inox.Semantics

namespace Inox.QEquiv

open Inox.Semantics Inox.Equivalent Inox.Classes

/-- Environments whose variables have equivalent values where the match `m` of
expressions or types pairs them, under some pairing `rho` of their bound variables. -/
def EnvM (m : List TypeBinding → List TypeBinding → List IdPair → Option (List IdPair))
    (e1 e2 : Env) : Prop :=
  ∃ ta tb v1 v2 rho, e1 = .Env ta v1 ∧ e2 = .Env tb v2 ∧ G rho v1 v2 (m ta tb rho)

/-- Environments where the match `m` of types succeeds under some pairing of
their bound variables: the shape of a value at a type reads no variable. -/
def SEnv (m : List TypeBinding → List TypeBinding → List IdPair → Option (List IdPair))
    (e1 e2 : Env) : Prop :=
  ∃ ta tb v1 v2 rho ps, e1 = .Env ta v1 ∧ e2 = .Env tb v2 ∧ m ta tb rho = some ps

/-- Two questions that ask the same of equivalent values, in environments that give equivalent
values to the variables that their types and expressions read. -/
inductive QE : Question → Question → Prop where
  | has_type {P e1 e2 v w t u} : EV v w → EnvM (fun ta tb rho => pair_type ta tb rho t u) e1 e2 →
      QE (.has_type P e1 v t) (.has_type P e2 w u)
  | holds {P e1 e2 p q} : EnvM (fun ta tb rho => pair_expr ta tb rho p q) e1 e2 →
      QE (.holds P e1 p) (.holds P e2 q)
  | fails {P e1 e2 p q} : EnvM (fun ta tb rho => pair_expr ta tb rho p q) e1 e2 →
      QE (.fails P e1 p) (.fails P e2 q)
  | invariant_holds {P f args1 args2 tenv1 tenv2 v w ps} : EV v w →
      pair_types tenv1 tenv2 [] args1 args2 = some ps →
      QE (.invariant_holds P f args1 tenv1 v) (.invariant_holds P f args2 tenv2 w)
  | function_has_type {P e1 e2 f g ts us t u} : EV f g →
      EnvM (fun ta tb rho => pair_type ta tb rho (.FunctionType ts t) (.FunctionType us u)) e1 e2 →
      QE (.function_has_type P e1 f ts t) (.function_has_type P e2 g us u)
  | pi_has_type {P e1 e2 f g ps qs t u} : EV f g →
      EnvM (fun ta tb rho => pair_type ta tb rho (.PiType ps t) (.PiType qs u)) e1 e2 →
      QE (.pi_has_type P e1 f ps t) (.pi_has_type P e2 g qs u)
  | function_terminates {P e1 e2 f g ts us} : EV f g →
      EnvM (fun ta tb rho => pair_types ta tb rho ts us) e1 e2 →
      QE (.function_terminates P e1 f ts) (.function_terminates P e2 g us)
  | pi_terminates {P e1 e2 f g ps qs} : EV f g → EnvM (fun ta tb rho => pair_params ta tb rho ps qs) e1 e2 →
      QE (.pi_terminates P e1 f ps) (.pi_terminates P e2 g qs)
  | sigma_has_type {P e1 e2 vs ws ps qs t u} : EVs vs ws →
      EnvM (fun ta tb rho => pair_type ta tb rho (.SigmaType ps t) (.SigmaType qs u)) e1 e2 →
      QE (.sigma_has_type P e1 vs ps t) (.sigma_has_type P e2 ws qs u)
  | have_types {P e1 e2 vs ws ts us} : EVs vs ws → EnvM (fun ta tb rho => pair_types ta tb rho ts us) e1 e2 →
      QE (.have_types P e1 vs ts) (.have_types P e2 ws us)
  | params_have_types {P e1 e2 vs ws ps qs} : EVs vs ws →
      EnvM (fun ta tb rho => pair_params ta tb rho ps qs) e1 e2 →
      QE (.params_have_types P e1 vs ps) (.params_have_types P e2 ws qs)
  | all_have_type {P e1 e2 vs ws t u} : EVs vs ws → EnvM (fun ta tb rho => pair_type ta tb rho t u) e1 e2 →
      QE (.all_have_type P e1 vs t) (.all_have_type P e2 ws u)
  | bag_has_type {P e1 e2 xs ys t u} : EB xs ys → EnvM (fun ta tb rho => pair_type ta tb rho t u) e1 e2 →
      QE (.bag_has_type P e1 xs t) (.bag_has_type P e2 ys u)
  | map_has_type {P e1 e2 xs ys t u t' u'} : EM xs ys →
      EnvM (fun ta tb rho => pair_type ta tb rho (.MapType t u) (.MapType t' u')) e1 e2 →
      QE (.map_has_type P e1 xs t u) (.map_has_type P e2 ys t' u')
  | has_shape {P e1 e2 v w t u} : EV v w → SEnv (fun ta tb rho => pair_type ta tb rho t u) e1 e2 →
      QE (.has_shape P e1 v t) (.has_shape P e2 w u)
  | function_has_shape {P e1 e2 f g ts us t u} : EV f g →
      SEnv (fun ta tb rho => pair_type ta tb rho (.FunctionType ts t) (.FunctionType us u)) e1 e2 →
      QE (.function_has_shape P e1 f ts t) (.function_has_shape P e2 g us u)
  | have_shapes {P e1 e2 vs ws ts us} : EVs vs ws → SEnv (fun ta tb rho => pair_types ta tb rho ts us) e1 e2 →
      QE (.have_shapes P e1 vs ts) (.have_shapes P e2 ws us)
  | all_have_shape {P e1 e2 vs ws t u} : EVs vs ws → SEnv (fun ta tb rho => pair_type ta tb rho t u) e1 e2 →
      QE (.all_have_shape P e1 vs t) (.all_have_shape P e2 ws u)
  | bag_has_shape {P e1 e2 xs ys t u} : EB xs ys → SEnv (fun ta tb rho => pair_type ta tb rho t u) e1 e2 →
      QE (.bag_has_shape P e1 xs t) (.bag_has_shape P e2 ys u)
  | map_has_shape {P e1 e2 xs ys t u t' u'} : EM xs ys →
      SEnv (fun ta tb rho => pair_type ta tb rho (.MapType t u) (.MapType t' u')) e1 e2 →
      QE (.map_has_shape P e1 xs t u) (.map_has_shape P e2 ys t' u')
  | assumption_holds {P e1 e2 p q} : EV (.PropV p e1) (.PropV q e2) →
      QE (.assumption_holds P e1 p) (.assumption_holds P e2 q)
  | assumption_fails {P e1 e2 p q} : EV (.PropV p e1) (.PropV q e2) →
      QE (.assumption_fails P e1 p) (.assumption_fails P e2 q)
  | prop_holds {P e1 e2 p q} : EV (.PropV p e1) (.PropV q e2) →
      QE (.prop_holds P e1 p) (.prop_holds P e2 q)
  | prop_fails {P e1 e2 p q} : EV (.PropV p e1) (.PropV q e2) →
      QE (.prop_fails P e1 p) (.prop_fails P e2 q)
  | ext_equal {P a a' b b'} : EV a a' → EV b b' → QE (.ext_equal P a b) (.ext_equal P a' b')

/-- The equivalence of questions: the least that holds of equivalent questions. -/
def SQ (q q' : Question) : Prop := q = q' ∨ Gen QE q q'

theorem sq_equivalence : Equivalence SQ where
  refl _ := .inl rfl
  symm
    | .inl h => .inl h.symm
    | .inr h => .inr (.symm h)
  trans
    | .inl h, h' => h ▸ h'
    | .inr h, .inl h' => h' ▸ .inr h
    | .inr h, .inr h' => .inr (.trans h h')

end Inox.QEquiv
