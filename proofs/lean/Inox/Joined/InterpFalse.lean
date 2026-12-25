/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TcbOfTyped
public import Inox.Joined.TcvaInterps
public import Inox.Joined.DetTransfer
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
# Typings that determination answers `false`

A value that isn't of type-checked closures at the erased type of a type of `tcvTy` has the typing
at this type determined `false`, by an oracle whose answers are determined (`tcv_of_typed`, through
the answers that hold wherever determination doesn't say otherwise). In two programs that differ
only in their interpretations, with the same values of type-checked closures, such a typing is
determined `false` in both (`bothFalse_has_type`): these are the questions that the definitions of
questions about values that they make up, such as arguments of functions, read where these values
aren't typed.
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle}

section
variable (hO : O.Sound) (hTW : O.Answered)
include hO hTW

/-- A typing at a type of `tcvTy` of a value that isn't of type-checked closures at the erased type
is determined `false`. -/
theorem detC_false_of_not_tcva {A : Ask} {P : Program} [AdmitsCaptured A O P] {tenv : List TypeBinding}
    {vars : List Binding} {v : Value} {T : Ty}
    (hT : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase (Intended.resolveT tenv T)) = true)
    (h : ¬TCVA A P (erase (Intended.resolveT tenv T)) v) :
    O.DetC QEquiv.SQ (.has_type P (.Env tenv vars) v T) false := by
  refine Classical.byContradiction fun hn => ?_
  have ho : openAns O (.has_type P (.Env tenv vars) v T) = true := by
    simp only [openAns, decide_eq_true_eq]; exact hn
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  exact h (tcv_of_typed hO hTW v tenv T vars hT (open_type hTW ho))

/-- Values that the answers that hold wherever determination doesn't say otherwise give types of
`tcbTy` are of type-checked closures at the erased types. -/
theorem tcvla_of_open_types {A : Ask} {P : Program} [AdmitsCaptured A O P] [AdmitsBags A O P] {tenv : List TypeBinding}
    {vars : List Binding} : ∀ {vs : List Value} {Ts : List Ty},
    tcbTys (pCs P) (pSs P) (erase_all (Intended.resolveA tenv Ts)) = true →
    openAns O (.have_types P (.Env tenv vars) vs Ts) = true →
    TCVLA A P (erase_all (Intended.resolveA tenv Ts)) vs
  | vs, Ts, hT, h => by
    have h := open_types hTW h
    cases vs with
    | nil =>
      cases Ts with
      | nil => rw [Intended.resolveA]; exact .nil
      | cons => simp [Oracle.rhsWith] at h
    | cons v vs =>
      cases Ts with
      | nil => simp [Oracle.rhsWith] at h
      | cons T Ts =>
        simp only [Oracle.rhsWith, Bool.and_eq_true] at h
        rw [Intended.resolveA] at hT ⊢
        simp only [erase_all, tcbTys, Bool.and_eq_true] at hT ⊢
        refine .cons ?_ (tcvla_of_open_types hT.2 h.2)
        obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
        exact tcb_of_typed hO hTW v tenv T vars hT.1 (open_type hTW h.1)

/-- Typings of values at types of `tcbTy`, of which one isn't of type-checked closures at its
erased type, are determined `false`. -/
theorem detC_false_of_not_tcvla {A : Ask} {P : Program} [AdmitsCaptured A O P] [AdmitsBags A O P]
    {tenv : List TypeBinding} {vars : List Binding} {vs : List Value} {Ts : List Ty}
    (hT : tcbTys (pCs P) (pSs P) (erase_all (Intended.resolveA tenv Ts)) = true)
    (h : ¬TCVLA A P (erase_all (Intended.resolveA tenv Ts)) vs) :
    O.DetC QEquiv.SQ (.have_types P (.Env tenv vars) vs Ts) false := by
  refine Classical.byContradiction fun hn => ?_
  have ho : openAns O (.have_types P (.Env tenv vars) vs Ts) = true := by
    simp only [openAns, decide_eq_true_eq]; exact hn
  exact h (tcvla_of_open_types hO hTW hT ho)

/-- `tcvla_of_open_types` for the typings of the parameters of a dependent function. -/
theorem tcvla_of_open_params {A : Ask} {P : Program} [AdmitsCaptured A O P] [AdmitsBags A O P] {tenv : List TypeBinding} :
    ∀ {ps : List Param} {vars : List Binding} {vs : List Value},
    tcbTys (pCs P) (pSs P) (erase_params (Intended.resolveP tenv ps)) = true →
    openAns O (.params_have_types P (.Env tenv vars) vs ps) = true →
    TCVLA A P (erase_params (Intended.resolveP tenv ps)) vs
  | ps, vars, vs, hT, h => by
    have h := open_params hTW h
    cases ps with
    | nil =>
      cases vs with
      | nil => rw [Intended.resolveP]; exact .nil
      | cons => simp [Oracle.rhsWith] at h
    | cons p ps =>
      obtain ⟨x, T⟩ := p
      cases vs with
      | nil => simp [Oracle.rhsWith] at h
      | cons v vs =>
        simp only [Oracle.rhsWith, Bool.and_eq_true] at h
        rw [Intended.resolveP] at hT ⊢
        simp only [erase_params, tcbTys, Bool.and_eq_true] at hT ⊢
        refine .cons ?_ (tcvla_of_open_params (vars := .Binding x v :: vars) hT.2 h.2)
        obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
        exact tcb_of_typed hO hTW v tenv T vars hT.1 (open_type hTW h.1)

/-- Typings of parameters at types of `tcbTy`, of which one isn't of type-checked closures at its
erased type, are determined `false`. -/
theorem detC_false_of_not_tcvla_params {A : Ask} {P : Program} [AdmitsCaptured A O P] [AdmitsBags A O P]
    {tenv : List TypeBinding} {vars : List Binding} {vs : List Value} {ps : List Param}
    (hT : tcbTys (pCs P) (pSs P) (erase_params (Intended.resolveP tenv ps)) = true)
    (h : ¬TCVLA A P (erase_params (Intended.resolveP tenv ps)) vs) :
    O.DetC QEquiv.SQ (.params_have_types P (.Env tenv vars) vs ps) false := by
  refine Classical.byContradiction fun hn => ?_
  have ho : openAns O (.params_have_types P (.Env tenv vars) vs ps) = true := by
    simp only [openAns, decide_eq_true_eq]; exact hn
  exact h (tcvla_of_open_params hO hTW hT ho)

end

/-! ## In two programs that differ in their interpretations -/

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is is' : List Interpretation}
  {eq : FunctionEquality} {ft : FunctionTypes} {A A' : Ask}

/-- The question that a question asks of the program `P'`. -/
def Question.setProgram (P' : Program) : Question → Question
  | .has_type _ env v t => .has_type P' env v t
  | .holds _ env e => .holds P' env e
  | .invariant_holds _ f args tenv v => .invariant_holds P' f args tenv v
  | .function_has_type _ env f ts t => .function_has_type P' env f ts t
  | .pi_has_type _ env f ps t => .pi_has_type P' env f ps t
  | .function_terminates _ env f ts => .function_terminates P' env f ts
  | .pi_terminates _ env f ps => .pi_terminates P' env f ps
  | .congruent _ f => .congruent P' f
  | .sigma_has_type _ env vs ps t => .sigma_has_type P' env vs ps t
  | .have_types _ env vs ts => .have_types P' env vs ts
  | .params_have_types _ env vs ps => .params_have_types P' env vs ps
  | .all_have_type _ env vs t => .all_have_type P' env vs t
  | .bag_has_type _ env xs t => .bag_has_type P' env xs t
  | .map_has_type _ env xs t u => .map_has_type P' env xs t u
  | .assumption_holds _ env e => .assumption_holds P' env e
  | .assumption_fails _ env e => .assumption_fails P' env e
  | .prop_holds _ env e => .prop_holds P' env e
  | .prop_fails _ env e => .prop_fails P' env e
  | .fails _ env e => .fails P' env e
  | .ext_equal _ a b => .ext_equal P' a b

/-- Questions that ask the same of equivalent values ask it alike of another program. -/
theorem qe_setProgram (P' : Program) {r r' : Question} (h : QEquiv.QE r r') :
    QEquiv.QE (Question.setProgram P' r) (Question.setProgram P' r') := by
  cases h <;> simp only [Question.setProgram] <;> constructor <;> assumption

/-- The equivalence of questions is kept by asking them of another program. -/
theorem sq_setProgram (P' : Program) {r r' : Question} (h : QEquiv.SQ r r') :
    QEquiv.SQ (Question.setProgram P' r) (Question.setProgram P' r') := by
  rcases h with rfl | h
  · exact .inl rfl
  refine .inr ?_
  induction h with
  | step h => exact .step (qe_setProgram P' h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

variable (hO : O.Sound) (hTW : O.Answered)
  (hGT' : ∀ GT, GTOk (.Program fs cs ss is' eq ft) GT →
      ∃ GT', InstAgree GT GT' ∧ GTOk (.Program fs cs ss is eq ft) GT')
  (hA' : ∀ T v, A' T v → A T v)
include hO hTW hGT' hA'

/-- **Typings determined `false` in both programs.** A typing at a type of `tcvTy` of a value that
isn't of type-checked closures at the erased type, in the first of two programs that differ in
their interpretations, is determined `false` in both, where the values of type-checked closures
of the second are such values of the first. -/
theorem bothFalse_has_type [AdmitsCaptured A O (.Program fs cs ss is eq ft)]
    [AdmitsCaptured A' O (.Program fs cs ss is' eq ft)] {tenv : List TypeBinding}
    {vars : List Binding} {v : Value} {T : Ty}
    (hT : tcvTy ss (tcvSorts cs ss) (erase (Intended.resolveT tenv T)) = true)
    (h : ¬TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT tenv T)) v) :
    BothFalse O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
      (.has_type (.Program fs cs ss is eq ft) (.Env tenv vars) v T) := by
  refine ⟨detC_false_of_not_tcva hO hTW hT h, ?_⟩
  simp only [Question.setProgram]
  exact detC_false_of_not_tcva (A := A') hO hTW hT fun h' => h (tcva_interps hGT' hA' h')

/-- `bothFalse_has_type` for the typings of lists of values. -/
theorem bothFalse_have_types [AdmitsCaptured A O (.Program fs cs ss is eq ft)]
    [AdmitsCaptured A' O (.Program fs cs ss is' eq ft)] [AdmitsBags A O (.Program fs cs ss is eq ft)]
    [AdmitsBags A' O (.Program fs cs ss is' eq ft)] {tenv : List TypeBinding}
    {vars : List Binding} {vs : List Value} {Ts : List Ty}
    (hT : tcbTys cs ss (erase_all (Intended.resolveA tenv Ts)) = true)
    (h : ¬TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA tenv Ts)) vs) :
    BothFalse O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
      (.have_types (.Program fs cs ss is eq ft) (.Env tenv vars) vs Ts) := by
  refine ⟨detC_false_of_not_tcvla hO hTW hT h, ?_⟩
  simp only [Question.setProgram]
  exact detC_false_of_not_tcvla (A := A') hO hTW hT fun h' => h (tcvla_interps hGT' hA' h')

/-- `bothFalse_has_type` for the typings of parameters. -/
theorem bothFalse_params_have_types [AdmitsCaptured A O (.Program fs cs ss is eq ft)]
    [AdmitsCaptured A' O (.Program fs cs ss is' eq ft)] [AdmitsBags A O (.Program fs cs ss is eq ft)]
    [AdmitsBags A' O (.Program fs cs ss is' eq ft)] {tenv : List TypeBinding}
    {vars : List Binding} {vs : List Value} {ps : List Param}
    (hT : tcbTys cs ss (erase_params (Intended.resolveP tenv ps)) = true)
    (h : ¬TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP tenv ps)) vs) :
    BothFalse O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
      (.params_have_types (.Program fs cs ss is eq ft) (.Env tenv vars) vs ps) := by
  refine ⟨detC_false_of_not_tcvla_params hO hTW hT h, ?_⟩
  simp only [Question.setProgram]
  exact detC_false_of_not_tcvla_params (A := A') hO hTW hT fun h' => h (tcvla_interps hGT' hA' h')

end

end Inox.Joined
