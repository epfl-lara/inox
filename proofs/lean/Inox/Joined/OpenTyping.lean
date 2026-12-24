/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Runs
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Typings that aren't determined to be false

The largest answers that agree with determination, `openAns`, hold wherever determination doesn't
say otherwise. A result of a function value of a function type with any answers that agree with
determination, at arguments that aren't determined not to be of the types of the parameters, is of
the type of the results (`fn_result`, `pi_result`). A typing that isn't determined to be false is
one at the erased type (`open_erase`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered Inox.Local
set_option linter.unusedSectionVars false
variable {O : Oracle} {P : Program}

/-- The kind of a question. -/
def qtag : Question → Nat
  | .has_type .. => 0 | .holds .. => 1 | .invariant_holds .. => 2 | .function_has_type .. => 3
  | .pi_has_type .. => 4 | .function_terminates .. => 5 | .pi_terminates .. => 6
  | .sigma_has_type .. => 7 | .have_types .. => 8 | .params_have_types .. => 9
  | .all_have_type .. => 10 | .bag_has_type .. => 11 | .map_has_type .. => 12
  | .assumption_holds .. => 13 | .assumption_fails .. => 14 | .prop_holds .. => 15
  | .prop_fails .. => 16 | .fails .. => 17 | .ext_equal .. => 18
  | .congruent .. => 19

/-- Equivalent questions are of one kind. -/
theorem sq_qtag {q q' : Question} (h : QEquiv.SQ q q') : qtag q = qtag q' := by
  rcases h with rfl | h
  · rfl
  induction h with
  | step h => cases h <;> rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The answers that hold wherever determination doesn't say otherwise agree with determination. -/
theorem openAns_consistent {PW : Program} (hTW : O.TypingWF PW) : O.ConsistentC (openAns O) := by
  refine cast (congrArg O.ConsistentC (funext fun r => ?_)) hTW.consistentC_notFalse
  unfold openAns; congr

/-- Where functions of the program are total. -/
def totalFns : Program → Bool
  | .Program _ _ _ _ _ .TotalFunctions => true
  | .Program _ _ _ _ _ .PartialFunctions => false

open Classical in
/-- The answers of `qa` at assumptions, which are those that evaluation reads, and `openAns` at the
other questions. -/
noncomputable def openAt (O : Oracle) (qa : Question → Bool) (q : Question) : Bool :=
  if q.IsAsm then qa q else openAns O q

theorem openAt_consistent {PW : Program} (hTW : O.TypingWF PW) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) : O.ConsistentC (openAt O qa) := by
  have ho := openAns_consistent hTW
  refine ⟨fun q q' h => ?_, fun r γ h => ?_⟩
  · have e : q.IsAsm = q'.IsAsm := propext (sq_isAsm h)
    unfold openAt; rw [hqa.1 q q' h, ho.1 q q' h]; split <;> split <;> first | rfl | (exfalso; simp_all)
  · simp only [openAt, hqa.2 r γ h, ho.2 r γ h, ite_self]

/-- Answers like those of `openAt` but on the class of a question of a typing evaluate alike. -/
theorem openAt_agree {qa qa' : Question → Bool} {r : Question} (hr : qtag r = 0)
    (h : ∀ q', ¬QEquiv.SQ r q' → qa' q' = openAt O qa q') : AgreeGuard qa qa' :=
  ⟨fun P env p => by
      rw [h _ fun h => by have := sq_qtag h; rw [hr] at this; cases this]
      simp [openAt, Question.IsAsm],
    fun P env p => by
      rw [h _ fun h => by have := sq_qtag h; rw [hr] at this; cases this]
      simp [openAt, Question.IsAsm]⟩

theorem openAt_open {qa qa' : Question → Bool} {r q : Question} (hr : qtag r = 0)
    (h : ∀ q', ¬QEquiv.SQ r q' → qa' q' = openAt O qa q') (hq : qtag q ≠ 0) (hn : ¬q.IsAsm)
    (ho : openAns O q = true) : qa' q = true := by
  rw [h _ fun h => hq ((sq_qtag h).symm.trans hr)]
  simpa [openAt, hn] using ho

section
variable {PW : Program} (hTW : O.TypingWF PW) {env : Env} {f : Value} {As : List Ty} {U : Ty}
  {ps : List Param} {qa : Question → Bool} (hqa : O.ConsistentC qa) {n : Int} {vs : List Value}
  {r : Value}
include hTW hqa

/-- A result that a function value of a type has, with any answers that agree with determination,
at arguments that aren't determined not to be of the types of its parameters, is of the type of
its results. -/
theorem fn_result (h : O.function_has_type P env f As U = true)
    (ha : apply_with O qa P true n f vs = .Ok r)
    (hvs : openAns O (.have_types P env vs As) = true) : O.has_type P env r U = true :=
  hTW.detC (.has_type P env r U) _ <| hTW.flip (q := .function_has_type P env f As U)
    (hTW.true_detC (.function_has_type P env f As U) (by simp [Question.IsExt]) h)
    (openAt_consistent hTW hqa) fun qa' _ hag hr => by
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs n r
      rw [← apply_with_congr' (fun _ => openAt_agree rfl hag), ha] at this
      have hv := openAt_open rfl hag (by simp [qtag]) (by simp [Question.IsAsm]) hvs
      simp only [hv, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
      exact this.2

/-- `fn_result` for a dependent function type, in the environment with the arguments bound. -/
theorem pi_result {bs : List Binding} (h : O.pi_has_type P env f ps U = true)
    (hb : bind_all (param_ids ps) vs = .Ok bs) (ha : apply_with O qa P true n f vs = .Ok r)
    (hvs : openAns O (.params_have_types P env vs ps) = true) :
    O.has_type P (.Env (env_types env) (append_env bs (env_vars env))) r U = true :=
  hTW.detC (.has_type P (.Env (env_types env) (append_env bs (env_vars env))) r U) _ <|
    hTW.flip (q := .pi_has_type P env f ps U)
    (hTW.true_detC (.pi_has_type P env f ps U) (by simp [Question.IsExt]) h)
    (openAt_consistent hTW hqa) fun qa' _ hag hr => by
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs n r bs
      rw [← apply_with_congr' (fun _ => openAt_agree rfl hag), ha] at this
      have hv := openAt_open rfl hag (by simp [qtag]) (by simp [Question.IsAsm]) hvs
      simp only [hb, hv, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.and_eq_true] at this
      exact this.2

/-- A result of a function value at arguments that aren't determined not to be of the erased types
of its parameters is of the erased type of its results. -/
theorem fn_result_erased (hO : O.Sound) {E : List Binding}
    (h : O.function_has_type P (.Env [] E) f As U = true)
    (ha : apply_with O qa P true n f vs = .Ok r)
    (hvs : openAns O (.have_types P (.Env [] E) vs (erase_all As)) = true) :
    O.has_type P (.Env [] E) r (erase U) = true :=
  hTW.detC (.has_type P (.Env [] E) r (erase U)) _ <|
    hTW.flip (q := .function_has_type P (.Env [] E) f As U)
    (hTW.true_detC (.function_has_type P (.Env [] E) f As U) (by simp [Question.IsExt]) h)
    (openAt_consistent hTW hqa) fun qa' _ hag hr => by
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs n r
      simp only [env_types, env_vars, resolve_all_empty hO, resolve_empty hO] at this
      rw [← apply_with_congr' (fun _ => openAt_agree rfl hag), ha] at this
      have hv := openAt_open rfl hag (by simp [qtag]) (by simp [Question.IsAsm]) hvs
      simp only [hv, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
      exact this.1

/-- `fn_result_erased` for a dependent function type. -/
theorem pi_result_erased (hO : O.Sound) {E bs : List Binding}
    (h : O.pi_has_type P (.Env [] E) f ps U = true)
    (hb : bind_all (param_ids ps) vs = .Ok bs) (ha : apply_with O qa P true n f vs = .Ok r)
    (hvs : openAns O (.have_types P (.Env [] E) vs (erase_params ps)) = true) :
    O.has_type P (.Env [] E) r (erase U) = true :=
  hTW.detC (.has_type P (.Env [] E) r (erase U)) _ <|
    hTW.flip (q := .pi_has_type P (.Env [] E) f ps U)
    (hTW.true_detC (.pi_has_type P (.Env [] E) f ps U) (by simp [Question.IsExt]) h)
    (openAt_consistent hTW hqa) fun qa' _ hag hr => by
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs n r bs
      simp only [env_types, env_vars, resolve_params_empty hO, resolve_empty hO] at this
      rw [← apply_with_congr' (fun _ => openAt_agree rfl hag), ha] at this
      have hv := openAt_open rfl hag (by simp [qtag]) (by simp [Question.IsAsm]) hvs
      simp only [hb, hv, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.and_eq_true] at this
      exact this.1

/-- Where functions are total, a function value that terminates on the arguments of `As` has a
result with any answers that agree with determination, at arguments that aren't determined not to
be of `As`. -/
theorem fn_terminates_open (hP : totalFns P = true)
    (h : O.function_terminates P env f As = true)
    (hvs : openAns O (.have_types P env vs As) = true) :
    ∃ n r, apply_with O qa P true n f vs = .Ok r := by
  have he := (hTW.true_detC (.function_terminates P env f As) (by simp [Question.IsExt]) h).rhs
    (openAt_consistent hTW hqa)
  obtain ⟨_, _, _, _, _, ft⟩ := P
  cases ft with
  | PartialFunctions => cases hP
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at he
    rcases he vs with h1 | ⟨n, r, h1⟩
    · simp only [openAt, Question.IsAsm, ite_false, hvs, Bool.true_eq_false] at h1
    · refine ⟨n, r, ?_⟩
      rw [apply_with_congr' (qa' := openAt O qa) fun _ =>
        ⟨fun _ _ _ => by simp [openAt, Question.IsAsm], fun _ _ _ => by
          simp [openAt, Question.IsAsm]⟩]
      exact h1

/-- `fn_terminates_open` for a dependent function type. -/
theorem pi_terminates_open (hP : totalFns P = true)
    (h : O.pi_terminates P env f ps = true)
    (hvs : openAns O (.params_have_types P env vs ps) = true) :
    ∃ n r, apply_with O qa P true n f vs = .Ok r := by
  have he := (hTW.true_detC (.pi_terminates P env f ps) (by simp [Question.IsExt]) h).rhs
    (openAt_consistent hTW hqa)
  obtain ⟨_, _, _, _, _, ft⟩ := P
  cases ft with
  | PartialFunctions => cases hP
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at he
    rcases he vs with h1 | ⟨n, r, h1⟩
    · simp only [openAt, Question.IsAsm, ite_false, hvs, Bool.true_eq_false] at h1
    · refine ⟨n, r, ?_⟩
      rw [apply_with_congr' (qa' := openAt O qa) fun _ =>
        ⟨fun _ _ _ => by simp [openAt, Question.IsAsm], fun _ _ _ => by
          simp [openAt, Question.IsAsm]⟩]
      exact h1

end
/-! ## Typings that aren't determined to be false -/

section Open
variable {P : Program} (hTW : O.TypingWF P)
include hTW

/-- A question is open where its definition holds with some answers that agree with
determination. -/
theorem open_iff {q : Question} :
    openAns O q = true ↔ ∃ qa, O.ConsistentC qa ∧ O.rhsWith qa q = true := by
  simp only [openAns, decide_eq_true_eq]
  constructor
  · intro h
    refine Classical.byContradiction fun hn => h (hTW.step fun qa hqa => ?_)
    cases hr : O.rhsWith qa q
    · rfl
    · exact (hn ⟨qa, hqa, hr⟩).elim
  · rintro ⟨qa, hqa, hr⟩ hd
    rw [hd.rhs hqa] at hr; cases hr

theorem open_of_rhs {q : Question} (h : O.rhsWith (openAns O) q = true) : openAns O q = true :=
  (open_iff hTW).2 ⟨_, openAns_consistent hTW, h⟩

theorem open_holds {Q : Program} {env : Env} {p : Expr}
    (h : openAns O (.holds Q env p) = true) :
    O.rhsWith (openAns O) (.holds Q env p) = true :=
  openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_holds_mono (fun r _ => hm r) h) h

/-- A list that isn't as long as the list of types isn't of the types. -/
theorem have_types_length {env : Env} : ∀ {vs : List Value} {Ts : List Ty},
    vs.length ≠ Ts.length → O.DetC QEquiv.SQ (.have_types P env vs Ts) false
  | [], [], h => (h rfl).elim
  | [], _ :: _, _ | _ :: _, [], _ => hTW.step fun _ _ => by simp only [Oracle.rhsWith]
  | v :: vs, T :: Ts, h => hTW.step fun qa hqa => by
    have := have_types_length (env := env) (vs := vs) (Ts := Ts) fun e => h (by simp [e])
    simp only [Oracle.rhsWith, hqa.2 _ _ this, Bool.and_false]

end Open

/-! ### Values of open typings are of the erased types -/

mutual
/-- The types whose open typings are open typings of the erased type: where functions are total, a
function value that terminates on the arguments of refined types needn't on the other ones, so
the parameters of function types are without refinements there. -/
def domOk (total : Bool) : Ty → Prop
  | .RefinementType _ B _ => domOk total B
  | .TupleType Ts => domOks total Ts
  | .FunctionType As _ => total = true → erase_all As = As
  | .PiType _ _ => total = false
  | .SigmaType ps U => domOkP total ps ∧ domOk total U
  | T => erase T = T
/-- `domOk` of each type. -/
def domOks (total : Bool) : List Ty → Prop
  | [] => True
  | T :: Ts => domOk total T ∧ domOks total Ts
/-- `domOk` of the type of each parameter. -/
def domOkP (total : Bool) : List Param → Prop
  | [] => True
  | .Param _ T :: ps => domOk total T ∧ domOkP total ps
end

/-- Typings at an erased type don't read the variables of the environment. -/
theorem sq_erased {T : Ty} (h : erase T = T) (E1 E2 : List Binding) (v : Value) :
    QEquiv.SQ (.has_type P (.Env [] E1) v T) (.has_type P (.Env [] E2) v T) :=
  sq_has_type_agree fun z hz => by rw [← h, fv_erase] at hz; cases hz

/-- The definition of the typing of a function value at a function type. -/
theorem rhs_fn (hO : O.Sound) {P : Program} (qa : Question → Bool) {E : List Binding} {v : Value}
    {As : List Ty} {U : Ty} :
    O.rhsWith qa (.has_type P (.Env [] E) v (.FunctionType As U)) = true ↔
      ∃ ps b cenv, v = .ClosureV ps b cenv ∧
        erase_all (O.resolve_all (env_types cenv) (param_types ps)) = erase_all As ∧
        qa (.function_has_type P (.Env [] E) v As U) = true ∧
        qa (.function_terminates P (.Env [] E) v As) = true ∧ qa (.congruent P v) = true ∧
        admitted O P (.FunctionType As U) v = true := by
  cases v with
  | ClosureV ps b cenv =>
    simp only [Oracle.rhsWith, Bool.and_eq_true, env_types, resolve_empty hO]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, hc⟩, h4⟩
      exact ⟨_, _, _, rfl, (@of_decide_eq_true _ (_) h1).trans (by simp only [resolve_all_empty hO]), h2, h3, hc, h4⟩
    · rintro ⟨_, _, _, e, h1, h2, h3, hc, h4⟩
      cases e
      exact ⟨⟨@decide_eq_true _ (_) (h1.trans (by simp only [resolve_all_empty hO])), h2⟩, ⟨h3, hc⟩, h4⟩
  | _ => simp [Oracle.rhsWith]

/-- The definition of the typing of a function value at a dependent function type. -/
theorem rhs_pi (hO : O.Sound) {P : Program} (qa : Question → Bool) {E : List Binding} {v : Value}
    {qs : List Param} {U : Ty} :
    O.rhsWith qa (.has_type P (.Env [] E) v (.PiType qs U)) = true ↔
      ∃ ps b cenv, v = .ClosureV ps b cenv ∧
        erase_all (O.resolve_all (env_types cenv) (param_types ps)) = erase_params qs ∧
        qa (.pi_has_type P (.Env [] E) v qs U) = true ∧
        qa (.pi_terminates P (.Env [] E) v qs) = true ∧ qa (.congruent P v) = true ∧
        admitted O P (.PiType qs U) v = true := by
  cases v with
  | ClosureV ps b cenv =>
    simp only [Oracle.rhsWith, Bool.and_eq_true, env_types, resolve_empty hO]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, hc⟩, h4⟩
      exact ⟨_, _, _, rfl, (@of_decide_eq_true _ (_) h1).trans (by simp only [resolve_params_empty hO]), h2, h3, hc, h4⟩
    · rintro ⟨_, _, _, e, h1, h2, h3, hc, h4⟩
      cases e
      exact ⟨⟨@decide_eq_true _ (_) (h1.trans (by simp only [resolve_params_empty hO])), h2⟩, ⟨h3, hc⟩, h4⟩
  | _ => simp [Oracle.rhsWith]

section OpenErase
variable {P : Program} (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- Open typings at an erased type don't depend on the environment. -/
theorem open_erased_env {T : Ty} (h : erase T = T) (E1 E2 : List Binding) {v : Value}
    (ho : openAns O (.has_type P (.Env [] E1) v T) = true) :
    openAns O (.has_type P (.Env [] E2) v T) = true := by
  rw [← (openAns_consistent hTW).1 _ _ (sq_erased h E1 E2 v)]; exact ho

mutual
/-- An open typing at a type is an open typing at the erased type. -/
theorem open_erase : ∀ (T : Ty), domOk (totalFns P) T → ∀ {E E' : List Binding} {v : Value},
    openAns O (.has_type P (.Env [] E) v T) = true →
      openAns O (.has_type P (.Env [] E') v (erase T)) = true
  | .RefinementType x B p, hT, E, E', v, h => by
    simp only [domOk] at hT
    have h := open_type hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    simp only [erase]
    exact open_erase B hT h.1
  | .TupleType Ts, hT, E, E', v, h => by
    simp only [domOk] at hT
    have h := open_type hTW h
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [erase]
    exact open_of_rhs hTW (by simp only [Oracle.rhsWith]; exact open_erases Ts hT h)
  | .FunctionType As U, hT, E, E', v, h => by
    simp only [domOk] at hT
    obtain ⟨qs, b, cenv, rfl, hq, hf, ht, ha⟩ := (rhs_fn hO _).1 (open_type hTW h)
    refine open_erased_env hO hTW (erase_erase _) E E' (open_of_rhs hTW ?_)
    simp only [erase]
    refine (rhs_fn hO _).2 ⟨qs, b, cenv, rfl, by rw [hq, erase_all_erase_all], ?_, ?_, ?_⟩
    · obtain ⟨qa, hqa, hr⟩ := (open_iff hTW).1 hf
      refine (open_iff hTW).2 ⟨qa, hqa, ?_⟩
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr ⊢
      intro vs n r
      simp only [env_types, env_vars, resolve_all_empty hO, resolve_empty hO, erase_all_erase_all, erase_erase] at hr ⊢
      have := hr vs n r
      simp only [Bool.or_eq_true, Bool.and_eq_true] at this ⊢
      exact this.imp_right fun h => ⟨h.1, h.1⟩
    · cases hP : totalFns P with
      | true => rw [hT hP]; exact ht
      | false =>
        refine open_of_rhs hTW ?_
        obtain ⟨_, _, _, _, _, ft⟩ := P
        cases ft with
        | TotalFunctions => cases hP
        | PartialFunctions => simp only [Oracle.rhsWith]
    · rw [admitted_erase (show erase (.FunctionType (erase_all As) (erase U)) =
        erase (.FunctionType As U) by simp only [erase, erase_all_erase_all, erase_erase])]
      exact ha
  | .PiType ps U, hT, E, E', v, h => by
    simp only [domOk] at hT
    obtain ⟨qs, b, cenv, rfl, hq, hf, ht, ha⟩ := (rhs_pi hO _).1 (open_type hTW h)
    refine open_erased_env hO hTW (erase_erase _) E E' (open_of_rhs hTW ?_)
    simp only [erase]
    refine (rhs_fn hO _).2 ⟨qs, b, cenv, rfl, by rw [hq, erase_all_erase_params], ?_, ?_, ?_⟩
    · obtain ⟨qa, hqa, hr⟩ := (open_iff hTW).1 hf
      refine (open_iff hTW).2 ⟨qa, hqa, ?_⟩
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr ⊢
      intro vs n r
      simp only [env_types, env_vars, resolve_all_empty hO, resolve_params_empty hO, resolve_empty hO, erase_all_erase_params, erase_erase] at hr ⊢
      by_cases hl : vs.length = (erase_params ps).length
      · obtain ⟨bs, hbs⟩ := Inox.Typing.bind_all_of_length (param_ids ps) vs
          (hl.trans (by simp [Inox.QEquiv.erase_params_eq_all, erase_all_len, param_types_len,
            Inox.Typing.param_ids_length']))
        have := hr vs n r bs
        simp only [hbs, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at this ⊢
        exact this.imp_right fun h => ⟨h.1, h.1⟩
      · simp only [hqa.2 _ _ (have_types_length hTW hl), Bool.not_false, Bool.true_or,
          Bool.and_self, Bool.or_true]
    · refine open_of_rhs hTW ?_
      obtain ⟨_, _, _, _, _, ft⟩ := P
      cases ft with
      | TotalFunctions => cases hT
      | PartialFunctions => simp only [Oracle.rhsWith]
    · rw [admitted_erase (show erase (.FunctionType (erase_params ps) (erase U)) =
        erase (.PiType ps U) by simp only [erase, erase_all_erase_params, erase_erase])]
      exact ha
  | .SigmaType ps U, hT, E, E', v, h => by
    simp only [domOk] at hT
    have h := open_type hTW h
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [erase]
    exact open_of_rhs hTW (by
      simp only [Oracle.rhsWith]; exact open_eraseS ps U hT.1 (fun _ _ _ => open_erase U hT.2) h)
  | .IntegerType, hT, E, E', v, h | .BooleanType, hT, E, E', v, h
  | .UnitType, hT, E, E', v, h | .CharType, hT, E, E', v, h
  | .RealType, hT, E, E', v, h | .StringType, hT, E, E', v, h
  | .BVType _ _, hT, E, E', v, h | .FPType _ _, hT, E, E', v, h
  | .RoundingModeType, hT, E, E', v, h | .TypeParameter _, hT, E, E', v, h
  | .SetType _, hT, E, E', v, h | .BagType _, hT, E, E', v, h
  | .MapType _ _, hT, E, E', v, h | .ADTType _ _, hT, E, E', v, h
  | .PropType, hT, E, E', v, h => by
    simp only [domOk] at hT
    rw [hT]
    exact open_erased_env hO hTW hT E E' h
/-- `open_erase` position by position. -/
theorem open_erases : ∀ (Ts : List Ty), domOks (totalFns P) Ts → ∀ {E E' : List Binding}
    {vs : List Value}, openAns O (.have_types P (.Env [] E) vs Ts) = true →
      openAns O (.have_types P (.Env [] E') vs (erase_all Ts)) = true
  | [], _, E, E', vs, h => by
    have h := open_types hTW h
    refine open_of_rhs hTW ?_
    cases vs <;> simp only [erase_all, Oracle.rhsWith] at h ⊢; exact h
  | T :: Ts, hT, E, E', vs, h => by
    simp only [domOks] at hT
    have h := open_types hTW h
    refine open_of_rhs hTW ?_
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [erase_all, Oracle.rhsWith, Bool.and_eq_true] at h ⊢
      exact ⟨open_erase T hT.1 h.1, open_erases Ts hT.2 h.2⟩
/-- `open_erase` of the components of a dependent tuple. -/
theorem open_eraseS : ∀ (ps : List Param) (U : Ty), domOkP (totalFns P) ps →
    (∀ E E' v, openAns O (.has_type P (.Env [] E) v U) = true →
      openAns O (.has_type P (.Env [] E') v (erase U)) = true) →
    ∀ {E E' : List Binding} {vs : List Value},
    openAns O (.sigma_has_type P (.Env [] E) vs ps U) = true →
      openAns O (.have_types P (.Env [] E') vs (append_types (erase_params ps) [erase U])) = true
  | [], U, _, hU, E, E', vs, h => by
    have h := open_sigma hTW h
    refine open_of_rhs hTW ?_
    rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;>
      simp only [erase_params, append_types, Oracle.rhsWith, Bool.false_eq_true,
        Bool.and_eq_true] at h ⊢
    exact ⟨hU _ _ _ h, open_of_rhs hTW (by simp only [Oracle.rhsWith])⟩
  | .Param x T :: ps, U, hT, hU, E, E', vs, h => by
    simp only [domOkP] at hT
    have h := open_sigma hTW h
    refine open_of_rhs hTW ?_
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [erase_params, append_types, Oracle.rhsWith, Bool.and_eq_true, env_bind] at h ⊢
      exact ⟨open_erase T hT.1 h.1, open_eraseS ps U hT.2 hU h.2⟩
end

/-- `open_erase` of the arguments of a dependent function. -/
theorem open_eraseP : ∀ (ps : List Param), domOkP (totalFns P) ps →
    ∀ {E E' : List Binding} {vs : List Value},
    openAns O (.params_have_types P (.Env [] E) vs ps) = true →
      openAns O (.have_types P (.Env [] E') vs (erase_params ps)) = true
  | [], _, E, E', vs, h => by
    have h := open_params hTW h
    refine open_of_rhs hTW ?_
    cases vs <;> simp only [erase_params, Oracle.rhsWith] at h ⊢; exact h
  | .Param x T :: ps, hT, E, E', vs, h => by
    simp only [domOkP] at hT
    have h := open_params hTW h
    refine open_of_rhs hTW ?_
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [erase_params, Oracle.rhsWith, Bool.and_eq_true, env_bind] at h ⊢
      exact ⟨open_erase hO hTW T hT.1 h.1, open_eraseP ps hT.2 h.2⟩

/-- Open typings of lists at erased types don't depend on the environment. -/
theorem opens_erased_env : ∀ {Ts : List Ty}, erase_all Ts = Ts → ∀ (E1 E2 : List Binding)
    {vs : List Value}, openAns O (.have_types P (.Env [] E1) vs Ts) = true →
      openAns O (.have_types P (.Env [] E2) vs Ts) = true
  | [], _, _, _, vs, h => by
    have h := open_types hTW h
    refine open_of_rhs hTW ?_
    cases vs <;> simp only [Oracle.rhsWith] at h ⊢; exact h
  | T :: Ts, hT, E1, E2, vs, h => by
    simp only [erase_all, List.cons.injEq] at hT
    have h := open_types hTW h
    refine open_of_rhs hTW ?_
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h ⊢
      exact ⟨open_erased_env hO hTW hT.1 E1 E2 h.1, opens_erased_env hT.2 E1 E2 h.2⟩

/-- Arguments of the types of parameters without refinements are arguments for the parameters. -/
theorem open_params_erased : ∀ {ps : List Param}, erase_all (param_types ps) = param_types ps →
    ∀ (E1 E2 : List Binding) {vs : List Value},
      openAns O (.have_types P (.Env [] E1) vs (param_types ps)) = true →
        openAns O (.params_have_types P (.Env [] E2) vs ps) = true
  | [], _, _, _, vs, h => by
    have h := open_types hTW h
    refine open_of_rhs hTW ?_
    cases vs <;> simp only [param_types, Oracle.rhsWith] at h ⊢; exact h
  | .Param x T :: ps, hT, E1, E2, vs, h => by
    simp only [param_types, erase_all, List.cons.injEq] at hT
    have h := open_types hTW h
    refine open_of_rhs hTW ?_
    cases vs with
    | nil => simp only [param_types, Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [param_types, Oracle.rhsWith, Bool.and_eq_true, env_bind] at h ⊢
      exact ⟨open_erased_env hO hTW hT.1 E1 E2 h.1, open_params_erased hT.2 E1 _ h.2⟩

end OpenErase

end Inox.Joined
