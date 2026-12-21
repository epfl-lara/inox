/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FnArgs
import Inox.Joined.ClosedEnv
import Inox.QEquiv
import Inox.Joined.WitFns
import Inox.Joined.LamRen

/-!
# Function values at erased types

A closure that Inox gives a type of function values is of its erasure as well, in every
environment without types: the typing of function values reads, beside the types of the
applications at the type, their types at the erased type (`function-has-type`), the functions of
the input are partial, and the erasure of a type mentions no variable.
-/

namespace Inox.Joined

variable [Inox.Bridge.FunTyping]

open Inox.Semantics
open Inox.Simplified (OfTy)

omit [Bridge.FunTyping] in
/-- Typings at an erased type are equivalent questions in all environments of the same types. -/
theorem sq_has_type_erase {P : Program} {T : Ty} {E E' : List Binding} {v : Value} :
    QEquiv.SQ (.has_type P (.Env [] E) v (erase T)) (.has_type P (.Env [] E') v (erase T)) := by
  refine .inr (.step (.has_type (Equivalent.eqv_refl v)
    ⟨[], [], E, E', [], rfl, rfl, [], Inox.QEquiv.closedN_erase T [], ?_⟩))
  intro x y qs h hm
  simp only [pair_var, Option.some.injEq] at h
  subst h
  exact absurd (hm (.IdPair x y) List.mem_cons_self) (by simp)

omit [Bridge.FunTyping] in
/-- A value of an erased type in an environment is of it in any environment of the same types. -/
theorem has_type_erase_env {O : Oracle} {P' : Program} (hT : O.TypingWF P') {P : Program}
    {T : Ty} {E E' : List Binding} {v : Value}
    (h : O.has_type P (.Env [] E) v (erase T) = true) :
    O.has_type P (.Env [] E') v (erase T) = true := by
  have := hT.respecting _ _ (sq_has_type_erase (P := P) (T := T) (E := E) (E' := E')
    (v := v))
  simp only [Oracle.answer] at this
  rw [← this]; exact h

omit [Bridge.FunTyping] in
/-- A closure that Inox gives a type of function values, in an environment without types, is of
its erasure. -/
theorem has_type_erase_fun {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {As : List Ty} {W : Ty} {v : Value}
    (hAs : R.total = true → erase_all As = As)
    (h : O.has_type R.program (.Env [] vars) v (.FunctionType As W) = true) :
    O.has_type R.program (.Env [] vars) v (erase (.FunctionType As W)) = true := by
  have h0 := h
  (rw [(hTW.so hO).has_type] at h <;> try twf)
  cases v with
  | ClosureV ps b e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hps, hf⟩, hterm, hadm⟩ := h
    have hd : O.DetC QEquiv.SQ (.function_has_type R.program (.Env [] vars) (.ClosureV ps b e) As W)
        true := hTW.det hO hf
    have hf' : O.DetC QEquiv.SQ (.function_has_type R.program (.Env [] vars) (.ClosureV ps b e)
        (erase_all As) (erase W)) true := by
      refine hTW.step fun qa hqa => ?_
      have hr := hd.rhs hqa
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr ⊢
      intro vs fuel r
      have := hr vs fuel r
      simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO,
        Inox.Bridge.resolve_empty hO] at this ⊢
      rw [erase_all_erase_all, erase_erase]
      by_cases ha : apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r
      · simp only [ha, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this ⊢
        exact ⟨this.1, this.2.1, this.2.1⟩
      · simp [ha]
    have hadm' : admitted O R.program (O.resolve [] (erase (.FunctionType As W)))
        (.ClosureV ps b e) = true := by
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_empty hO] at hadm
      rw [Inox.Bridge.resolve_empty hO, admitted_erase (erase_erase _)]
      exact hadm
    simp only [erase] at hadm' ⊢
    exact hTW.up_has_type hO fun qa hqa => by
      simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, hqa _ (hTW.detC _ _ hf')⟩, ?_, by
          simpa only [env_types] using hadm'⟩
      swap
      · cases ht : R.total
        · exact hqa _ (Inox.Typing.function_terminates_of_partial hO
            (by simp [InputRead.program, Inox.Typing.PartialFns, ht]))
        · rw [hAs ht]; exact hqa _ hterm
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_all_empty hO] at hps
      rw [hps]
      simp only [env_types, Inox.Bridge.resolve_all_empty hO, erase_all_erase_all]
  | _ => simp at h

omit [Bridge.FunTyping] in
theorem resolve_all_length {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) :
    ∀ Ts : List Ty, (O.resolve_all tys Ts).length = Ts.length
  | [] => by rw [hO.resolve_all]
  | T :: Ts => by
    rw [hO.resolve_all]; simp only [List.length_cons, resolve_all_length hO tys Ts]

omit [Bridge.FunTyping] in
/-- The arguments of a closure that has a value are as many as its parameters. -/
theorem apply_with_length {O : Oracle} {qa : Question → Bool} {P : Program} {fuel : Int}
    {ps : List Param} {b : Expr} {e : Env} {vs : List Value} {r : Value}
    (ha : apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r) :
    vs.length = ps.length := by
  rw [Inox.QEquiv.apply_with_eq] at ha
  obtain ⟨tys, vars⟩ := e
  unfold apply at ha
  split at ha
  · cases ha
  · cases hb : bind_all (param_ids ps) vs with
    | Ok bs => rw [bind_all_length hb, Inox.Simplified.param_ids_length]
    | _ => simp [hb] at ha

omit [Bridge.FunTyping] in
theorem erase_all_intOrBool : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) →
    erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    have h1 := h T List.mem_cons_self
    simp only [erase_all, erase_all_intOrBool fun U hU => h U (List.mem_cons_of_mem _ hU)]
    cases T <;> simp_all [intOrBool, erase]

/-- A closure that terminates on the arguments of the types of the parameters of a dependent type
of function values of integers and Booleans terminates on the arguments of their types. -/
theorem fterm_of_pterm {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {env : Env} {f : Value} {qs : List Param} (hq : ∀ T ∈ param_types qs, intOrBool T = true)
    (h : O.pi_terminates P env f qs = true) :
    O.function_terminates P env f (param_types qs) = true := by
  have hd : O.DetC QEquiv.SQ (.pi_terminates P env f qs) true := hTW.det hO h
  refine hTW.detC (.function_terminates P env f (param_types qs)) true
    (hTW.step fun qa hqa => ?_)
  have hr := hd.rhs hqa
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  cases ft with
  | PartialFunctions => rfl
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hr ⊢
    intro vs
    rcases hr vs with h1 | h1
    · left
      obtain ⟨β, hβ⟩ := det_have_types_ib_any (O := O)
        (P := .Program fns cs ss is eqs .TotalFunctions) (env := env) vs hq
      rw [hqa.2 _ _ (hTW.detC_of_det hβ)]
      cases β
      · rfl
      · have hc : O.have_types (.Program fns cs ss is eqs .TotalFunctions) env vs
            (param_types qs) = true := hO.det hβ
        have hof := ofTys_of_have_types (cs := cs) (ss := ss) hO hTW
          (fun T hT => by have := hq T hT; cases T <;> simp_all [baseTy, intOrBool])
          (by rw [erase_all_intOrBool hq]; exact hc)
        rw [hqa.2 _ _ (hTW.detC_of_det (det_params_have_types_intOrBool hof hq))] at h1
        cases h1
    · exact .inr h1

/-- A closure that Inox gives a dependent type of function values, in an environment without
types, is of its erasure. -/
theorem has_type_erase_pi {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {qs : List Param} {W : Ty} {v : Value}
    (hP : R.total = true → ∀ A ∈ param_types qs, intOrBool A = true)
    (h : O.has_type R.program (.Env [] vars) v (.PiType qs W) = true) :
    O.has_type R.program (.Env [] vars) v (erase (.PiType qs W)) = true := by
  (rw [(hTW.so hO).has_type] at h <;> try twf)
  cases v with
  | ClosureV ps b e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hps, hf⟩, hterm, hadm⟩ := h
    rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_params_empty hO] at hps
    have hl : ps.length = qs.length := by
      have := congrArg List.length hps
      rwa [erase_all_length, resolve_all_length hO, param_types_len, erase_params_types,
        erase_all_length, param_types_len] at this
    have hd : O.DetC QEquiv.SQ (.pi_has_type R.program (.Env [] vars) (.ClosureV ps b e) qs W)
        true := hTW.det hO hf
    have hf' : O.DetC QEquiv.SQ (.function_has_type R.program (.Env [] vars) (.ClosureV ps b e)
        (erase_params qs) (erase W)) true := by
      refine hTW.step fun qa hqa => ?_
      have hr := hd.rhs hqa
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr ⊢
      intro vs fuel r
      by_cases ha : apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r
      · obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) vs (by
          rw [apply_with_length ha, hl, Inox.Simplified.param_ids_length])
        have := hr vs fuel r bs
        simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO,
          Inox.Bridge.resolve_params_empty hO, Inox.Bridge.resolve_empty hO] at this ⊢
        rw [erase_params_types, erase_all_erase_all, erase_erase]
        rw [erase_params_types] at this
        simp only [ha, hbs, and_self, decide_true, Bool.and_true, Bool.not_true,
          Bool.false_or, Bool.and_eq_true] at this ⊢
        exact ⟨this.1, this.2.1⟩
      · simp [ha]
    have hadm' : admitted O R.program (O.resolve [] (erase (.PiType qs W)))
        (.ClosureV ps b e) = true := by
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_empty hO] at hadm
      rw [Inox.Bridge.resolve_empty hO, admitted_erase (erase_erase _)]
      exact hadm
    simp only [erase] at hadm' ⊢
    exact hTW.up_has_type hO fun qa hqa => by
      simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, hqa _ (hTW.detC _ _ hf')⟩,
        hqa _ ?_, by
          simpa only [env_types] using hadm'⟩
      swap
      · cases ht : R.total
        · exact Inox.Typing.function_terminates_of_partial hO
            (by simp [InputRead.program, Inox.Typing.PartialFns, ht])
        · rw [erase_params_types, erase_all_intOrBool (hP ht)]
          exact fterm_of_pterm hO hTW (hP ht) hterm
      rw [hps]
      simp only [env_types, Inox.Bridge.resolve_all_empty hO, erase_params_types,
        erase_all_erase_all]
  | _ => simp at h

/-- A closure that Inox gives a type of function values, dependent or not, in an environment
without types, is of its erasure in every environment without types. -/
theorem has_type_erase_fn {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {T : Ty} {v : Value}
    (hT : (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W)
    (hTot : R.total = true → (∃ As W, T = .FunctionType As W ∧ erase_all As = As) ∨
      ∃ qs W, T = .PiType qs W ∧ ∀ A ∈ param_types qs, intOrBool A = true)
    (h : O.has_type R.program (.Env [] vars) v T = true) (E : List Binding) :
    O.has_type R.program (.Env [] E) v (erase T) = true := by
  rcases hT with ⟨As, W, rfl⟩ | ⟨qs, W, rfl⟩
  · refine has_type_erase_env hTW (has_type_erase_fun hO hTW (fun ht => ?_) h)
    rcases hTot ht with ⟨As', W', he, hAs⟩ | ⟨_, _, he, _⟩
    · cases he; exact hAs
    · cases he
  · refine has_type_erase_env hTW (has_type_erase_pi hO hTW (fun ht => ?_) h)
    rcases hTot ht with ⟨_, _, he, _⟩ | ⟨qs', W', he, hq⟩
    · cases he
    · cases he; exact hq

omit [Bridge.FunTyping] in
theorem fnShape_baseTy : ∀ {T : Ty}, isFnTy T = true →
    (∃ As W, baseTy T = .FunctionType As W) ∨ ∃ qs W, baseTy T = .PiType qs W
  | .FunctionType _ _, _ => .inl ⟨_, _, rfl⟩
  | .PiType _ _, _ => .inr ⟨_, _, rfl⟩
  | .RefinementType _ B _, h => by
    simp only [isFnTy] at h
    simp only [baseTy]
    exact fnShape_baseTy h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .ADTType _ _, h | .PropType, h | .SigmaType _ _, h => by simp [isFnTy] at h

/-- A function value that Inox gives a type of function values, possibly refined, in an
environment without types, is of its erasure in every environment without types. -/
theorem has_type_erase_isFn {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {T : Ty} {v : Value}
    (hT : isFnTy T = true) (hTot : R.total = true → totalFnTy T = true)
    (h : O.has_type R.program (.Env [] vars) v T = true)
    (E : List Binding) : O.has_type R.program (.Env [] E) v (erase T) = true := by
  rw [erase_baseTy T]
  exact has_type_erase_fn hO hTW (fnShape_baseTy hT) (fun ht => totalFnTy_spec (hTot ht))
    (has_type_base hO hTW T h) E

omit [Bridge.FunTyping] in
theorem isFnTy_plainTy (T : Ty) : isFnTy (plainTy T) = isFnTy T := by
  cases T <;> rfl

omit [Bridge.FunTyping] in
theorem totalFn_of_check {b f t : Bool} (h : (!b || !f || t) = true) (hf : f = true) :
    b = true → t = true := by
  intro hb; subst hb; subst hf; simpa using h

/-- The function values of the variables of the input, of their types as Inox types them, are
of the erasure of the types of `vars`, in every environment without types. -/
theorem erased_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : R.funTysOk = true) {E0 : Ty → List Binding} :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] (E0 T)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (E0 T)) v T = true ∧ isFnTy T = true)) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => isFnTy T = true →
      ∀ E, O.has_type R.program (Env.Env [] E) v (erase T) = true) vs (ps.map Prod.snd)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (erased_vars hO hTW hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hR).1).1 (x, T)
      (hm (x, T) (by simp))
    change (OfTy R.ctors R.sorts (R.tyOf x T) v ∧
      O.has_type R.program (Env.Env [] (E0 (R.tyOf x T))) v (R.tyOf x T) = true ∧
        isFnTy (R.tyOf x T) = false) ∨
      (O.has_type R.program (Env.Env [] (E0 (R.tyOf x T))) v (R.tyOf x T) = true ∧
        isFnTy (R.tyOf x T) = true) at h
    have hx3 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hR).2 (x, T)
      (hm (x, T) (by simp)))).2
    change isFnTy T = true → ∀ E, O.has_type R.program (Env.Env [] E) v (erase T) = true
    intro hfT E
    unfold InputRead.tyOf at h hx3
    cases hl : R.funTys.lookup x with
    | none =>
      rw [hl, Option.getD_none] at h hx3
      rcases h with h | h
      · rw [h.2.2] at hfT; cases hfT
      · exact has_type_erase_isFn hO hTW hfT (totalFn_of_check hx3 hfT) h.1 E
    | some T' =>
      rw [hl, Option.getD_some] at h hx3
      simp only [hl] at hx
      have he := Inox.Lowered.tyEq_eq _ _ _ hx
      subst he
      have hfT' : isFnTy T' = true := by rwa [isFnTy_plainTy] at hfT
      rw [erase_plainTy]
      rcases h with h | h
      · rw [h.2.2] at hfT'; cases hfT'
      · exact has_type_erase_isFn hO hTW hfT' (totalFn_of_check hx3 hfT') h.1 E

omit [Bridge.FunTyping] in
theorem isFnTy_of_funPlain {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : FunPlain O R T v) : isFnTy T = true := by
  cases T <;> simp_all [FunPlain, isFnTy]

omit [Bridge.FunTyping] in
/-- `typed_vars`, with the function values of the erasure of their types in every environment
without types. -/
theorem typed_vars_erased {O : Oracle} {R : InputRead} :
    ∀ {vs : List Value} {Ts : List Ty},
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
      FunPlain O R T v) vs Ts →
    List.Forall₂ (fun v T => isFnTy T = true →
      ∀ E, O.has_type R.program (Env.Env [] E) v (erase T) = true) vs Ts →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
      (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) vs Ts
  | _, _, .nil, .nil => .nil
  | _, _, .cons h hs, .cons e es =>
    .cons (h.imp_right fun hf => ⟨hf, e (isFnTy_of_funPlain hf)⟩) (typed_vars_erased hs es)

omit [Bridge.FunTyping] in
theorem funTyped_ofE {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨
      (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))
    (hT : isFunTy T = true) :
    FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true := by
  rcases h with h | h
  · cases T <;> simp [isFunTy] at hT
    simp [isFnTy] at h
  · exact h

end Inox.Joined
