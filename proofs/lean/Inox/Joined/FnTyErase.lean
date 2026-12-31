/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FnArgs
public import Inox.Joined.ClosedEnv
public import Inox.QEquiv
public import Inox.Joined.WitFns
public import Inox.Joined.LamTR
public import Inox.Joined.ScopedTyping
public import Inox.Joined.DetParams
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
        exact ⟨this.1, this.1⟩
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
      · refine ⟨?_, hqa _ hterm.2⟩
        cases ht : R.total
        · exact hqa _ (Inox.Typing.function_terminates_of_partial hO
            (by simp [InputRead.program, Inox.Typing.PartialFns, ht]))
        · rw [hAs ht]; exact hqa _ hterm.1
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

omit [Inox.Bridge.FunTyping] in
mutual
/-- A type of `detTy` has no refinements. -/
theorem detTy_erase : ∀ {T : Ty}, detTy T = true → erase T = T
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => by simp only [erase]
  | .TupleType _, h => by
    simp only [detTy] at h; simp only [erase, detTys_erase h]
  | .SetType _, h | .BagType _, h => by
    simp only [detTy] at h; simp only [erase, detTy_erase h]
  | .MapType _ _, h => by
    simp only [detTy, Bool.and_eq_true] at h
    simp only [erase, detTy_erase h.1, detTy_erase h.2]
  | .RefinementType _ _ _, h | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [detTy] at h
theorem detTys_erase : ∀ {Ts : List Ty}, detTys Ts = true → erase_all Ts = Ts
  | [], _ => by simp only [erase_all]
  | _ :: _, h => by
    simp only [detTys, Bool.and_eq_true] at h
    simp only [erase_all, detTy_erase h.1, detTys_erase h.2]
end

section Det
omit [Bridge.FunTyping]
variable {O : Oracle} {P P' : Program} (hTW : O.TypingWF P') {E : List Binding}
include hTW

theorem detC_all {T : Ty} (h : ∀ v, ∃ β, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) β) :
    ∀ xs, ∃ β, O.DetC QEquiv.SQ (.all_have_type P (.Env [] E) xs T) β
  | [] => ⟨_, hTW.step fun _ _ => rfl⟩
  | x :: xs => by
    obtain ⟨b, h1⟩ := h x
    obtain ⟨c, h2⟩ := detC_all h xs
    exact ⟨b && c, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2]⟩

theorem detC_bag {T : Ty} (h : ∀ v, ∃ β, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) β) :
    ∀ xs, ∃ β, O.DetC QEquiv.SQ (.bag_has_type P (.Env [] E) xs T) β
  | [] => ⟨_, hTW.step fun _ _ => rfl⟩
  | .BagEntry x n :: xs => by
    obtain ⟨b, h1⟩ := h x
    obtain ⟨c, h2⟩ := detC_bag h xs
    exact ⟨(decide (0 < n) && b) && c, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2]⟩

theorem detC_map {K V : Ty} (hK : ∀ v, ∃ β, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v K) β)
    (hV : ∀ v, ∃ β, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v V) β) :
    ∀ xs, ∃ β, O.DetC QEquiv.SQ (.map_has_type P (.Env [] E) xs K V) β
  | [] => ⟨_, hTW.step fun _ _ => rfl⟩
  | .MapEntry x y :: xs => by
    obtain ⟨a, h0⟩ := hK x
    obtain ⟨b, h1⟩ := hV y
    obtain ⟨c, h2⟩ := detC_map hK hV xs
    exact ⟨(a && b) && c, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ h0, hqa.2 _ _ h1, hqa.2 _ _ h2]⟩

mutual
/-- Whether a value is of a type of `detTy` is determined. -/
theorem detC_detTy : ∀ {T : Ty}, detTy T = true → ∀ v,
    ∃ β, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) β
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ =>
    ⟨_, hTW.step fun _ _ => rfl⟩
  | .TypeParameter a, _, v => ⟨match v with | .GenericV b _ => decide (a = b) | _ => false,
      hTW.step fun qa _ => by cases v <;> simp [Oracle.rhsWith, env_types, lookup_type]⟩
  | .TupleType Ts, h, v => by
    simp only [detTy] at h
    cases v
    case TupleV vs =>
      obtain ⟨b, hb⟩ := detC_detTys h vs
      exact ⟨b, hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ hb]⟩
    all_goals exact ⟨false, hTW.step fun _ _ => rfl⟩
  | .SetType T, h, v => by
    simp only [detTy] at h
    cases v
    case SetV t xs =>
      obtain ⟨b, hb⟩ := detC_all hTW (detC_detTy h) xs
      exact ⟨_, hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ hb]; rfl⟩
    all_goals exact ⟨false, hTW.step fun _ _ => rfl⟩
  | .BagType T, h, v => by
    simp only [detTy] at h
    cases v
    case BagV t xs =>
      obtain ⟨b, hb⟩ := detC_bag hTW (detC_detTy h) xs
      exact ⟨_, hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ hb]; rfl⟩
    all_goals exact ⟨false, hTW.step fun _ _ => rfl⟩
  | .MapType K V, h, v => by
    simp only [detTy, Bool.and_eq_true] at h
    cases v
    case MapV k t xs d =>
      obtain ⟨b, hb⟩ := detC_map hTW (detC_detTy h.1) (detC_detTy h.2) xs
      obtain ⟨c, hc⟩ := detC_detTy h.2 d
      exact ⟨_, hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ hb, hqa.2 _ _ hc]; rfl⟩
    all_goals exact ⟨false, hTW.step fun _ _ => rfl⟩
  | .RefinementType _ _ _, h, _ | .FunctionType _ _, h, _ | .ADTType _ _, h, _ | .PropType, h, _
  | .PiType _ _, h, _ | .SigmaType _ _, h, _ => by simp [detTy] at h
theorem detC_detTys : ∀ {Ts : List Ty}, detTys Ts = true → ∀ vs,
    ∃ β, O.DetC QEquiv.SQ (.have_types P (.Env [] E) vs Ts) β
  | [], _, [] | [], _, _ :: _ | _ :: _, _, [] => ⟨_, hTW.step fun _ _ => rfl⟩
  | T :: Ts, h, v :: vs => by
    simp only [detTys, Bool.and_eq_true] at h
    obtain ⟨b, h1⟩ := detC_detTy h.1 v
    obtain ⟨c, h2⟩ := detC_detTys h.2 vs
    exact ⟨b && c, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2]⟩
end

/-- Whether values are of the types of the parameters of a dependent type, of types of `detTy`, is
determined, and is the same whether the parameters are bound to them or not. -/
theorem detC_params : ∀ {qs : List Param}, detTys (param_types qs) = true → ∀ (vs : List Value)
    (E' : List Binding), ∃ β, O.DetC QEquiv.SQ (.have_types P (.Env [] E) vs (param_types qs)) β ∧
      O.DetC QEquiv.SQ (.params_have_types P (.Env [] E') vs qs) β
  | [], _, [], _ => ⟨_, hTW.step fun _ _ => rfl, hTW.step fun _ _ => rfl⟩
  | [], _, _ :: _, _ => ⟨_, hTW.step fun _ _ => rfl, hTW.step fun _ _ => rfl⟩
  | .Param _ _ :: _, _, [], _ => ⟨_, hTW.step fun _ _ => rfl, hTW.step fun _ _ => rfl⟩
  | .Param x T :: qs, h, v :: vs, E' => by
    simp only [param_types, detTys, Bool.and_eq_true] at h
    obtain ⟨b, h1⟩ := detC_detTy (P := P) (E := E) hTW h.1 v
    have h1' : O.DetC QEquiv.SQ (.has_type P (.Env [] E') v T) b := by
      have h2 := h1
      rw [← detTy_erase h.1] at h2 ⊢
      exact h2.inv hTW.rhs_sq sq_has_type_erase
    obtain ⟨c, h3, h4⟩ := detC_params h.2 vs (.Binding x v :: E')
    exact ⟨b && c, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, param_types, hqa.2 _ _ h1, hqa.2 _ _ h3], hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ h1', hqa.2 _ _ h4]⟩
end Det

omit [Inox.Bridge.FunTyping] in
/-- The types of `detTy` are of `DetAt`, in every program. -/
theorem detAt_detTy {O : Oracle} {P P' : Program} (hT : O.TypingWF P') {T : Ty} (h : detTy T = true) :
    DetAt O P T :=
  ⟨detTy_erase h, fun _ v => detC_detTy hT h v⟩

omit [Inox.Bridge.FunTyping] in
/-- Whether values are of the types of the parameters of a dependent type, of `DetAt`, is
determined, and is the same whether the parameters are bound to them or not. -/
theorem detC_params_det {O : Oracle} {P P' : Program} (hT : O.TypingWF P') : ∀ {qs : List Param},
    (∀ T ∈ param_types qs, DetAt O P T) → ∀ (vs : List Value) (E E' : List Binding),
      ∃ β, O.DetC QEquiv.SQ (.have_types P (.Env [] E) vs (param_types qs)) β ∧
        O.DetC QEquiv.SQ (.params_have_types P (.Env [] E') vs qs) β
  | [], _, [], _, _ => ⟨_, hT.step fun _ _ => rfl, hT.step fun _ _ => rfl⟩
  | [], _, _ :: _, _, _ => ⟨_, hT.step fun _ _ => rfl, hT.step fun _ _ => rfl⟩
  | .Param _ _ :: _, _, [], _, _ => ⟨_, hT.step fun _ _ => rfl, hT.step fun _ _ => rfl⟩
  | .Param x T :: qs, h, v :: vs, E, E' => by
    have hd : DetAt O P T := h T (by simp [param_types])
    obtain ⟨b, h1⟩ := hd.2 E v
    have h1' : O.DetC QEquiv.SQ (.has_type P (.Env [] E') v T) b := by
      have h2 := h1
      rw [← hd.1] at h2 ⊢
      exact h2.inv hT.rhs_sq sq_has_type_erase
    obtain ⟨c, h3, h4⟩ := detC_params_det hT (qs := qs)
      (fun U hU => h U (by simp only [param_types]; exact List.mem_cons_of_mem _ hU))
      vs E (.Binding x v :: E')
    exact ⟨b && c, hT.step fun qa hqa => by
      simp only [Oracle.rhsWith, param_types, hqa.2 _ _ h1, hqa.2 _ _ h3], hT.step fun qa hqa => by
      simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ h1', hqa.2 _ _ h4]⟩

omit [Inox.Bridge.FunTyping] in
theorem erase_all_detAt {O : Oracle} {P : Program} : ∀ {Ts : List Ty}, (∀ A ∈ Ts, DetAt O P A) →
    erase_all Ts = Ts
  | [], _ => rfl
  | A :: As, h => by
    simp only [erase_all, (h A List.mem_cons_self).1,
      erase_all_detAt fun B hB => h B (List.mem_cons_of_mem _ hB)]

omit [Inox.Bridge.FunTyping] in
/-- A closure that terminates on the arguments of the types of the parameters of a dependent type
of function values, of `DetAt`, terminates on the arguments of their types. -/
theorem fterm_of_pterm_det {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P)
    {E : List Binding} {f : Value} {qs : List Param} (hq : ∀ T ∈ param_types qs, DetAt O P T)
    (h : O.pi_terminates P (.Env [] E) f qs = true) :
    O.function_terminates P (.Env [] E) f (param_types qs) = true := by
  have hd : O.DetC QEquiv.SQ (.pi_terminates P (.Env [] E) f qs) true := hTW.det hO h
  refine hTW.detC (.function_terminates P (.Env [] E) f (param_types qs)) true
    (hTW.step fun qa hqa => ?_)
  have hr := hd.rhs hqa
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  cases ft with
  | PartialFunctions => rfl
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hr ⊢
    intro vs
    obtain ⟨β, h1, h2⟩ := detC_params_det hTW hq vs E E
    rw [hqa.2 _ _ h1]
    rw [← hqa.2 _ _ h2]
    exact hr vs

omit [Inox.Bridge.FunTyping] in
/-- A closure that terminates on the arguments of the types of the parameters of a dependent type
of function values, of types of `detTy`, terminates on the arguments of their types. -/
theorem fterm_of_pterm {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {E : List Binding} {f : Value} {qs : List Param} (hq : detTys (param_types qs) = true)
    (h : O.pi_terminates P (.Env [] E) f qs = true) :
    O.function_terminates P (.Env [] E) f (param_types qs) = true := by
  have hd : O.DetC QEquiv.SQ (.pi_terminates P (.Env [] E) f qs) true := hTW.det hO h
  refine hTW.detC (.function_terminates P (.Env [] E) f (param_types qs)) true
    (hTW.step fun qa hqa => ?_)
  have hr := hd.rhs hqa
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  cases ft with
  | PartialFunctions => rfl
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hr ⊢
    intro vs
    obtain ⟨β, h1, h2⟩ := detC_params (O := O)
      (P := .Program fns cs ss is eqs .TotalFunctions) (E := E) hTW hq vs E
    rw [hqa.2 _ _ h1]
    rw [← hqa.2 _ _ h2]
    exact hr vs

/-- A closure that Inox gives a dependent type of function values, in an environment without
types, is of its erasure. -/
theorem has_type_erase_pi {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {qs : List Param} {W : Ty} {v : Value}
    (hP : R.total = true → ∀ A ∈ param_types qs, detTy A = true ∨ R.detTy A = true)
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
        exact this.1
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
        ⟨hqa _ ?_, hqa _ hterm.2⟩, by
          simpa only [env_types] using hadm'⟩
      swap
      · cases ht : R.total
        · exact Inox.Typing.function_terminates_of_partial hO
            (by simp [InputRead.program, Inox.Typing.PartialFns, ht])
        · have hq : ∀ A ∈ param_types qs, DetAt O R.program A := fun A hA =>
            (hP ht A hA).elim (detAt_detTy hTW) (detAt_detParamTy hO hTW.toAnswered)
          rw [erase_params_types, erase_all_detAt hq]
          exact fterm_of_pterm_det hO hTW hq hterm.1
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
      ∃ qs W, T = .PiType qs W ∧ ∀ A ∈ param_types qs, detTy A = true ∨ R.detTy A = true)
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
    (hT : isFnTy T = true) (hTot : R.total = true → totalFnTy R.detTy T = true)
    (h : O.has_type R.program (.Env [] vars) v T = true)
    (E : List Binding) : O.has_type R.program (.Env [] E) v (erase T) = true := by
  rw [erase_baseTy T]
  exact has_type_erase_fn hO hTW (fnShape_baseTy hT) (fun ht => totalFnTy_spec (hTot ht))
    (has_type_base hO hTW T h) E

omit [Bridge.FunTyping] in
theorem isFnTy_plainTy (T : Ty) : isFnTy (plainTy T) = isFnTy T := by
  cases T <;> rfl

omit [Bridge.FunTyping] in
theorem _root_.Inox.Joined.InputRead.fnOk_of_compOk (R : InputRead) : ∀ {T : Ty}, isFnTy T = true →
    R.compOk T = true → R.fnOk T = true
  | .RefinementType _ T _, hf, h => by
    simp only [isFnTy] at hf
    simp only [InputRead.compOk] at h
    have := R.fnOk_of_compOk hf h
    simpa only [InputRead.fnOk, totalFnTy, InputRead.loose, erase] using this
  | .FunctionType _ _, _, h | .PiType _ _, _, h => by simpa [InputRead.compOk, isFnTy] using h

omit [Bridge.FunTyping] in
theorem _root_.Inox.Joined.InputRead.compOk_of_fnOk (R : InputRead) : ∀ {T : Ty}, isFnTy T = true →
    R.fnOk T = true → R.compOk T = true
  | .RefinementType _ T _, hf, h => by
    simp only [InputRead.compOk]
    refine R.compOk_of_fnOk (T := T) (by simpa only [isFnTy] using hf) ?_
    simpa only [InputRead.fnOk, totalFnTy, InputRead.loose, erase] using h
  | .FunctionType _ _, _, h | .PiType _ _, _, h => by simpa [InputRead.compOk, isFnTy] using h
  | .IntegerType, h, _ | .BooleanType, h, _ | .UnitType, h, _ | .CharType, h, _ | .RealType, h, _
  | .StringType, h, _ | .BVType _ _, h, _ | .FPType _ _, h, _ | .RoundingModeType, h, _
  | .TypeParameter _, h, _ | .TupleType _, h, _ | .SetType _, h, _ | .BagType _, h, _
  | .MapType _ _, h, _ | .ADTType _ _, h, _ | .PropType, h, _ | .SigmaType _ _, h, _ => by
    simp [isFnTy] at h

/-- The function values of the variables of the input, of their types as Inox types them, are
of the erasure of the types of `vars`, in every environment without types, unless they needn't
terminate there (`InputRead.loose`). -/
theorem erased_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : R.funTysOk = true) {E0 : Ty → List Binding} :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (E0 T)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (E0 T)) v T = true ∧ isFnTy T = true)) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => isFnTy T = true → R.loose T = false →
      ∀ E, O.has_type R.program (Env.Env [] E) v (erase T) = true) vs (ps.map Prod.snd)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (erased_vars hO hTW hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hR).1).1 (x, T)
      (hm (x, T) (by simp))
    change (OfTy R.ctors R.sorts (sigPlain (R.tyOf x T)) v ∧
      O.has_type R.program (Env.Env [] (E0 (R.tyOf x T))) v (R.tyOf x T) = true ∧
        isFnTy (R.tyOf x T) = false) ∨
      (O.has_type R.program (Env.Env [] (E0 (R.tyOf x T))) v (R.tyOf x T) = true ∧
        isFnTy (R.tyOf x T) = true) at h
    have hx3 : isFnTy (R.tyOf x T) = true → R.fnOk (R.tyOf x T) = true := fun hf =>
      R.fnOk_of_compOk hf (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hR).1).2 (x, T) (hm (x, T) (by simp)))).2
    change isFnTy T = true → R.loose T = false → ∀ E, O.has_type R.program (Env.Env [] E) v (erase T) = true
    intro hfT hlo E
    unfold InputRead.tyOf at h hx3
    cases hl : R.funTys.lookup x with
    | none =>
      rw [hl, Option.getD_none] at h hx3
      rcases h with h | h
      · rw [h.2.2] at hfT; cases hfT
      · exact has_type_erase_isFn hO hTW hfT (fnOk_spec (hx3 hfT) hlo) h.1 E
    | some T' =>
      rw [hl, Option.getD_some] at h hx3
      simp only [hl, Bool.and_eq_true] at hx
      have he := Inox.Lowered.tyEq_eq _ _ _ hx.1
      subst he
      have hfT' : isFnTy T' = true := by
        rw [← varTy_peel] at hfT
        rw [← isFnTy_peel]
        have hr := @peel_not_ref _ T'
        generalize peelRefTy T' = U at hfT hr ⊢
        cases U <;> first | exact hfT | exact absurd rfl hr
      rw [erase_varTy]
      rcases h with h | h
      · rw [h.2.2] at hfT'; cases hfT'
      · exact has_type_erase_isFn hO hTW hfT' (fnOk_spec (hx3 hfT') ((loose_erase (erase_varTy T')).symm.trans hlo)) h.1 E

omit [Bridge.FunTyping] in
theorem isFnTy_of_funPlain {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : FunPlain O R T v) : isFnTy T = true := by
  cases T <;> simp_all [FunPlain, isArrow, isFnTy]

omit [Bridge.FunTyping] in
/-- `typed_vars`, with the function values of the erasure of their types in every environment
without types. -/
theorem typed_vars_erased {O : Oracle} {R : InputRead} :
    ∀ {vs : List Value} {Ts : List Ty},
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      HasNA O R.program T v ∧ isFnTy T = false) ∨
      FunPlain O R T v) vs Ts →
    List.Forall₂ (fun v T => isFnTy T = true → R.loose T = false →
      ∀ E, O.has_type R.program (Env.Env [] E) v (erase T) = true) vs Ts →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      HasNA O R.program T v ∧ isFnTy T = false) ∨
      (FunPlain O R T v ∧ (R.loose T = false →
        ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) vs Ts
  | _, _, .nil, .nil => .nil
  | _, _, .cons h hs, .cons e es =>
    .cons (h.imp_right fun hf => ⟨hf, e (isFnTy_of_funPlain hf)⟩) (typed_vars_erased hs es)

omit [Bridge.FunTyping] in
theorem funTyped_ofE {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨
      (FunPlain O R T v ∧ (R.loose T = false →
        ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)))
    (hT : isFunArrow T = true) :
    FunPlain O R T v ∧ (R.loose T = false →
      ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true) := by
  rcases h with h | h
  · cases T <;> simp [isFunArrow] at hT
    simp [isFnTy] at h
  · exact h

omit [Bridge.FunTyping]

/-- A function value of a field of a value of a datatype, of the type of the field with the type
arguments of the datatype substituted (as Inox types the fields), is of the type of the field without its
refinements where the field is of `fnFieldOk`. -/
theorem fieldFn_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {tparams : List Id} {Us : List Ty} {T0 : Ty}
    {w' : List Binding} {v : Value} (hA : isFnTy (arrowAt (tparams.zip (erase_all Us)) T0) = true)
    (hok : fnFieldOk R (tparams.zip (erase_all Us)) T0 = true)
    (hUs : R.total = true → R.looseArgs = false → erase_all Us = Us)
    (h : O.has_type R.program (.Env [] w') v
      (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS
        (bind_types tparams Us [])) T0) = true) :
    FunPlain O R (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) v ∧
      (R.loose (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) = false →
      ∀ E, O.has_type R.program (.Env [] E) v
        (erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0))) = true) := by
  have he : erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) =
      erase (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS
        (bind_types tparams Us [])) T0) := by
    rw [erase_fnFieldTy]
    exact erase_tsubst_dsubst (zip_erase_lookup tparams Us) T0
  have hD : isFnTy (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS
      (bind_types tparams Us [])) T0) = true := by
    rw [← isFnTy_erase_eq, ← he, erase_fnFieldTy, isFnTy_erase_eq]
    exact hA
  simp only [fnFieldOk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, htot⟩, hargs⟩ := hok
  refine ⟨?_, fun hlo E => ?_⟩
  · generalize fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0) = F at hok he ⊢
    cases F with
    | FunctionType Ts U =>
      exact funPlain_at hO hTW (isArrow_of (fnShape_baseTy hD)) (has_type_base hO hTW _ h) rfl
        (he.trans (erase_baseTy _))
    | _ => simp at hok
  · rw [he]
    refine has_type_erase_isFn hO hTW hD (fun ht => ?_) h E
    have hσ : (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams Us [])) =
        fun x => (tparams.zip (erase_all Us)).lookup x := by
      funext x; rw [Inox.TypeSubst.bindS_bind_types_lookup, hUs ht (by simpa [ht, hlo] using hargs)]
    rw [← hσ] at htot
    exact fnOk_spec htot ((loose_erase he).symm.trans hlo) ht

/-- A function value as Inox types it is of the types that `FnPlainAt` gives it. -/
theorem fnPlainAt_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {B : List Binding} {T : Ty} {v : Value}
    (hT : (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W)
    (hok : R.fnOk T = true) (h : O.has_type R.program (.Env [] B) v T = true) :
    FnPlainAt O R T v := by
  refine fun Ts U he => ⟨funPlain_at hO hTW (isArrow_of hT) h rfl he, fun hlo =>
    has_type_erase_isFn hO hTW ?_ (fnOk_spec hok hlo) h⟩
  rcases hT with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

mutual
/-- The function values of the components of a value of a type of tuples, at any nesting, as Inox
types them, are of the types that `CompFn` gives them. -/
theorem compFn_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {B : List Binding} :
    ∀ (T : Ty) (v : Value), R.compOk T = true → O.has_type R.program (.Env [] B) v T = true →
      CompFn O R T v
  | .TupleType Ts, v, hok, h => by
    obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp h
    simp only [CompFn]
    exact compFns_of_has_type hO hTW Ts vs (by simpa only [InputRead.compOk] using hok) hvs
  | .FunctionType As W, v, hok, h => by
    simp only [CompFn]; exact fnPlainAt_of_has_type hO hTW (.inl ⟨_, _, rfl⟩) (R.fnOk_of_compOk rfl hok) h
  | .PiType qs W, v, hok, h => by
    simp only [CompFn]; exact fnPlainAt_of_has_type hO hTW (.inr ⟨_, _, rfl⟩) (R.fnOk_of_compOk rfl hok) h
  | .RefinementType _ T _, v, hok, h => by
    simp only [CompFn]
    exact compFn_of_has_type hO hTW T v (by simpa only [InputRead.compOk] using hok)
      ((Inox.Lowered.has_type_ref hO hTW).1 h).1
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _
  | .RealType, _, _, _ | .StringType, _, _, _ | .BVType .., _, _, _ | .FPType .., _, _, _
  | .RoundingModeType, _, _, _ | .PropType, _, _, _ | .TypeParameter _, _, _, _ | .SetType _, _, _, _
  | .BagType _, _, _, _ | .MapType .., _, _, _ | .ADTType .., _, _, _ | .SigmaType .., _, _, _ => by simp [CompFn]
/-- `compFn_of_has_type` of each component. -/
theorem compFns_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {B : List Binding} :
    ∀ (Ts : List Ty) (vs : List Value), R.compOkAll Ts = true →
      List.Forall₂ (fun v t => O.has_type R.program (.Env [] B) v t = true) vs Ts →
      CompFns O R Ts vs
  | [], [], _, .nil => by simp [CompFns]
  | T :: Ts, v :: vs, hok, .cons h hs => by
    simp only [InputRead.compOkAll, Bool.and_eq_true] at hok
    simp only [CompFns]
    exact ⟨compFn_of_has_type hO hTW T v hok.1 h, compFns_of_has_type hO hTW Ts vs hok.2 hs⟩
end

/-- The type of function values of `plainTy` of a type of function values is of the erasures of
the types of `FnPlainAt` of the type. -/
theorem fnPlainAt_plainTy {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {B : List Binding} {T : Ty} {v : Value} (hA : isFnTy T = true)
    (hok : R.fnOk T = true) (h : O.has_type R.program (.Env [] B) v T = true) : CompFn O R (plainTy T) v := by
  by_cases href : ∃ x B p, T = .RefinementType x B p
  · obtain ⟨_, _, _, rfl⟩ := href
    simpa only [plainTy] using compFn_of_has_type hO hTW _ v (R.compOk_of_fnOk hA hok) h
  have hT : (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W := by
    cases T <;> simp [isFnTy] at hA href <;> simp
  have hp := fnPlainAt_of_has_type hO hTW hT hok h
  have hc : FnPlainAt O R (plainTy T) v := by
    refine fun Ts U he => ?_
    rw [erase_plainTy, loose_erase (erase_plainTy T)] at *
    exact hp Ts U he
  rcases hT with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    (simp only [plainTy] at hc ⊢; simpa only [CompFn] using hc)

mutual
/-- The function values of the components of a value of a type, at any nesting of dependent
tuples and tuples, as Inox types them, are of the types that `CompFn` of its `sigComp` gives
them. -/
theorem compFn_sigComp {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) :
    ∀ (T : Ty) {B : List Binding} {v : Value}, O.has_type R.program (.Env [] B) v T = true →
      R.compOk T = true → CompFn O R (sigComp T) v
  | .RefinementType _ T0 _, _, _, h, ht => by
    simp only [sigComp]
    exact compFn_sigComp hO hTW T0 ((Inox.Lowered.has_type_ref hO hTW).1 h).1 (by simpa only [InputRead.compOk] using ht)
  | .SigmaType ps U, _, _, h, ht => by
    obtain ⟨vs, rfl, hs⟩ := (Inox.Lowered.has_type_sigma hO hTW).1 h
    simp only [sigComp, CompFn]
    exact compFns_sigComps hO hTW ps U hs (by
      simpa only [InputRead.compOk, Bool.and_eq_true] using ht)
  | .TupleType Ts, _, _, h, ht => by
    obtain ⟨vs, rfl, hs⟩ := (Inox.Lowered.has_type_tuple hO hTW).1 h
    simp only [sigComp, CompFn]
    exact compFns_sigCompAll hO hTW Ts hs (by simpa only [InputRead.compOk] using ht)
  | .FunctionType _ _, _, _, h, ht | .PiType _ _, _, _, h, ht => by
    simp only [sigComp]
    exact fnPlainAt_plainTy hO hTW rfl (R.fnOk_of_compOk rfl ht) h
  | .IntegerType, _, _, _, _ | .BooleanType, _, _, _, _ | .UnitType, _, _, _, _
  | .CharType, _, _, _, _ | .RealType, _, _, _, _ | .StringType, _, _, _, _
  | .BVType .., _, _, _, _ | .FPType .., _, _, _, _ | .RoundingModeType, _, _, _, _
  | .PropType, _, _, _, _ | .TypeParameter _, _, _, _, _ | .SetType _, _, _, _, _
  | .BagType _, _, _, _, _ | .MapType .., _, _, _, _ | .ADTType .., _, _, _, _ => by
    simp [sigComp, setPlain, plainTy, CompFn]
termination_by T => sizeOf T
/-- `compFn_sigComp` of the components of a dependent tuple. -/
theorem compFns_sigComps {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) :
    ∀ (ps : List Param) (U : Ty) {B : List Binding} {vs : List Value},
      Inox.Lowered.SigmaTyped O R.program (.Env [] B) vs ps U →
      R.compsOk ps = true ∧ R.compOk U = true →
      CompFns O R (sigComps ps ++ [sigComp U]) vs
  | [], U, _, [v], h, ht => by
    simp only [sigComps, List.nil_append, CompFns, and_true]
    exact compFn_sigComp hO hTW U h ht.2
  | [], _, _, [], h, _ | [], _, _, _ :: _ :: _, h, _ | _ :: _, _, _, [], h, _ => by
    simp [Inox.Lowered.SigmaTyped] at h
  | .Param _ t :: ps, U, _, v :: vs, h, ht => by
    simp only [Inox.Lowered.SigmaTyped, env_bind] at h
    simp only [sigComps, List.cons_append, CompFns]
    simp only [InputRead.compsOk, Bool.and_eq_true] at ht
    exact ⟨compFn_sigComp hO hTW t h.1 ht.1.1,
      compFns_sigComps hO hTW ps U h.2 ⟨ht.1.2, ht.2⟩⟩
termination_by ps U => sizeOf ps + sizeOf U
/-- `compFn_sigComp` of the components of a tuple. -/
theorem compFns_sigCompAll {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) :
    ∀ (Ts : List Ty) {B : List Binding} {vs : List Value},
      List.Forall₂ (fun v t => O.has_type R.program (.Env [] B) v t = true) vs Ts →
      R.compOkAll Ts = true → CompFns O R (sigCompAll Ts) vs
  | [], _, [], _, _ => by simp [sigCompAll, CompFns]
  | T :: Ts, _, v :: vs, .cons h hs, ht => by
    simp only [InputRead.compOkAll, Bool.and_eq_true] at ht
    exact ⟨compFn_sigComp hO hTW T h ht.1,
      compFns_sigCompAll hO hTW Ts hs ht.2⟩
termination_by Ts => sizeOf Ts
end

/-- The function values of the fields of the values of the variables of the input, typed as
`InputSolution` types them, are of the types that `FieldFns` gives them: the types of the values
other than function values mention no variable (`funTysOk`). -/
theorem fieldFns_vars {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hR : R.funTysOk = true) {B : List Binding} :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] B) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] B) v T = true ∧ isFnTy T = true)) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => FieldFns O R T v) vs (ps.map Prod.snd)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (fieldFns_vars hO hTW hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := hm (x, T) (by simp)
    have hR' := hR
    unfold InputRead.funTysOk at hR'
    simp only [Bool.and_eq_true] at hR'
    have h1 := List.all_eq_true.mp hR'.1.1 (x, T) hx
    have h3 := List.all_eq_true.mp hR'.2 (x, T) hx
    have ht : O.has_type R.program (Env.Env [] B) v (R.tyOf x T) = true := by
      rcases h with ⟨-, ht, -⟩ | ⟨ht, -⟩ <;> exact ht
    have h2 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hR'.1.2 (x, T) hx)).2
    replace ht := has_type_peel hO hTW _ ht
    rw [← compOk_peel] at h2
    have hr := @peel_not_ref _ (R.tyOf x T)
    have hv : varTy (peelRefTy (R.tyOf x T)) = T ∨ R.tyOf x T = T := by
      unfold InputRead.tyOf
      simp only at h1
      split at h1
      · next T' hl =>
        rw [hl, varTy_peel]
        exact .inl (Inox.Lowered.tyEq_eq 100 _ _ (Bool.and_eq_true_iff.mp h1).1)
      · next hl => rw [hl]; exact .inr rfl
    cases T
    case ADTType s Us =>
      have hty : peelRefTy (R.tyOf x (.ADTType s Us)) = .ADTType s Us := by
        rcases hv with hv | hv
        · generalize peelRefTy (R.tyOf x (.ADTType s Us)) = T' at hv hr
          cases T' <;> simp [varTy, sigComp, plainTy] at hv <;>
            first | exact absurd rfl hr | simp [hv]
        · rw [hv]; rfl
      rw [hty] at ht
      have hc : closedIn 100 [] (.ADTType s Us) = true := by
        have := isFnTy_peel (R.tyOf x (.ADTType s Us))
        rw [hty] at this
        simpa [← this, isFnTy, varClosed] using h3
      have hc : ∀ U ∈ Us, closedIn 99 [] U = true := List.all_eq_true.mp (by unfold closedIn at hc; exact hc)
      cases v <;> exact ⟨hc, _, ht⟩
    case TupleType Ts =>
      have hc : CompFn O R (.TupleType Ts) v := by
        rcases hv with hv | hv
        · generalize peelRefTy (R.tyOf x (.TupleType Ts)) = T' at hv hr ht h2
          by_cases hσ : ∃ qs W, T' = .SigmaType qs W
          · obtain ⟨qs, W, rfl⟩ := hσ
            rw [← hv]
            exact compFn_sigComp hO hTW _ ht h2
          · rw [(varTy_of_not_sigma (fun qs W h => hσ ⟨qs, W, h⟩)
              (fun A h => by subst h; simp [varTy] at hv) (fun _ _ _ h => hr h)).1] at hv
            cases T' <;> simp [plainTy] at hv
            subst hv
            exact compFn_of_has_type hO hTW _ _ h2 ht
        · rw [hv] at ht h2
          exact compFn_of_has_type hO hTW _ _ h2 ht
      cases v <;> simp only [FieldFns]
      trivial
    all_goals (cases v <;> simp [FieldFns])

end Inox.Joined
