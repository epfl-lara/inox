/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnApply
public import Inox.ReadsDeclared
public import Inox.SortTyping
public import Inox.Joined.Read
public import Inox.Lowered.TypingOf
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
# The functions of constants of the encoded program

A program admits the functions whose body is a literal, whatever its oracle (`inert_expr`), if they
type check. Where such a function of the encoded program type checks at what the encoder makes of a
type of functions of the input, the function of the same constant with the parameters of that type is
of the type in the input, and relates to it (`const_back`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.QEquiv
open Inox.Joined

section
variable {O : Oracle} {Ps P : Program} {N : Names}
  {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

theorem param_types_zip : ∀ {ids : List Id} {ts : List Ty}, ids.length = ts.length →
    param_types (zip_params ids ts) = ts ∧ param_ids (zip_params ids ts) = ids
  | [], [], _ => ⟨rfl, rfl⟩
  | x :: ids, t :: ts, h => by
    have := param_types_zip (ids := ids) (ts := ts) (by simpa using h)
    simp [zip_params, param_types, param_ids, this.1, this.2]

theorem param_ids_types : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_types, param_ids_types ps]

theorem erase_all_length : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, erase_all_length ts]

theorem resolve_all_length (hO : O.Sound) (tys : List TypeBinding) :
    ∀ ts : List Ty, (O.resolve_all tys ts).length = ts.length
  | [] => by rw [hO.resolve_all]
  | _ :: ts => by rw [hO.resolve_all]; simp [resolve_all_length hO tys ts]

/-- The type of a constant (`constVal`). -/
def constTy : Expr → Ty
  | .BooleanLiteral _ => .BooleanType
  | .UnitLiteral => .UnitType
  | _ => .IntegerType

open Classical in
/-- What the checks of a closure say: an equivalent one has parameters of the types, and a body of the type
of the results. -/
theorem closure_checks (hO : O.Sound) {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vars : List Binding} {ts : List Ty} {u : Ty} {L : List LambdaEntry}
    (h : admissible O P L (.FunctionType ts u) (.ClosureV ps b (.Env tys vars)) = true) :
    erase_all (O.resolve_all tys (param_types ps)) = erase_all ts ∧
      ∃ c ta tb rho sub ctx gt, pair_expr ta tb rho b c ≠ none ∧
        type_of P gt sub ctx c = some (erase u) := by
  unfold admissible at h
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hv, -, hg⟩ := hg
  obtain ⟨qs, c, tys2, vars2, pairs, rfl, hp, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hv
  have hpb : pair_expr tys tys2 (bind_pairs ps qs []) b c ≠ none := fun h => by
    rw [h] at hp; cases hx : pair_params tys tys2 [] ps qs <;> simp [hx, join_pairs] at hp
  have hty : ∀ {a : Option Ty}, is_type (erase (erase u)) a = true → a = some (erase u) := by
    intro a h
    cases a with
    | none => cases h
    | some t => rw [Inox.Semantics.erase_erase] at h; exact congrArg some (of_decide_eq_true h)
  simp only [erase, value_checks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Inox.Semantics.erase_all_erase_all] at hg
  obtain ⟨he, hg⟩ := hg
  refine ⟨?_, c, tys, tys2, bind_pairs ps qs [], ?_⟩
  · rw [Inox.QEquiv.closure_params hO.toSoundRest hp, ← erase_subst_resolve_all hO, he]
  · rcases hg with ⟨-, ctx, -, h⟩ | ⟨ctx, -, h⟩
    · exact ⟨_, _, gt, hpb, hty h⟩
    · exact ⟨_, _, gt, hpb, hty h⟩

/-- What the checks of a function of a constant say of its type. -/
theorem const_checks (hO : O.Sound) {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vars : List Binding} {w : Value} {k : Kind} (hb : constVal b = some (w, k)) {ts : List Ty}
    {u : Ty} {L : List LambdaEntry}
    (h : admissible O P L (.FunctionType ts u) (.ClosureV ps b (.Env tys vars)) = true) :
    erase_all (O.resolve_all tys (param_types ps)) = erase_all ts ∧ erase u = constTy b := by
  obtain ⟨h1, c, ta, tb, rho, sub, ctx, gt, hp, ht⟩ := closure_checks hO h
  refine ⟨h1, ?_⟩
  obtain ⟨_, _, _, _, _, _⟩ := P
  cases b <;> simp only [constVal, reduceCtorEq] at hb <;> cases c <;>
    simp only [pair_expr, ne_eq, not_true_eq_false] at hp <;> simp only [type_of] at ht <;>
    exact (Option.some.inj ht).symm

/-- A function without a body doesn't type check. -/
theorem error_checks (hO : O.Sound) {ps : List Param} {e : Env} {ts : List Ty} {u : Ty}
    {L : List LambdaEntry}
    (h : admissible O P L (.FunctionType ts u) (.ClosureV ps .Error e) = true) : False := by
  obtain ⟨tys, vars⟩ := e
  obtain ⟨-, c, ta, tb, rho, sub, ctx, gt, hp, ht⟩ := closure_checks hO h
  obtain ⟨_, _, _, _, _, _⟩ := P
  cases c <;> simp only [pair_expr, ne_eq, not_true_eq_false] at hp
  simp only [type_of] at ht
  cases ht

theorem inert_cases {b : Expr} (h : inert_expr b = true) :
    b = .Error ∨ ∃ w k, constVal b = some (w, k) := by
  cases b <;> simp only [inert_expr, Bool.false_eq_true] at h
  all_goals first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩

theorem const_typed (hO : O.Sound) (hT : O.Answered) {b : Expr} {w : Value} {k : Kind}
    (h : constVal b = some (w, k)) (Q : Program) (env : Env) :
    O.has_type Q env w (constTy b) = true := by
  refine hT.has_type_up hO ?_
  cases b <;> simp only [constVal, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    simp only [constTy, Oracle.rhsWith, prim_has_type]

open Classical in
/-- A function of a constant whose parameters are of the types `ts` type checks. -/
theorem const_admissible (hO : O.Sound) {b : Expr} {w : Value} {k : Kind}
    (h : constVal b = some (w, k)) {ps : List Param} {ts : List Ty}
    (hp : param_types ps = ts) (hts : erase_all ts = ts) {L : List LambdaEntry} :
    admissible O Ps L (.FunctionType ts (constTy b)) (.ClosureV ps b (.Env [] [])) = true := by
  have e := erase_subst_resolve_all hO [] (param_types ps)
  rw [Inox.Bridge.resolve_all_empty hO, hp, hts] at e
  have hcb : erase (constTy b) = constTy b := by cases b <;> rfl
  unfold admissible
  refine decide_eq_true ⟨.ClosureV ps b (.Env [] []), [], ?_⟩
  rw [Inox.Equivalent.eqv_refl, Bool.true_and]
  obtain ⟨_, _, _, _, _, _⟩ := Ps
  have ht : ∀ sub ctx, type_of (.Program ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) [] sub ctx b = some (constTy b) := by
    intro sub ctx
    cases b <;> simp only [constVal, reduceCtorEq] at h <;> simp only [type_of, constTy]
  have hpu : ∀ ss, pure_expr ss b = true := by
    intro ss; cases b <;> simp only [constVal, reduceCtorEq] at h <;> rfl
  have hrd : ∀ ss, reads_declared ss ps b = true := fun ss => reads_declared_of_closed (fun x => by
    cases b <;> simp only [constVal, reduceCtorEq] at h <;> rfl) ps
  simp only [instances_ok, erase, value_checks, no_type_bindings, hts, hcb, hp, e, hpu, hrd, Bool.true_and, decide_true,
    Bool.or_eq_true, decide_eq_true_eq]
  exact .inl ⟨[], by simp [ctx_bound, ctx_covers, captured_typed, declared_params, ht, is_type]⟩

open Classical in
/-- Where a function of a constant of the encoded program type checks at what the encoder makes of a
type of functions, a function of the type in the input relates to it. -/
theorem const_back (hO : O.Sound) (hT : O.Answered) {ts : List Ty} {u : Ty} {ks : List Kind}
    {k : Kind} (ht : erase (.FunctionType ts u) = .FunctionType ts u)
    (hty : S.cmpArgs ks = true → ArgTy S N (fun i T => T = T0 i) (.TupleType ts) (.tuple ks))
    (hk : ∀ b w k', constVal b = some (w, k') → u = constTy b → Rel O P N R E T0 S k w w)
    {ps : List Param} {b : Expr} {e : Env} (hb : inert_expr b = true)
    {L : List LambdaEntry}
    (h : admissible O P L (encTy N (.FunctionType ts u)) (.ClosureV ps b e) = true) :
    ∃ f, O.has_type Ps (.Env [] []) f (.FunctionType ts u) = true ∧
      Rel O P N R E T0 S (.fn ks k) f (.ClosureV ps b e) := by
  obtain ⟨tys, vars⟩ := e
  simp only [erase, Ty.FunctionType.injEq] at ht
  rw [encTy] at h
  rcases inert_cases hb with rfl | ⟨w, k', hw⟩
  · exact (error_checks hO h).elim
  obtain ⟨h1, h2⟩ := const_checks hO hw h
  rw [erase_enc, ht.2] at h2
  rw [erase_all_enc, ht.1] at h1
  have hu : u = constTy b := by
    cases b <;> simp only [constVal, reduceCtorEq] at hw <;> simp only [constTy] at h2 ⊢ <;>
      cases u <;> simp only [encTy, reduceCtorEq] at h2 ⊢
  have hrw := hk b w k' hw hu
  subst hu
  have hl : (param_ids ps).length = ts.length := by
    have := congrArg List.length h1
    rwa [erase_all_length, resolve_all_length hO, encTys_length, ← param_ids_types] at this
  obtain ⟨p1, p2⟩ := param_types_zip hl
  refine ⟨.ClosureV (zip_params (param_ids ps) ts) b (.Env [] []), ?_, .const hw hrw p2 ?_ fun hc => ?_⟩
  · refine (Inox.Lowered.has_type_fn hO hT).2 ⟨_, _, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [env_types, p1]
    · refine hT.detC (.function_has_type ..) _ (hT.step fun qa hqa => ?_)
      simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_empty hO]
      refine decide_eq_true ?_
      intro vs n r
      by_cases happ : apply_with O qa Ps true n (.ClosureV (zip_params (param_ids ps) ts) b (.Env [] []))
          vs = .Ok r
      · rw [← fapply_with] at happ
        obtain ⟨-, _, -, rfl⟩ := const_apply hw happ
        have q : ∀ env, qa (.has_type Ps env w (constTy b)) = true := fun env =>
          hqa.2 _ _ (hT.det hO (const_typed hO hT hw Ps env))
        have hcb : erase (constTy b) = constTy b := by cases b <;> rfl
        simp [q, hcb]
      · simp [happ]
    · refine hT.detC (.function_terminates ..) _ (hT.step fun qa hqa => ?_)
      obtain ⟨_, _, _, _, _, ft⟩ := Ps
      cases ft with
      | PartialFunctions => rfl
      | TotalFunctions =>
        simp only [Oracle.rhsWith, decide_eq_true_eq]
        intro vs
        by_cases hlen : vs.length = ts.length
        · obtain ⟨bs, hbs⟩ := Inox.Typing.bind_all_of_length (param_ids ps) vs (hlen.trans hl.symm)
          have e : ∀ Q, apply_with O qa Q true 1 (.ClosureV (zip_params (param_ids ps) ts) b (.Env [] [])) vs =
              .Ok w := fun Q => (fapply_with qa Q 1 _ vs).symm.trans
            (const_eval hw (by omega) (by rw [p2]; exact hbs))
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact .inr ⟨1, w, e _⟩
        · simp [hqa.2 _ _ ((Inox.Typing.have_types_len_det vs ts hlen).detC sq_equivalence hT.rhs_sq)]
    · refine hT.detC (.congruent ..) _ (hT.step fun qa hqa => ?_)
      simp only [Oracle.rhsWith, decide_eq_true_eq, env_types, p1, Inox.Bridge.resolve_all_empty hO, ht.1]
      intro vs ws
      by_cases h1 : vs.length = ts.length
      · by_cases h2 : ws.length = ts.length
        · have e : ∀ vs : List Value, vs.length = ts.length → apply_with O qa Ps true 1
              (.ClosureV (zip_params (param_ids ps) ts) b (.Env [] [])) vs = .Ok w := fun vs h => by
            obtain ⟨bs, hbs⟩ := Inox.Typing.bind_all_of_length (param_ids ps) vs (h.trans hl.symm)
            exact (fapply_with qa Ps 1 _ vs).symm.trans
              (const_eval hw (by omega) (by rw [p2]; exact hbs))
          have hq : ∀ m, same_upto_with O qa Ps m w w = true := by
            intro m
            rw [same_upto_with.eq_def]
            split
            · rfl
            · cases b <;> simp only [constVal, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hw <;>
                obtain ⟨rfl, -⟩ := hw <;>
                (simp only [decide_eq_true_eq]; exact ⟨0, by rw [hO.value_eq]; simp⟩)
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact .inr (.inr ⟨1, w, w, by simp [e vs h1, e ws h2, hq]⟩)
        · simp [hqa.2 _ _ ((Inox.Typing.have_types_len_det ws ts h2).detC sq_equivalence hT.rhs_sq)]
      · simp [hqa.2 _ _ ((Inox.Typing.have_types_len_det vs ts h1).detC sq_equivalence hT.rhs_sq)]
    · rw [env_types, Inox.Bridge.resolve_empty hO]
      have := const_admissible (O := O) (Ps := Ps) (L := O.lambdas Ps) hO hw p1 ht.1
      unfold admitted
      simp only [this, hb, Bool.true_or, Bool.and_self]
  · rw [p1, Inox.Bridge.resolve_all_empty hO, ht.1]
    exact h1
  · rw [p1, Inox.Bridge.resolve_empty hO]
    simp only [erase, ht.1]
    exact hty hc

end

end Inox.Encoded
