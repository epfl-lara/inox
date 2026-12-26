/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnBack
public import Inox.ExtCoherent
public import Inox.FnVars
public import Inox.PiTyping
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
# Whether a function that encodes one of the input is of a type of functions is determined

The oracle of an encoded program admits the encodings of the functions that the input admits, also of those that
are of no type of functions, as their values are of the type of results at some arguments only (`EncodesFn`).
Whether such an encoding is of what the encoder makes of a type of functions is determined where the bodies of
functions have no assumptions (`fn_enc_det`): its values at typed arguments don't depend on the answers, as they
are those of the function of the input (`enc_values`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

/-- The parameters of a dependent type of functions are bound to arguments of their number. -/
theorem bind_all_params : ∀ (ps : List Param) (vs : List Value), vs.length = (erase_params ps).length →
    ∃ bs, bind_all (param_ids ps) vs = .Ok bs
  | [], [], _ => ⟨[], rfl⟩
  | [], _ :: _, h | .Param _ _ :: _, [], h => by simp [erase_params] at h
  | .Param x _ :: ps, v :: vs, h => by
    obtain ⟨bs, hb⟩ := bind_all_params ps vs (by simpa [erase_params] using h)
    exact ⟨.Binding x v :: bs, by simp [param_ids, bind_all, hb]⟩

section
variable {O : Oracle} {Q : Program}

/-- A question is determined where any answers that agree with determination give its definition the same
truth. -/
theorem wfc_of (hT : O.Answered) {q : Question} (h : ∀ qa1 qa2, O.ConsistentC qa1 → O.ConsistentC qa2 →
    O.rhsWith qa1 q = true → O.rhsWith qa2 q = true) : O.WFC q :=
  ⟨_, hT.step fun qa hqa => Bool.eq_iff_iff.2 ⟨h qa O.answer hqa hT.consistentC, h O.answer qa hT.consistentC hqa⟩⟩

/-- Whether tuples of values are of a type without refinements is answered alike by any answers that agree with
determination, in any environment of no types. -/
theorem answer_have (hO : O.Sound) (hT : O.Answered) {As : List Ty} (hets : erase_all As = As)
    (hdet : TypeDet O Q (.TupleType As)) {qa : Question → Bool} (hqa : O.ConsistentC qa) (vars : List Binding)
    (vs : List Value) : qa (.have_types Q (.Env [] vars) vs As) = O.has_type Q (.Env [] []) (.TupleV vs) (.TupleType As) := by
  have he : erase (.TupleType As) = .TupleType As := by simp only [erase, hets]
  rw [wfc_answer hT hqa (hT.wfc_asked (r := .have_types Q (.Env [] vars) vs As)
    (fun qa => by simp only [Oracle.rhsWith]) (wfc_vars hO hT he Q [] vars _ (hdet (.TupleV vs)))),
    has_type_vars hO hT he Q [] vars]
  exact Bool.eq_iff_iff.2 (tupleV_iff hO hT).symm

/-- `answer_have` for the typing of a value. -/
theorem answer_typed (hO : O.Sound) (hT : O.Answered) {U : Ty} (heu : erase U = U) (hdu : TypeDet O Q U)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) (vars : List Binding) (r : Value) :
    qa (.has_type Q (.Env [] vars) r U) = O.has_type Q (.Env [] []) r U := by
  rw [wfc_answer hT hqa (wfc_vars hO hT heu Q [] vars _ (hdu r)), has_type_vars hO hT heu Q [] vars]
  rfl

open Classical in
/-- **Whether a function is congruent is determined** where the typing of its arguments is, and neither its values,
nor whether arguments or results are the same, depend on the answers. -/
theorem closure_congrDet (hO : O.Sound) (hT : O.Answered) {As : List Ty} {U : Ty} (hets : erase_all As = As)
    (hdet : TypeDet O Q (.TupleType As)) {ps : List Param} {b : Expr} {etys : List TypeBinding} {evars : List Binding}
    (hp : erase_all (O.resolve_all etys (param_types ps)) = As)
    (hval : ∀ vs, O.has_type Q (.Env [] []) (.TupleV vs) (.TupleType As) = true → ∀ qa1 qa2,
      O.ConsistentC qa1 → O.ConsistentC qa2 → ∀ n x,
        apply_with O qa1 Q true n (.ClosureV ps b (.Env etys evars)) vs = .Ok x →
          ∃ m, ∀ l, m ≤ l → apply_with O qa2 Q true l (.ClosureV ps b (.Env etys evars)) vs = .Ok x)
    (hsame : ∀ v w, O.has_type Q (.Env [] []) v (.TupleType As) = true →
      O.has_type Q (.Env [] []) w (.TupleType As) = true → ∀ qa, O.ConsistentC qa → ∀ d,
        same_upto_with O qa Q d v w = same_upto_with O O.answer Q d v w)
    (hres : ∀ v w, O.has_type Q (.Env [] []) v U = true → O.has_type Q (.Env [] []) w U = true →
      ∀ qa, O.ConsistentC qa → ∀ d, same_upto_with O qa Q d v w = same_upto_with O O.answer Q d v w)
    (res : ∀ qa, O.ConsistentC qa → ∀ vs n x, O.has_type Q (.Env [] []) (.TupleV vs) (.TupleType As) = true →
      apply_with O qa Q true n (.ClosureV ps b (.Env etys evars)) vs = .Ok x →
        O.has_type Q (.Env [] []) x U = true) :
    O.WFC (.congruent Q (.ClosureV ps b (.Env etys evars))) :=
  wfc_of hT fun qa1 qa2 h1 h2 h => by
    have hv0 := fun {qa} (hqa : O.ConsistentC qa) => answer_have hO hT hets hdet hqa
    simp only [Oracle.rhsWith] at h ⊢
    rw [decide_eq_true_iff] at h ⊢
    simp only [env_types, hp] at h ⊢
    intro vs ws
    have h := h vs ws
    rw [hv0 h1, hv0 h1] at h
    rw [hv0 h2, hv0 h2]
    cases tv : O.has_type Q (.Env [] []) (.TupleV vs) (.TupleType As) <;>
      cases tw : O.has_type Q (.Env [] []) (.TupleV ws) (.TupleType As) <;>
      simp only [Bool.false_and, Bool.and_false, Bool.not_false, Bool.true_or, Bool.true_and]
    simp only [tv, tw, Bool.true_and] at h
    by_cases h3 : ∀ n, all_same_upto_with O qa2 Q n vs ws = true
    · have h4 : ∀ n, all_same_upto_with O qa1 Q n vs ws = true := by
        have pos : ∀ n, 0 < n → all_same_upto_with O qa1 Q n vs ws = true := fun n hn => by
          rw [← same_upto_tuple hn, hsame _ _ tv tw qa1 h1, ← hsame _ _ tv tw qa2 h2, same_upto_tuple hn]
          exact h3 n
        intro n
        by_cases hn : 0 < n
        · exact pos n hn
        · exact all_same_nonpos (by omega) (all_same_length (pos 1 (by omega)))
      simp only [h3, h4, implies_true, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
      rcases h with hn | ⟨n, x, y, ⟨e1, e2⟩, hs⟩
      · refine .inl fun n x => ⟨fun e => ?_, fun e => ?_⟩
        · obtain ⟨m, e⟩ := hval vs tv qa2 qa1 h2 h1 n x e
          exact (hn m x).1 (e m (Int.le_refl m))
        · obtain ⟨m, e⟩ := hval ws tw qa2 qa1 h2 h1 n x e
          exact (hn m x).2 (e m (Int.le_refl m))
      · obtain ⟨m1, f1⟩ := hval vs tv qa1 qa2 h1 h2 n x e1
        obtain ⟨m2, f2⟩ := hval ws tw qa1 qa2 h1 h2 n y e2
        refine .inr ⟨max m1 m2, x, y, ⟨f1 _ (Int.le_max_left ..), f2 _ (Int.le_max_right ..)⟩, fun d => ?_⟩
        have t1 := res qa1 h1 vs n x tv e1
        have t2 := res qa1 h1 ws n y tw e2
        have hs := hs d
        rw [hres _ _ t1 t2 qa1 h1] at hs
        rw [hres _ _ t1 t2 qa2 h2]
        exact hs
    · simp [h3]

open Classical in
/-- **Whether a function is of a type of functions is determined**, in any program, also where the type has
refinements: where the typing of the arguments and of the results is, with the refinements and without, and neither
the values of the function at arguments of these types, nor whether arguments or results of the types without
refinements are the same, depend on the answers. -/
theorem closure_typeDet_ref (hO : O.Sound) (hT : O.Answered) {vars : List Binding} {ts : List Ty} {u : Ty}
    (hdet : TypeDet O Q (.TupleType (erase_all ts))) (hdu : TypeDet O Q (erase u))
    (hdet' : ∀ vs, O.WFC (.have_types Q (.Env [] vars) vs ts)) (hdu' : ∀ v, O.WFC (.has_type Q (.Env [] vars) v u))
    {f : Value}
    (hval : ∀ vs, O.has_type Q (.Env [] []) (.TupleV vs) (.TupleType (erase_all ts)) = true ∨
      O.have_types Q (.Env [] vars) vs ts = true → ∀ qa1 qa2,
      O.ConsistentC qa1 → O.ConsistentC qa2 → ∀ n x, apply_with O qa1 Q true n f vs = .Ok x →
        ∃ m, ∀ l, m ≤ l → apply_with O qa2 Q true l f vs = .Ok x)
    (hsame : ∀ v w, O.has_type Q (.Env [] []) v (.TupleType (erase_all ts)) = true →
      O.has_type Q (.Env [] []) w (.TupleType (erase_all ts)) = true → ∀ qa, O.ConsistentC qa → ∀ d,
        same_upto_with O qa Q d v w = same_upto_with O O.answer Q d v w)
    (hres : ∀ v w, O.has_type Q (.Env [] []) v (erase u) = true → O.has_type Q (.Env [] []) w (erase u) = true →
      ∀ qa, O.ConsistentC qa → ∀ d, same_upto_with O qa Q d v w = same_upto_with O O.answer Q d v w) :
    O.WFC (.has_type Q (.Env [] vars) f (.FunctionType ts u)) := by
  cases f with
  | ClosureV ps b env =>
  obtain ⟨etys, evars⟩ := env
  by_cases hp : erase_all (O.resolve_all etys (param_types ps)) = erase_all ts
  case neg =>
    exact Oracle.WFC.leaf fun qa qa' => by
      simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_all_empty hO, hp, decide_false, Bool.false_and]
  have ra := Inox.Bridge.resolve_all_empty hO
  have r0 := Inox.Bridge.resolve_empty hO
  have hets : erase (.TupleType (erase_all ts)) = .TupleType (erase_all ts) := by
    simp only [erase, erase_all_erase_all]
  have hv0 := fun {qa} (hqa : O.ConsistentC qa) => answer_have hO hT (erase_all_erase_all ts) hdet hqa
  have hu0 := fun {qa} (hqa : O.ConsistentC qa) => answer_typed hO hT (erase_erase u) hdu hqa
  have w1 : O.WFC (.function_has_type Q (.Env [] vars) (.ClosureV ps b (.Env etys evars)) ts u) :=
    wfc_of hT fun qa1 qa2 h1 h2 h => by
      simp only [Oracle.rhsWith, decide_eq_true_eq] at h ⊢
      simp only [env_types, env_vars, ra, r0] at h ⊢
      intro vs n r
      have h := h vs
      rw [hv0 h1, wfc_answer hT h1 (hdet' vs)] at h
      rw [hv0 h2, wfc_answer hT h2 (hdet' vs)]
      by_cases tv : O.has_type Q (.Env [] []) (.TupleV vs) (.TupleType (erase_all ts)) = true ∨
          O.have_types Q (.Env [] vars) vs ts = true
      · by_cases e : apply_with O qa2 Q true n (.ClosureV ps b (.Env etys evars)) vs = .Ok r
        · obtain ⟨m, e1⟩ := hval vs tv qa2 qa1 h2 h1 n r e
          have := h m r
          rw [e1 m (Int.le_refl m), hu0 h1, wfc_answer hT h1 (hdu' r)] at this
          rw [hu0 h2, wfc_answer hT h2 (hdu' r)]
          simpa [e] using this
        · simp [e]
      · obtain ⟨t1, t2⟩ := not_or.1 tv
        rw [Bool.not_eq_true] at t1 t2
        have t2 : O.answer (.have_types Q (.Env [] vars) vs ts) = false := t2
        simp [t1, t2]
  have w2 : O.WFC (.function_terminates Q (.Env [] vars) (.ClosureV ps b (.Env etys evars)) ts) :=
    wfc_of hT fun qa1 qa2 h1 h2 h => by
      have d1 := fun vs => wfc_answer hT h1 (hdet' vs)
      have d2 := fun vs => wfc_answer hT h2 (hdet' vs)
      clear w1 hv0 hu0 hdet hdet' hdu hdu' hsame hres
      obtain ⟨_, _, _, _, _, ft⟩ := Q
      cases ft with
      | PartialFunctions => simp only [Oracle.rhsWith]
      | TotalFunctions =>
        simp only [Oracle.rhsWith, decide_eq_true_eq] at h ⊢
        intro vs
        have h := h vs
        rw [d1] at h
        rw [d2]
        cases tv : O.answer (.have_types _ (.Env [] vars) vs ts) with
        | false => simp
        | true =>
          simp only [tv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h ⊢
          obtain ⟨n, r, e⟩ := h
          obtain ⟨m, e⟩ := hval vs (.inr tv) qa1 qa2 h1 h2 n r e
          exact ⟨m, r, e m (Int.le_refl m)⟩
  have w3 : O.function_has_type Q (.Env [] vars) (.ClosureV ps b (.Env etys evars)) ts u = true →
      O.WFC (.congruent Q (.ClosureV ps b (.Env etys evars))) := fun hty =>
    closure_congrDet hO hT (erase_all_erase_all ts) hdet hp (fun vs tv => hval vs (.inl tv)) hsame hres
      fun qa hqa vs n x tv e => by
        rw [has_type_vars hO hT hets Q [] vars] at tv
        have := (Inox.Joined.fht_with hO hT hty hqa e).1 (by
          simpa only [env_types, env_vars, ra] using (tupleV_iff hO hT).1 tv)
        rw [has_type_vars hO hT (erase_erase u) Q [] vars]
        simpa only [env_types, env_vars, r0] using this
  refine wfc_of hT fun qa1 qa2 h1 h2 h => ?_
  simp only [Oracle.rhsWith, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ := h
  rw [wfc_answer hT h1 w1] at h4
  rw [wfc_answer hT h1 w2] at h5
  rw [wfc_answer hT h1 (w3 h4)] at h6
  rw [wfc_answer hT h2 w1, wfc_answer hT h2 w2, wfc_answer hT h2 (w3 h4)]
  exact ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩
  | _ => exact Oracle.WFC.leaf fun qa qa' => by simp only [Oracle.rhsWith]

open Classical in
/-- `closure_typeDet_ref` for a dependent type of functions, where the typing of the results is determined in the
environments that bind the parameters to typed arguments. -/
theorem closure_typeDet_pi (hO : O.Sound) (hT : O.Answered) {vars : List Binding} {ps : List Param} {u : Ty}
    (hdet : TypeDet O Q (.TupleType (erase_params ps))) (hdu : TypeDet O Q (erase u))
    (hdet' : ∀ vs, O.WFC (.params_have_types Q (.Env [] vars) vs ps))
    (hdu' : ∀ vs bs, O.params_have_types Q (.Env [] vars) vs ps = true → bind_all (param_ids ps) vs = .Ok bs →
      ∀ v, O.WFC (.has_type Q (.Env [] (append_env bs vars)) v u)) {f : Value}
    (hval : ∀ vs, O.has_type Q (.Env [] []) (.TupleV vs) (.TupleType (erase_params ps)) = true ∨
      O.params_have_types Q (.Env [] vars) vs ps = true → ∀ qa1 qa2,
      O.ConsistentC qa1 → O.ConsistentC qa2 → ∀ n x, apply_with O qa1 Q true n f vs = .Ok x →
        ∃ m, ∀ l, m ≤ l → apply_with O qa2 Q true l f vs = .Ok x)
    (hsame : ∀ v w, O.has_type Q (.Env [] []) v (.TupleType (erase_params ps)) = true →
      O.has_type Q (.Env [] []) w (.TupleType (erase_params ps)) = true → ∀ qa, O.ConsistentC qa → ∀ d,
        same_upto_with O qa Q d v w = same_upto_with O O.answer Q d v w)
    (hres : ∀ v w, O.has_type Q (.Env [] []) v (erase u) = true → O.has_type Q (.Env [] []) w (erase u) = true →
      ∀ qa, O.ConsistentC qa → ∀ d, same_upto_with O qa Q d v w = same_upto_with O O.answer Q d v w) :
    O.WFC (.has_type Q (.Env [] vars) f (.PiType ps u)) := by
  cases f with
  | ClosureV ps0 b env =>
  obtain ⟨etys, evars⟩ := env
  by_cases hp : erase_all (O.resolve_all etys (param_types ps0)) = erase_params ps
  case neg =>
    exact Oracle.WFC.leaf fun qa qa' => by
      simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_params_empty hO, hp, decide_false, Bool.false_and]
  have ra := Inox.Bridge.resolve_params_empty hO
  have r0 := Inox.Bridge.resolve_empty hO
  have hets := erase_all_erase_params ps
  have het : erase (.TupleType (erase_params ps)) = .TupleType (erase_params ps) := by simp only [erase, hets]
  have hv0 := fun {qa} (hqa : O.ConsistentC qa) => answer_have hO hT hets hdet hqa
  have hu0 := fun {qa} (hqa : O.ConsistentC qa) => answer_typed hO hT (erase_erase u) hdu hqa
  have w1 : O.WFC (.pi_has_type Q (.Env [] vars) (.ClosureV ps0 b (.Env etys evars)) ps u) :=
    wfc_of hT fun qa1 qa2 h1 h2 h => by
      simp only [Oracle.rhsWith, decide_eq_true_eq] at h ⊢
      simp only [env_types, env_vars, ra, r0] at h ⊢
      intro vs n r bs
      have h := fun m => h vs m r bs
      rw [hv0 h1, wfc_answer hT h1 (hdet' vs)] at h
      rw [hv0 h2, wfc_answer hT h2 (hdet' vs)]
      by_cases hb : bind_all (param_ids ps) vs = .Ok bs
      swap
      · simp [hb]
      by_cases tv : O.has_type Q (.Env [] []) (.TupleV vs) (.TupleType (erase_params ps)) = true ∨
          O.params_have_types Q (.Env [] vars) vs ps = true
      · by_cases e : apply_with O qa2 Q true n (.ClosureV ps0 b (.Env etys evars)) vs = .Ok r
        · obtain ⟨m, e1⟩ := hval vs tv qa2 qa1 h2 h1 n r e
          have := h m
          rw [e1 m (Int.le_refl m), hu0 h1] at this
          rw [hu0 h2]
          cases tp : O.answer (.params_have_types Q (.Env [] vars) vs ps) with
          | false => simpa [e, hb, tp] using this
          | true =>
            have w := hdu' vs bs tp hb r
            rw [wfc_answer hT h1 w] at this
            rw [wfc_answer hT h2 w]
            simpa [e, hb, tp] using this
        · simp [e]
      · obtain ⟨t1, t2⟩ := not_or.1 tv
        rw [Bool.not_eq_true] at t1 t2
        have t2 : O.answer (.params_have_types Q (.Env [] vars) vs ps) = false := t2
        simp [t1, t2]
  have w2 : O.WFC (.pi_terminates Q (.Env [] vars) (.ClosureV ps0 b (.Env etys evars)) ps) :=
    wfc_of hT fun qa1 qa2 h1 h2 h => by
      have d1 := fun vs => wfc_answer hT h1 (hdet' vs)
      have d2 := fun vs => wfc_answer hT h2 (hdet' vs)
      clear w1 hv0 hu0 hdet hdet' hdu hdu' hsame hres
      obtain ⟨_, _, _, _, _, ft⟩ := Q
      cases ft with
      | PartialFunctions => simp only [Oracle.rhsWith]
      | TotalFunctions =>
        simp only [Oracle.rhsWith, decide_eq_true_eq] at h ⊢
        intro vs
        have h := h vs
        rw [d1] at h
        rw [d2]
        cases tv : O.answer (.params_have_types _ (.Env [] vars) vs ps) with
        | false => simp
        | true =>
          simp only [tv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h ⊢
          obtain ⟨n, r, e⟩ := h
          obtain ⟨m, e⟩ := hval vs (.inr tv) qa1 qa2 h1 h2 n r e
          exact ⟨m, r, e m (Int.le_refl m)⟩
  have w3 : O.pi_has_type Q (.Env [] vars) (.ClosureV ps0 b (.Env etys evars)) ps u = true →
      O.WFC (.congruent Q (.ClosureV ps0 b (.Env etys evars))) := fun hty =>
    closure_congrDet hO hT hets hdet hp (fun vs tv => hval vs (.inl tv)) hsame hres
      fun qa hqa vs n x tv e => by
        obtain ⟨bs, hbs⟩ := bind_all_params ps vs
          (Inox.Typing.have_types_length hO vs _ ((tupleV_iff hO hT).1 tv))
        rw [has_type_vars hO hT het Q [] vars] at tv
        have := (Inox.Joined.pht_with hO hT hty hqa hbs e).1 (by
          simpa only [env_types, env_vars, ra] using (tupleV_iff hO hT).1 tv)
        rw [has_type_vars hO hT (erase_erase u) Q [] vars]
        simpa only [env_types, env_vars, r0] using this
  refine wfc_of hT fun qa1 qa2 h1 h2 h => ?_
  simp only [Oracle.rhsWith, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ := h
  rw [wfc_answer hT h1 w1] at h4
  rw [wfc_answer hT h1 w2] at h5
  rw [wfc_answer hT h1 (w3 h4)] at h6
  rw [wfc_answer hT h2 w1, wfc_answer hT h2 w2, wfc_answer hT h2 (w3 h4)]
  exact ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩
  | _ => exact Oracle.WFC.leaf fun qa qa' => by simp only [Oracle.rhsWith]

/-- `closure_typeDet_ref` at types without refinements. -/
theorem closure_typeDet (hO : O.Sound) (hT : O.Answered) {ts : List Ty} {u : Ty} (hets : erase_all ts = ts)
    (heu : erase u = u) (hdet : TypeDet O Q (.TupleType ts)) (hdu : TypeDet O Q u) {f : Value}
    (hval : ∀ vs, O.has_type Q (.Env [] []) (.TupleV vs) (.TupleType ts) = true → ∀ qa1 qa2, O.ConsistentC qa1 →
      O.ConsistentC qa2 → ∀ n x, apply_with O qa1 Q true n f vs = .Ok x →
        ∃ m, ∀ l, m ≤ l → apply_with O qa2 Q true l f vs = .Ok x)
    (hsame : ∀ v w, O.has_type Q (.Env [] []) v (.TupleType ts) = true →
      O.has_type Q (.Env [] []) w (.TupleType ts) = true → ∀ qa, O.ConsistentC qa → ∀ d,
        same_upto_with O qa Q d v w = same_upto_with O O.answer Q d v w)
    (hres : ∀ v w, O.has_type Q (.Env [] []) v u = true → O.has_type Q (.Env [] []) w u = true → ∀ qa,
      O.ConsistentC qa → ∀ d, same_upto_with O qa Q d v w = same_upto_with O O.answer Q d v w) :
    O.WFC (.has_type Q (.Env [] []) f (.FunctionType ts u)) :=
  closure_typeDet_ref hO hT (by rwa [hets]) (by rwa [heu])
    (fun vs => hT.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (hdet (.TupleV vs))) hdu
    (fun vs hv => hval vs (by rw [hets] at hv; exact hv.elim id (tupleV_iff hO hT).2)) (by rwa [hets]) (by rwa [heu])

/-- A function of a type of functions whose parameters have no refinements is of the type without the refinements of
its results. -/
theorem typed_erase_result (hO : O.Sound) (hT : O.Answered) {vars : List Binding} {f : Value} {ts : List Ty} {u : Ty}
    (hets : erase_all ts = ts) (h : O.has_type Q (.Env [] vars) f (.FunctionType ts u) = true) :
    O.has_type Q (.Env [] vars) f (.FunctionType ts (erase u)) = true := by
  have hd := hT.det hO (q := .has_type Q (.Env [] vars) f (.FunctionType ts u)) h
  refine hT.detC (.has_type Q (.Env [] vars) f (.FunctionType ts (erase u))) true (hT.step fun qa hqa => ?_)
  have h1 := hd.rhs hqa
  cases f with
  | ClosureV ps b e =>
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h1 ⊢
    obtain ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ := h1
    refine ⟨⟨h3, ?_⟩, ⟨h5, h6⟩, ?_⟩
    · have ht := (fn_parts hO hT h).2.1
      have hd := hT.det hO (q := .function_has_type Q (.Env [] vars) (.ClosureV ps b e) ts u) ht
      refine hqa.2 _ _ (hT.step fun qa hqa => ?_)
      have h1 := hd.rhs hqa
      simp only [Oracle.rhsWith, decide_eq_true_eq] at h1 ⊢
      simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO, Inox.Bridge.resolve_empty hO, hets,
        erase_erase] at h1 ⊢
      intro vs n r
      have := h1 vs n r
      simp only [Bool.or_eq_true, Bool.and_eq_true] at this ⊢
      exact this.imp id fun h => ⟨h.1, h.1⟩
    · simp only [env_types, Inox.Bridge.resolve_empty hO] at h7 ⊢
      rwa [admitted_erase (u := .FunctionType ts u) (by simp only [erase, erase_erase])]
  | _ => simp [Oracle.rhsWith] at h1

end

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}
  (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (ht : S.totalFns = true) (hR : O.Respects) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hA : S.asms = false)
include hB hSo hF ht hR hFt hA

/-- The values of the encoding of a function of the input at encodings don't depend on the answers. -/
theorem enc_values {ks : List Kind} {k : Kind} {f f' : Value} (hf : RelE O P N R E T0 S (.fn ks k) f f')
    {vs vs' : List Value} (hv : RelE O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
    {qa1 qa2 : Question → Bool} (h1 : O.ConsistentC qa1) (h2 : O.ConsistentC qa2) {n : Int} {x : Value}
    (e : apply_with O qa1 P true n f' vs' = .Ok x) :
    ∃ m, ∀ l, m ≤ l → apply_with O qa2 P true l f' vs' = .Ok x := by
  have hO := hB.sound
  obtain ⟨g', hg, hfe⟩ := hf
  obtain ⟨_, ws', e1, hr', hve⟩ := relE_of_tuple hv
  cases e1
  obtain ⟨m, y, e1⟩ := apply_backE hB hSo hF ht hR hg hfe hr' hve h1 (.inl hA) e
  obtain ⟨m2, _, x2, -, -, e2⟩ := apply_fwdE hB hSo hF ht hR (fun h _ => by simp [hA] at h) hFt hg hfe hr' hve h2 e1
  have f1 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_left n m2) _ vs').ok (h1.apply_hopeful e)
  have f2 := h2.apply_hopeful (e2 _ (Int.le_max_right n m2))
  rw [f1] at f2
  cases f2
  exact ⟨m2, e2⟩

omit hFt in
/-- The values of a function of the input that has an encoding don't depend on the answers at arguments that are
equivalent to ones that have encodings. -/
theorem inp_values {ks : List Kind} {k : Kind} {f f' : Value} (hf : RelE O P N R E T0 S (.fn ks k) f f')
    {vs xs vs' : List Value} (hvs : equiv_values vs xs = true)
    (hv : RelE O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV vs'))
    {qa1 qa2 : Question → Bool} (h1 : O.ConsistentC qa1) (h2 : O.ConsistentC qa2) {n : Int} {x : Value}
    (e : apply_with O qa1 Ps true n f vs = .Ok x) :
    ∃ m, ∀ l, m ≤ l → apply_with O qa2 Ps true l f vs = .Ok x := by
  have hO := hB.sound
  obtain ⟨g', hg, -⟩ := hf
  obtain ⟨_, ws', e1, hr', -⟩ := relE_of_tuple hv
  cases e1
  obtain ⟨x1, e1, -⟩ := (Inox.QEquiv.apply_rr' hR h1.1 (P := Ps) (gd := true)
    (Inox.Equivalent.eqv_refl f) hvs n).ok e
  obtain ⟨x', m, -, e2⟩ := apply_fwd_asm hB hSo hF ht hg hr' (qa := qa1) (qa' := O.answer)
    (fun ha => by rw [hA] at ha; cases ha) e1
  obtain ⟨y, m2, ey, -⟩ := apply_back hB hSo hF ⟨ht, hA⟩ hg hr' qa2 O.answer e2
  obtain ⟨y1, e3, -⟩ := (Inox.QEquiv.apply_rr' hR h2.1 (P := Ps) (gd := true)
    (Inox.Equivalent.eqv_refl f) (Inox.Equivalent.values_symm' hvs) m2).ok ey
  have f1 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_left n m2) _ vs).ok (h1.apply_hopeful e)
  have f2 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_right n m2) _ vs).ok (h2.apply_hopeful e3)
  rw [f1] at f2
  cases f2
  exact ⟨m2, fun l hl => (Inox.BridgeWith.apply_mono_all hO hl _ vs).ok e3⟩

/-- **Whether the encoding of a function of the input is of what the encoder makes of a type of functions is
determined**, whether the function is of the type or not, where the values of the types of its parameters and
results correspond. -/
theorem fn_enc_det {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (he : erase (.FunctionType ts u) = .FunctionType ts u)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hu : EncAlike O Ps P N R E T0 S u k)
    (hsa : SameTy O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hsu : SameTy O Ps P N R E T0 S u k)
    {f f' : Value} (hf : RelE O P N R E T0 S (.fn ks k) f f') :
    O.WFC (.has_type P (.Env [] []) f' (encTy N (.FunctionType ts u))) := by
  have hO := hB.sound
  have hT := hB.typing
  simp only [erase, Ty.FunctionType.injEq] at he
  have al := hargs [] []
  -- typed values of the encoded program are the same whatever the answers
  have same : ∀ {t k}, ArgAlike O Ps P N R E T0 S t k → SameTy O Ps P N R E T0 S t k → ∀ v w,
      O.has_type P (.Env [] []) v (encTy N t) = true → O.has_type P (.Env [] []) w (encTy N t) = true → ∀ qa,
      O.ConsistentC qa → ∀ d, same_upto_with O qa P d v w = same_upto_with O O.answer P d v w := by
    intro t k h hs v w hv hw qa hqa d
    obtain ⟨a, ha, ⟨⟨a', ra, ea⟩, -⟩, -⟩ := (h [] []).back _ hv
    obtain ⟨b, hb, ⟨⟨b', rb, eb⟩, -⟩, -⟩ := (h [] []).back _ hw
    have := (hs _ _ _ _ ra rb ha hb).ev hO hR ea eb
    rw [← this qa hqa d, ← this _ hT.consistentC d]
  have s1 := same hargs hsa
  simp only [encTy] at al s1 ⊢
  refine closure_typeDet hO hT (by rw [erase_all_enc, he.1]) (by rw [erase_enc, he.2]) al.wf (hu [] []).wf
    (fun vs' hv qa1 qa2 h1 h2 n x e => ?_) s1 (same (hu.arg hT) hsu)
  obtain ⟨v, -, ⟨hr, -⟩, -⟩ := al.back _ hv
  obtain ⟨vs, _, rfl, -⟩ := rel_tuple_inv hr.choose_spec.1 rfl
  exact enc_values hB hSo hF ht hR hFt hA hf hr h1 h2 e

end

end Inox.Encoded
