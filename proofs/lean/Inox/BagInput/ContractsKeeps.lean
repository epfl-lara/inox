/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.ContractsBags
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
# The contracts of encoded functions whose results have bags

The results of a function of the encoded program are of the encodings of the types of compared
arguments that the input gives its results (`resBase_pair`), where they type check in the encoded
program. They do where evaluation keeps closures admissible there (`Keeps`), at arguments that type
check, and the closure of the function does (`keeps_result`, from `keepsCheck`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- A closure of a pure body without an environment that type checks at `.FunctionType ts u` checks at
this type. -/
theorem value_checks_closed {O : Oracle} {P : Program} {gt : List Inst} {L : List LambdaEntry}
    {ts : List Ty} {u : Ty} {qs : List Param} {b : Expr} (hts : erase_all ts = ts) (hu : erase u = u)
    (hq : erase_all (param_types qs) = ts) (hp : pure_expr (program_sorts P) b = true)
    (hrd : reads_declared (program_sorts P) qs b = true)
    (hT : type_of P gt [] (zip_params (param_ids qs) ts) b = some u) :
    value_checks O P gt L (.FunctionType ts u) (.ClosureV qs b (.Env [] [])) = true := by
  rw [value_checks]
  classical
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, env_subst, subst_nils, hq, hts, true_and]
  refine .inl ⟨⟨⟨hp, hrd⟩, by simp [no_type_bindings]⟩, ⟨[], ?_⟩⟩
  simp [ctx_bound, ctx_covers, declared_params, captured_typed, QEquiv.append_params_nil', hT,
    is_type, hu]

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-! ## Admissible values -/

/-- A value of an erased type in an environment is of it in any environment of the same types. -/
theorem typed_erase_env (hT : O.Answered) {Q : Program} {T : Ty} {vars vars' : List Binding} {v : Value}
    (h : O.has_type Q (.Env [] vars) v (erase T) = true) :
    O.has_type Q (.Env [] vars') v (erase T) = true := by
  have := hT.respecting _ _ (.inr (.step (.has_type (Inox.Equivalent.eqv_refl v)
    ⟨[], [], vars, vars', [], rfl, rfl, [], Inox.QEquiv.closedN_erase T [], fun x y qs h hm => by
      simp only [pair_var, Option.some.injEq] at h
      subst h
      exact absurd (hm (.IdPair x y) List.mem_cons_self) (by simp)⟩)) :
    QEquiv.SQ (.has_type Q (.Env [] vars) v (erase T)) (.has_type Q (.Env [] vars') v (erase T)))
  simp only [Oracle.answer] at this
  rw [← this]; exact h

open Classical in
theorem admissible_eqv {L : List LambdaEntry} {t : Ty} {v w : Value} (h : equiv_value v w = true)
    (ha : admissible O P L t w = true) : admissible O P L t v = true := by
  unfold admissible at ha ⊢
  obtain ⟨w', gt, hg⟩ := of_decide_eq_true ha
  simp only [Bool.and_eq_true] at hg
  exact decide_eq_true ⟨w', gt, by simp [Inox.Equivalent.eqv_trans h hg.1, hg.2.1, hg.2.2]⟩

/-! ## The arguments and the closures of encoded functions -/

/-- A value of a type of `RefsEnc` is of its erasure, where the bases have no refinements. -/
theorem refsEnc_erase (hO : O.Sound) (hTW : O.Answered) {Te : Nat → Ty → Prop}
    {Bs : Ty → Ty → Kind → Prop} {Γ : Id → Option Kind} {k : Kind} {u : Bool}
    (hBe : ∀ T T', Bs T T' k → erase T' = T') {Q : Program} {env : Env} {v : Value} :
    ∀ {U U' : Ty}, RefsEnc N S Te Bs Γ k u U U' → O.has_type Q env v U' = true →
      O.has_type Q env v (erase U') = true
  | _, _, .base h, hv => by rw [hBe _ _ h]; exact hv
  | _, _, .ref h _, hv => by
    rw [erase_refinement]
    exact refsEnc_erase hO hTW hBe h ((has_type_ref_iff hO hTW).1 hv).1

/-- The arguments of encoded parameters (`ParamsEnc`) are a tuple of the erasures of their types. -/
theorem paramsEnc_tuple (hO : O.Sound) (hTW : O.Answered) {Te : Nat → Ty → Prop}
    {Bs : Ty → Ty → Kind → Prop} {u : Bool} (hBe : ∀ T T' k, Bs T T' k → erase T' = T') :
    ∀ {Γ : Id → Option Kind} {ps ps' : List Param} {ks : List Kind}, ParamsEnc N S Te Bs u Γ ps ps' ks →
      ∀ {vars : List Binding} {vs' : List Value},
      Inox.Lowered.ParamsTyped O P (.Env [] vars) vs' ps' →
      O.has_type P (.Env [] []) (.TupleV vs') (.TupleType (erase_all (param_types ps'))) = true
  | _, _, _, _, .nil, _, [], _ => by
    simp only [param_types, erase_all]
    exact (nil_typed hO _ _ _).2.2 rfl
  | _, _, _, _, .nil, _, _ :: _, h => h.elim
  | _, _, _, _, .cons h hr, _, v :: vs, hp => by
    simp only [Inox.Lowered.ParamsTyped, env_bind] at hp
    simp only [param_types, erase_all]
    exact (tuple_cons_iff hO hTW).2 ⟨v, vs, rfl,
      typed_erase_env hTW (refsEnc_erase hO hTW (fun T T' hb => hBe T T' _ hb) h hp.1),
      paramsEnc_tuple hO hTW hBe hr hp.2⟩
  | _, _, _, _, .cons _ _, _, [], hp => hp.elim

/-- **The results of an encoded function are admissible** where evaluation keeps closures admissible
(`Keeps`), at arguments of its parameters, which encode those of a function of the input
(`ParamsEnc`), where its body is pure and of the type of its result without refinements, and the
parameters without refinements are of `plain`. -/
theorem keeps_result {plain : Ty → Prop} (hO : O.Sound) (hTW : O.Answered)
    (hK : Keeps O P plain) {c c' : Contract} {Te : Nat → Ty → Prop} {Bs : Ty → Ty → Kind → Prop}
    {u : Bool} {Γ : Id → Option Kind} {ks : List Kind} (hBe : ∀ T T' k, Bs T T' k → erase T' = T')
    (hpe : ParamsEnc N S Te Bs u Γ c.ps c'.ps ks)
    (hq : erase_all (param_types (encParams N c.ps)) = erase_all (param_types c'.ps))
    (hpl : plain (.TupleType (erase_all (param_types c'.ps))))
    (hp : pure_expr (program_sorts P) c'.body = true)
    (hrd : reads_declared (program_sorts P) (encParams N c.ps) c'.body = true)
    (hty : type_of P [] [] (zip_params (param_ids c.ps) (erase_all (param_types c'.ps))) c'.body =
      some (erase c'.U)) :
    ∀ vs' n r', Inox.Lowered.ParamsTyped O P (.Env [] []) vs' c'.ps →
      apply O P true n (.ClosureV (encParams N c.ps) c'.body (.Env [] [])) vs' = .Ok r' →
      admissible O P (O.lambdas P) c'.U r' = true := by
  intro vs' n r' hv hr
  have hts := erase_all_erase_all (param_types c'.ps)
  have hcl : admissible O P (O.lambdas P) (.FunctionType (erase_all (param_types c'.ps)) (erase c'.U))
      (.ClosureV (encParams N c.ps) c'.body (.Env [] [])) = true := by
    classical
    unfold admissible
    refine decide_eq_true ⟨.ClosureV (encParams N c.ps) c'.body (.Env [] []), [], ?_⟩
    have := value_checks_closed (O := O) (gt := []) (L := O.lambdas P) hts (erase_erase _) hq hp hrd
      (by rw [param_ids_encParams]; exact hty)
    simp only [erase, hts, erase_erase, Inox.Equivalent.eqv_refl, instances_ok, Bool.true_and]
    exact this
  have ha : admissible O P (O.lambdas P) (.TupleType (erase_all (param_types c'.ps))) (.TupleV vs') = true :=
    hK.typed _ (by simp only [erase, hts]) hpl [] _ (paramsEnc_tuple hO hTW hBe hpe hv)
  have := hK.apply _ _ _ _ hcl ha O.answer hTW.consistentC n r' (by rw [apply_with_answer']; exact hr)
  rwa [admissible_erase (u := c'.U) (erase_erase _)] at this

/-! ## The bases of the types of results -/

/-- The bases of the types of results: those of `PureBase`, those of `ArgBase` whose bags hold
elements of `OwnedC`, and types without refinements whose values have encodings (`EncPos`) and are all tidy. -/
def ResBase (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Te : Nat → Ty → Prop) (T T' : Ty)
    (k : Kind) : Prop :=
  PureBase S T T' k ∨ (ArgBase S N Te T T' k ∧ PartsOf (PartsC O Ps P N R T0 S Te) T) ∨
    (erase T = T ∧ T' = encTy N T ∧ EncPos O Ps P N R E T0 S T k ∧ tidyFree (keptAt N S) T = true)

theorem plain_post {T : Ty} (he : erase T = T) (b : Expr) : postBody T b = b ∧ postBody (encTy N T) b = b := by
  have he' : erase (encTy N T) = encTy N T := by rw [erase_enc, he]
  generalize encTy N T = T' at he'
  refine ⟨?_, ?_⟩
  · cases T with
    | RefinementType y t q => exact absurd he (erase_ne _ _ _ _)
    | _ => rfl
  · cases T' with
    | RefinementType y t q => exact absurd he' (erase_ne _ _ _ _)
    | _ => rfl

theorem resBase_post {Te : Nat → Ty → Prop} :
    ∀ T T' k, ResBase O Ps P N R E T0 S Te T T' k → ∀ b, postBody T b = b ∧ postBody T' b = b
  | T, T', k, .inl h, b => pureBase_post T T' k h b
  | _, _, _, .inr (.inl ⟨⟨_, he, rfl⟩, _⟩), b => plain_post he b
  | _, _, _, .inr (.inr ⟨he, rfl, _⟩), b => plain_post he b

/-- The values of the encoded program of the bases of `ResBase` that relate to values of the input of
these types and are equivalent to admissible ones are of their types, where elements of the types
of quantifiers are where they are admissible (`he`). -/
theorem resBase_pair (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
    (hTW : O.Answered) {Te : Nat → Ty → Prop} (hTe : TysAt O N S.quant Te T0 [] []) :
    ∀ T T' k vars vars' v v' w, ResBase O Ps P N R E T0 S Te T T' k → Rel O P N R E T0 S k v v' →
      equiv_value v' w = true → admissible O P (O.lambdas P) T' w = true →
      O.has_type Ps (.Env [] vars) v T = true → O.has_type P (.Env [] vars') v' T' = true
  | T, T', k, vars, vars', v, v', _, .inl h, hr, _, _, hv => pureBase_pair hB hSo hF T T' k vars vars' v v' h hr hv
  | T, _, k, vars, vars', v, v', w, .inr (.inl ⟨⟨h, he', rfl⟩, ho⟩), hr, hw, ha, hv => by
    have hO := hB.sound
    have a := arg_pairC hB hSo hF.2.2.2 hTe h ho
    simp only [Inox.Bridge.resolve_empty hO, erase_enc, he'] at a
    obtain ⟨gt, L, w', hw', hc⟩ := admissible_checks ha
    rw [erase_enc, he'] at hc
    exact a gt vars vars' v v' hr hv (by
      rw [Inox.Bridge.resolve_empty hO, erase_enc, he']
      exact ⟨L, w', Inox.Equivalent.eqv_trans hw hw', hc⟩)
  | T, _, k, vars, vars', v, v', w, .inr (.inr ⟨_, rfl, hp, htf⟩), hr, hw, ha, hv => by
    have := hp.pair vars vars' v w ⟨⟨v', hr, hw⟩, ha⟩ (.free htf) hv
    rwa [← has_type_varsEV hTW (varsEV_refl vars') hw] at this

/-! ## The contracts that the encoded input keeps -/

/-- What the contracts whose results have bags or functions take of the encoded program `P`: evaluation keeps
closures admissible there (`Keeps`), at the encodings of the types of compared arguments whose bags
hold elements of `OwnedC`, the elements of `own` are of `OwnedC`, the elements of the types of
quantifiers are of their types where they are admissible. -/
structure ResKeeps (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (T0 : Nat → Ty) (S : Sig) (Te : Nat → Ty → Prop) (plain : Ty → Prop) : Prop where
  keeps : Keeps O P plain
  plain : ∀ t k, ArgTy S N Te t k → erase t = t → plain (encTy N t)

end

section
variable {O : Oracle}

/-- The bases of `bagBaseCheck` are of `ResBase`. -/
theorem bagBaseCheck_sound {C : Coverage} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)}
    {ta : Id → List Ty → Bool} {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)}
    {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool} (hX : C.sig.sig.Extends ek fa ta qt fu fl tot fe un lt et ky er) {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
    (hown : ∀ i ∈ C.own, OwnedC O P C.names R T0 i)
    (hprs : ∀ i ∈ C.pairs, PairE O Ps P C.names R T0 (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) i) :
    ∀ T T' k, bagBaseCheck C T T' k = true →
      ResBase O Ps P C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) (TeOf C.elems) T T' k := by
  intro T T' k h
  simp only [bagBaseCheck, Bool.and_eq_true] at h
  exact .inr (.inl ⟨argBaseCheck_sound hX T T' k h.1, partsCheck_sound hown hprs _ (Nat.lt_succ_self _) h.2⟩)

/-- **The contracts that the encoded input keeps hold** where those of the input do: each is that of a
contract of the input (`contract_enc_core`). Those of the bases of `rb` take `ResKeeps`, and that these
are of `ResBase`. -/
theorem keepContract_holds {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id}
    {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool}
    {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool}
    (hX : C.sig.sig.Extends ek fa ta qt fu fl tot fe un lt et ky er)
    (hB : Base O R0.program Re.program C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) inv bi eq b1 b2)
    (hSo : (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er).Ok)
    (hF : Funs O R0.program Re.program C.names T0 (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er)) (hR : O.Respects) (hTW : O.Answered)
    (hTe : TysAt O C.names qt (TeOf C.elems) T0 [] []) {rb : Option (Ty → Ty → Kind → Bool)}
    (hK : ∀ b, rb = some b → ∃ plain, ResKeeps O R0.program Re.program C.names R T0
      (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) (TeOf C.elems) plain ∧
      ∀ T T' k, b T T' k = true → ResBase O R0.program Re.program C.names R E T0
        (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) (TeOf C.elems) T T' k)
    (hR0 : R0.ContractsHold O) {c' : Contract}
    (hk : keepContract C R0 Re rb c' = true) : ContractAt O Re.program Re.total c' [] := by
  simp only [keepContract, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.any_eq_true,
    beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨htf, has⟩, htot⟩, hc0'⟩, harg⟩, c, hc, h⟩ := hk
  obtain ⟨⟨⟨⟨⟨⟨hf, hc0⟩, hids⟩, hlS⟩, hlP⟩, hnb⟩, hm⟩ := h
  split at hm
  · next ks k hfun =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hm
    obtain ⟨⟨⟨htf1, hcmp⟩, hpc⟩, hrc⟩ := hm
    obtain ⟨f, tps, ps, U, b⟩ := c
    obtain ⟨f', tps', ps', U', b'⟩ := c'
    simp only at hf hc0 hids hlS hlP hnb hc0' hfun htf1 hpc hrc ⊢
    subst hf hc0 hc0'
    have hTe0 : ∀ i T, ¬ TeOf ([] : Types) i T := fun i T h => by simp [TeOf] at h
    have hpo := paramsEncCheck_sound hX [] _ _ _ hpc
    have hn : (fun x => ([] : List (Id × Kind)).lookup x) = fun _ => none := rfl
    rw [hn] at hpo
    rcases hrc with hrc | hrc
    · exact contract_enc_bags (c := ⟨f, [], ps, U, b⟩) (c' := ⟨f, [], ps', U', b'⟩) hB hSo hF ⟨htf, has⟩ hR hTW
        rfl rfl (hX.funs _ _ _ hfun) (hX.total _ _ htf1) rfl hcmp (funBodyIs_sound hlS) (funBodyIs_sound hlP)
        hids hnb hTe0 pureBase_post hpo
        (refsEncCheck_sound hX pureBaseCheck_sound _ _ _ (Nat.lt_succ_self _) hrc)
        (argBase_back hB hSo hF hTe) (pureBase_pair hB hSo hF) (fun h => by simpa [h] using htot)
        (hR0 _ hc [] rfl harg)
    · split at hrc
      swap
      · cases hrc
      next bc =>
      simp only [Bool.and_eq_true] at hrc
      obtain ⟨hrc, hkc⟩ := hrc
      obtain ⟨plain, hRK, hrb⟩ := hK _ rfl
      have hO := hB.sound
      simp only [keepsCheck, Bool.and_eq_true] at hkc
      obtain ⟨⟨⟨⟨⟨hq1, hq2⟩, hat⟩, hpu⟩, hrd⟩, hty⟩ := hkc
      have hty' : type_of Re.program [] [] (zip_params (param_ids ps) (erase_all (param_types ps'))) b' =
          some (erase U') := by
        split at hty
        · next u e => rw [e, tyEq_eq hty]
        · cases hty
      have hq := tyEq_eq hq1
      simp only [Ty.TupleType.injEq] at hq
      have hat' := (argTyCheck_sound _ (Nat.lt_succ_self _) hat).move hX
      have hpl := hRK.plain _ _ hat' (by simp only [erase, erase_all_erase_all])
      rw [tyEq_eq hq2] at hpl
      exact contract_enc_core (c := ⟨f, [], ps, U, b⟩) (c' := ⟨f, [], ps', U', b'⟩) hB hSo hF ⟨htf, has⟩ hR hTW
        rfl rfl (hX.funs _ _ _ hfun) (hX.total _ _ htf1) rfl hcmp (funBodyIs_sound hlS) (funBodyIs_sound hlP)
        hids hnb hTe0 resBase_post hpo
        (refsEncCheck_sound hX (fun T T' k h => by
          rcases Bool.or_eq_true _ _ ▸ h with h | h
          · exact .inl (pureBaseCheck_sound T T' k h)
          · exact hrb T T' k h) _ _ _ (Nat.lt_succ_self _) hrc)
        (argBase_back hB hSo hF hTe)
        (A := fun T w => admissible O Re.program (O.lambdas Re.program) T w = true)
        (fun y T q w h => by rwa [admissible_erase (u := T) (erase_refinement y T q)] at h)
        (keeps_result hO hTW hRK.keeps (c := ⟨f, [], ps, U, b⟩) (c' := ⟨f, [], ps', U', b'⟩)
          (fun T T' k ⟨_, he, e⟩ => by rw [e, erase_enc, he]) hpo hq hpl hpu hrd hty')
        (resBase_pair hB hSo hF hTW hTe) (fun h => by simpa [h] using htot)
        (hR0 _ hc [] rfl harg)
  · cases hm

theorem keepContract_tparams {C : Coverage} {R0 Re : InputRead} {rb : Option (Ty → Ty → Kind → Bool)}
    {c : Contract} (h : keepContract C R0 Re rb c = true) : c.tparams = [] := by
  simp only [keepContract, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.1.1.2

/-- **The contracts of the encoded input hold** where it keeps them all (`keepContract`) and those of
the input hold. -/
theorem contractsHold_of_keep {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id}
    {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool}
    {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool}
    (hX : C.sig.sig.Extends ek fa ta qt fu fl tot fe un lt et ky er)
    (hB : Base O R0.program Re.program C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) inv bi eq b1 b2)
    (hSo : (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er).Ok)
    (hF : Funs O R0.program Re.program C.names T0 (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er)) (hR : O.Respects) (hTW : O.Answered)
    (hTe : TysAt O C.names qt (TeOf C.elems) T0 [] []) {rb : Option (Ty → Ty → Kind → Bool)}
    (hK : ∀ b, rb = some b → ∃ plain, ResKeeps O R0.program Re.program C.names R T0
      (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) (TeOf C.elems) plain ∧
      ∀ T T' k, b T T' k = true → ResBase O R0.program Re.program C.names R E T0
        (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) (TeOf C.elems) T T' k)
    (hR0 : R0.ContractsHold O) (hall : Re.contracts.all (keepContract C R0 Re rb) = true) :
    Re.ContractsHold O := by
  intro c hc θ hl _
  have hk := List.all_eq_true.1 hall c hc
  rw [keepContract_tparams hk] at hl
  cases List.length_eq_zero_iff.1 hl.symm
  exact keepContract_holds hX hB hSo hF hR hTW hTe hK hR0 hk

end

end Inox.BagInput
