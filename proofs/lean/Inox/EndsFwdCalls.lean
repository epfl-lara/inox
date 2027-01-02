/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EndsFwd
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Encodings end where the input ends: tuples, datatypes and calls

The steps of `stuck_fwd` (`Inox/EndsFwdMain.lean`) for tuples, the constructors, selectors and
tests of datatypes, calls of functions, of uninterpreted functions and of closures, and lambdas.

Values that relate are of the same form: tuples of the same length, values of the same constructor,
whose fields have the same names in both programs, and closures with the same parameters. So where
the input is stuck on values, because an index or a field is missing or the arguments don't match
the parameters, the encoded program is stuck on the values that relate. Where the body of a function
or of a closure is stuck, its encoding is, by the theorem below the fuel (`FwdCtx.below`), since a
body runs on one less fuel. Where the invariant of a sort fails, its encoding fails too: its result
relates to that of the input (`FwdCtx.ok`), so it is the same Boolean.
-/

namespace Inox.AsmConverse

open Inox.Semantics Inox.Encoded Inox.SetOps Inox.Bags Inox.FMono

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-! ## Values of the same form -/

/-- Arguments that relate bind the parameters alike: where the input's don't, the encoded ones
don't either. -/
theorem rel_bind_stuck : ∀ {params : List Id} {ks : List Kind} {vs vs' : List Value},
    Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
    bind_all params vs = .Stuck → bind_all params vs' = .Stuck
  | [], _, _, _, h, hb => by
    cases h with
    | tupleNil => simp [bind_all] at hb
    | tupleCons _ _ => simp [bind_all]
  | p :: ps, _, _, _, h, hb => by
    cases h with
    | tupleNil => simp [bind_all]
    | @tupleCons k ks v v' vs1 vs1' h hr =>
      simp only [bind_all] at hb ⊢
      cases hs : bind_all ps vs1 with
      | Ok bs => rw [hs] at hb; cases hb
      | OutOfFuel => rw [hs] at hb; cases hb
      | Stuck => rw [rel_bind_stuck hr hs]

/-- Tuples that relate are of the same length: where an index is missing in one, it is in the
other. -/
theorem rel_nth_stuck : ∀ {vs vs' : List Value} {ks : List Kind},
    Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
    ∀ {i : Int}, nth vs i = .Stuck → nth vs' i = .Stuck
  | [], _, _, h, i, hn => by cases h; simp [nth]
  | w :: ws, _, _, h, i, hn => by
    cases h with
    | tupleCons h hr =>
      rw [nth] at hn ⊢
      by_cases hi : i = 1
      · simp only [hi, dite_true] at hn
        cases hn
      · simp only [hi, dite_false] at hn ⊢
        exact rel_nth_stuck hr hn

/-- Fields of the same names, with values that relate: where a field is missing in one, it is in
the other. -/
theorem rel_select_stuck : ∀ {ps ps' : List Param} {vs vs' : List Value} {ks : List Kind},
    paramNames ps = paramNames ps' →
    Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
    ∀ {sel : Id}, select_field ps vs sel = .Stuck → select_field ps' vs' sel = .Stuck
  | [], ps', _, _, _, hp, h, sel, hs => by
    cases ps' with
    | nil => simp [select_field]
    | cons p _ => cases p; simp [paramNames] at hp
  | .Param x t :: ps, ps', vs, vs', _, hp, h, sel, hs => by
    cases ps' with
    | nil => simp [paramNames] at hp
    | cons p' ps1' =>
    cases p' with
    | Param x' t' =>
    simp only [paramNames, List.cons.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    cases h with
    | tupleNil => simp [select_field]
    | tupleCons h hr =>
      by_cases hx : x = sel
      · simp [select_field, hx] at hs
      · simp only [select_field, hx, dite_false] at hs ⊢
        exact rel_select_stuck hp hr hs

/-! ## The evaluation of calls -/

theorem call_eq {A : Asm} {G : Graph} {Q : Program} {f : Id} {tparams params : List Id}
    {body : Expr} (h : FunIn f tparams params body Q) (hG : G = noGraph) (fuel : Int)
    (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    fcallA A G O Q fuel f tps tenv vs =
      if _h : fuel ≤ 0 then .OutOfFuel else
        bindR (bind_all params vs)
          (fun bs => fevalA A G O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body) := by
  subst hG
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [fcallA]
  by_cases hf : fuel ≤ 0
  · simp only [dite_eq_left_of_eq_true (eq_true hf)]
  · simp only [dite_eq_right_of_eq_false (eq_false hf), h]
    cases bind_all params vs <;> rfl

theorem uninterp_eq {A : Asm} {Q : Program} {f : Id} {tps tps0 : List Ty} {params : List Id}
    {body : Expr} (h : InterpIn f tps0 params body Q) {fuel : Int} {env : Env}
    (hr : erase_all (O.resolve_all (env_types env) tps) = tps0) (es : List Expr) :
    fevalA A noGraph O Q fuel env (.UninterpretedCall f tps es) =
      bindR (feval_listA A noGraph O Q fuel env es) fun vs =>
        if _h : fuel ≤ 0 then .OutOfFuel else
          bindR (bind_all params vs) fun bs => fevalA A noGraph O Q (fuel - 1) (Env.Env [] bs) body := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ := h
  rw [fevalA]
  cases feval_listA A noGraph O (.Program fns cs ss is eqs _) fuel env es with
  | Stuck => rfl
  | OutOfFuel => rfl
  | Ok vs =>
    simp only [bindR]
    by_cases hf : fuel ≤ 0
    · simp only [dite_eq_left_of_eq_true (eq_true hf)]
    · simp only [dite_eq_right_of_eq_false (eq_false hf), hr, h]
      cases bind_all params vs <;> rfl

theorem uninterp_eq_none {A : Asm} {Q : Program} {f : Id} {tps tps0 : List Ty}
    (h : NoInterp f tps0 Q) {fuel : Int} {env : Env}
    (hr : erase_all (O.resolve_all (env_types env) tps) = tps0) (es : List Expr) :
    fevalA A noGraph O Q fuel env (.UninterpretedCall f tps es) =
      bindR (feval_listA A noGraph O Q fuel env es) fun _ =>
        if _h : fuel ≤ 0 then .OutOfFuel else .Stuck := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  have h : lookup_interpretation is f tps0 = .Stuck := h
  rw [fevalA]
  cases feval_listA A noGraph O (.Program fns cs ss is eqs _) fuel env es with
  | Stuck => rfl
  | OutOfFuel => rfl
  | Ok vs =>
    simp only [bindR]
    by_cases hf : fuel ≤ 0
    · simp only [dite_eq_left_of_eq_true (eq_true hf)]
    · simp only [dite_eq_right_of_eq_false (eq_false hf), hr, h]

theorem apply_eq {A : Asm} {G : Graph} [G.Unfolds] {Q : Program} {ps : List Param} {body : Expr}
    {tys : List TypeBinding} {vars : List Binding} {fuel : Int} {vs : List Value} :
    fapplyA A G O Q fuel (.ClosureV ps body (.Env tys vars)) vs =
      if _h : fuel ≤ 0 then .OutOfFuel else
        bindR (bind_all (param_ids ps) vs)
          (fun bs => fevalA A G O Q (fuel - 1) (Env.Env tys (append_env bs vars)) body) := by
  rw [fapplyA_closure]
  by_cases hf : fuel ≤ 0
  · simp only [dite_eq_left_of_eq_true (eq_true hf)]
  · simp only [dite_eq_right_of_eq_false (eq_false hf)]
    cases bind_all (param_ids ps) vs <;> rfl

/-- Where the program constructs no value, the invariant of the sort is stuck, or doesn't give
`true`. -/
theorem construct_stuck_inv {A : Asm} {Q : Program} {I : Id → Option Id} {c s : Id}
    {fs : List (Id × Kind)} {Fq : Id → Option Id} (h : CtorIn I c s fs Q Fq)
    {fuel : Int} {env : Env} {tps : List Ty}
    {vs : List Value} (hst : fconstructA A noGraph O Q fuel env c tps vs = .Stuck) :
    ∃ g, I s = some g ∧
      (fcallA A noGraph O Q fuel g tps (env_types env)
          [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] = .Stuck ∨
        ∃ r, fcallA A noGraph O Q fuel g tps (env_types env)
          [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] = .Ok r ∧
          r ≠ .BoolV true) := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨params, tparams, hc, _, hs⟩ := h
  rw [fconstructA] at hst
  cases hI : I s with
  | none => simp only [hc, hs, hI] at hst; cases hst
  | some g =>
    refine ⟨g, rfl, ?_⟩
    simp only [hc, hs, hI] at hst
    cases hr : fcallA A noGraph O (.Program fns cs ss is eqs _) fuel g tps (env_types env)
        [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] with
    | Stuck => exact .inl rfl
    | OutOfFuel => rw [hr] at hst; cases hst
    | Ok r =>
      rw [hr] at hst
      refine .inr ⟨r, rfl, ?_⟩
      rintro rfl
      simp at hst

/-- `fails_rl` of the calls that don't give `true`. -/
theorem fails_rl_true {r s : Result Value} (h : Inox.FEquivalent.RL Inox.Equivalent.EV r s)
    (hr : r = .Stuck ∨ ∃ v, r = .Ok v ∧ v ≠ .BoolV true) :
    s = .Stuck ∨ ∃ w, s = .Ok w ∧ w ≠ .BoolV true := by
  rcases h with rfl | h
  · rcases hr with h | ⟨_, h, _⟩ <;> cases h
  rcases hr with rfl | ⟨v, rfl, h1⟩
  · cases s <;> simp only [Inox.Equivalent.RR] at h; exact .inl rfl
  · cases s <;> simp only [Inox.Equivalent.RR] at h
    rename_i w
    refine .inr ⟨w, rfl, fun hw => h1 ?_⟩
    subst hw
    exact ev_scalar (Inox.Equivalent.eqv_symm h) rfl

/-- A call of an invariant that fails, gets stuck or gives another value than `true` or a proposition, does so at
an equivalent result. -/
theorem fails_rl {r s : Result Value} (h : Inox.FEquivalent.RL Inox.Equivalent.EV r s)
    (hr : r = .Stuck ∨ ∃ v, r = .Ok v ∧ v ≠ .BoolV true ∧ ∀ t e, v ≠ .PropV t e) :
    s = .Stuck ∨ ∃ w, s = .Ok w ∧ w ≠ .BoolV true ∧ ∀ t e, w ≠ .PropV t e := by
  rcases h with rfl | h
  · rcases hr with h | ⟨_, h, _⟩ <;> cases h
  rcases hr with rfl | ⟨v, rfl, h1, h2⟩
  · cases s <;> simp only [Inox.Equivalent.RR] at h; exact .inl rfl
  · cases s <;> simp only [Inox.Equivalent.RR] at h
    rename_i w
    refine .inr ⟨w, rfl, fun hw => ?_, fun t e hw => ?_⟩
    · rcases inv_shape_ev (Inox.Equivalent.eqv_symm h) (.inl hw) with e | ⟨t, e, e'⟩
      · exact h1 e
      · exact h2 t e e'
    · rcases inv_shape_ev (Inox.Equivalent.eqv_symm h) (.inr ⟨t, e, hw⟩) with e | ⟨t, e, e'⟩
      · exact h1 e
      · exact h2 t e e'

/-- The program constructs no value where the invariant of the sort is stuck, or neither holds nor
is a proposition. -/
theorem construct_of_call {A : Asm} {Q : Program} {I : Id → Option Id} {c s g : Id}
    {fs : List (Id × Kind)} {Fq : Id → Option Id} (h : CtorIn I c s fs Q Fq)
    (hI : I s = some g) {fuel : Int} {env : Env}
    {tps : List Ty} {vs : List Value}
    (hc : fcallA A noGraph O Q fuel g tps (env_types env)
          [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] = .Stuck ∨
        ∃ r, fcallA A noGraph O Q fuel g tps (env_types env)
          [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] = .Ok r ∧
          r ≠ .BoolV true ∧ ∀ t e, r ≠ .PropV t e) :
    fconstructA A noGraph O Q fuel env c tps vs = .Stuck := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨params, tparams, hc', _, hs⟩ := h
  rw [fconstructA]
  simp only [hc', hs, hI]
  rcases hc with h1 | ⟨r, h1, h2, h3⟩
  · rw [h1]
  · rw [h1]
    cases r with
    | BoolV b =>
      cases b
      · rfl
      · exact absurd rfl h2
    | PropV t e => exact absurd rfl (h3 t e)
    | _ => rfl

theorem tuple_ok {A : Asm} {Q : Program} {fuel : Int} {env : Env} {es : List Expr}
    {vs : List Value} (h : feval_listA A noGraph O Q fuel env es = .Ok vs) :
    fevalA A noGraph O Q fuel env (.Tuple es) = .Ok (.TupleV vs) := by
  simp only [fevalA, h]

/-! ## The steps -/

namespace FwdCtx
variable {A A' : Asm} {n : Nat} (C : FwdCtx O Ps P N R E T0 S inv bi eq b1 b2 A A' n)
  {Te : Nat → Ty → Prop} {Γ : Id → Option Kind}
include C

/-- The arguments of a call, from the theorem of their tuple. -/
theorem args {u : Bool} {es es' : List Expr} {ks : List Kind}
    (ha : Encodes N S Te true Γ (.Tuple es) (.Tuple es') (.tuple ks) u) {n' : Int}
    (iha : StuckAt O Ps P N R E T0 S A A' n' Te Γ (.Tuple es) (.Tuple es')) {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') {fuel : Int} (hfn : fuel ≤ n') :
    SubR (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (feval_listA A noGraph O Ps fuel env es) (fun f => feval_listA A' noGraph O P f env' es') := by
  have s := C.sub ha iha hE hfn
  refine ⟨fun hs => (s.1 (tuple_stuck.2 hs)).mono fun f h' => tuple_stuck.1 h', fun vs hvs => ?_⟩
  rcases s.2 _ (tuple_ok hvs) with ⟨v', hR, ev⟩ | sv
  · obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
    cases h1
    exact .inl ⟨vs', hR, ev.mono fun f h' => eval_tuple_inv h'⟩
  · exact .inr (sv.mono fun f h' => tuple_stuck.1 h')

/-- A call of a function whose encoded body is what the encoder makes of its body, on arguments
that relate: where the input's is stuck, so is the encoded one. -/
theorem call_stuck {g : Id} {tparams params : List Id} {body body' : Expr}
    {Tf : Nat → Ty → Prop} {ks : List Kind} {k : Kind} {ub : Bool}
    (hFS : FunIn g tparams params body Ps) (hFP : FunIn g tparams params body' P)
    (hEnc : Encodes N S Tf true (fun x => (params.zip ks).lookup x) body body' k ub)
    {tps tps' : List Ty} {tys tys' : List TypeBinding}
    (hT : TysAt O N S.quant Tf T0 (bind_types tparams tps tys) (bind_types tparams tps' tys'))
    {vs vs' : List Value} (hR : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
    {fuel : Int} (hfn : fuel ≤ n) (hst : fcallA A noGraph O Ps fuel g tps tys vs = .Stuck) :
    Ev fun f => fcallA A' noGraph O P f g tps' tys' vs' = .Stuck := by
  rw [call_eq hFS rfl] at hst
  have hpos : ¬ fuel ≤ 0 := fun h => by rw [dite_eq_left_of_eq_true (eq_true h)] at hst; cases hst
  rw [dite_eq_right_of_eq_false (eq_false hpos)] at hst
  cases hb : bind_all params vs with
  | Stuck =>
    exact .of 1 fun f hf => by
      rw [call_eq hFP rfl, dite_eq_right_of_eq_false (eq_false (by omega)), rel_bind_stuck hR hb]; rfl
  | OutOfFuel => rw [hb] at hst; cases hst
  | Ok bs =>
    rw [hb] at hst
    obtain ⟨bs', hbs', hl⟩ := rel_bind hR hb
    obtain ⟨m, -, hm⟩ := C.below (fuel - 1).toNat (by omega) hEnc
      (Env.Env (bind_types tparams tps tys) bs) (Env.Env (bind_types tparams tps' tys') bs')
      ⟨hT, fun x k hx => hl x k hx⟩ (fuel - 1) (Int.self_le_toNat _) hst
    exact .of (max (m + 1) 1) fun f hf => by
      rw [call_eq hFP rfl, dite_eq_right_of_eq_false (eq_false (by omega)), hbs']
      exact hm _ (by omega)

/-- `call_stuck`, where the input's call has a value. -/
theorem call_ok {g : Id} {tparams params : List Id} {body body' : Expr}
    {Tf : Nat → Ty → Prop} {ks : List Kind} {k : Kind} {ub : Bool}
    (hFS : FunIn g tparams params body Ps) (hFP : FunIn g tparams params body' P)
    (hEnc : Encodes N S Tf true (fun x => (params.zip ks).lookup x) body body' k ub)
    {tps tps' : List Ty} {tys tys' : List TypeBinding}
    (hT : TysAt O N S.quant Tf T0 (bind_types tparams tps tys) (bind_types tparams tps' tys'))
    {vs vs' : List Value} (hR : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
    {fuel : Int} {r : Value} (hv : fcallA A noGraph O Ps fuel g tps tys vs = .Ok r) :
    (∃ r', Rel O P N R E T0 S k r r' ∧ Ev fun f => fcallA A' noGraph O P f g tps' tys' vs' = .Ok r') ∨
      Ev fun f => fcallA A' noGraph O P f g tps' tys' vs' = .Stuck := by
  obtain ⟨hpos, bs, hbs, hbody⟩ := call_inv hFS hv
  obtain ⟨bs', hbs', hl⟩ := rel_bind hR hbs
  have shift : ∀ {q : Result Value},
      (Ev fun f => fevalA A' noGraph O P f (Env.Env (bind_types tparams tps' tys') bs') body' = q) →
      Ev fun f => fcallA A' noGraph O P f g tps' tys' vs' = q := fun ⟨m, _, hm⟩ =>
    .of (max (m + 1) 1) fun f hf => by
      rw [call_fun hFP (by omega) _ _ hbs']
      exact hm _ (by omega)
  rcases C.ok hEnc (env := Env.Env (bind_types tparams tps tys) bs)
      (env' := Env.Env (bind_types tparams tps' tys') bs')
      ⟨hT, fun x k hx => hl x k hx⟩ hbody with ⟨r', hR', e⟩ | e
  · exact .inl ⟨r', hR', shift e⟩
  · exact .inr (shift e)

/-- Where the input constructs no value of a datatype, because its invariant is stuck or fails,
the encoded program constructs none on the values that relate. -/
theorem construct_stuck {u : Bool} {c s : Id} {fs : List (Id × Kind)}
    {Fq Fq' : Id → Option Id} (hc : CtorIn S.invs c s fs Ps Fq) (hc' : CtorIn S.invs c s fs P Fq')
    {tps : List Ty} {k : Kind}
    (hi : ∀ g, S.invs s = some g → InvCall S Te true u g tps k) (hnb : noBags N tps = true)
    {env env' : Env} (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env')) {vs vs' : List Value}
    (hR : Rel O P N R E T0 S k (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)
      (.ADTV c (erase_all (O.resolve_all (env_types env') (encTys N tps))) vs'))
    {fuel : Int} (hfn : fuel ≤ n) (hst : fconstructA A noGraph O Ps fuel env c tps vs = .Stuck) :
    Ev fun f => fconstructA A' noGraph O P f env' c (encTys N tps) vs' = .Stuck := by
  obtain ⟨g, hI, hcall⟩ := construct_stuck_inv hc hst
  obtain ⟨tps0, hat, Tf, tparams, params, body, body', kb, clb, ub, hkb, hFS, hFP, hEnc, hu, hcl, hTb⟩ :=
    inv_body C.base C.funs (hi g hI) hnb hT
  obtain rfl := hcl rfl
  replace hcall := fails_rl_true (hat.calls C.base A (.inl rfl) fuel _ _).1 hcall
  have back : ∀ f, (fcallA A' noGraph O P f g (encTys N tps0) (env_types env')
        [.ADTV c (erase_all (O.resolve_all (env_types env') (encTys N tps))) vs'] = .Stuck ∨
      ∃ r, fcallA A' noGraph O P f g (encTys N tps0) (env_types env')
        [.ADTV c (erase_all (O.resolve_all (env_types env') (encTys N tps))) vs'] = .Ok r ∧
        r ≠ .BoolV true ∧ ∀ t e, r ≠ .PropV t e) →
      fconstructA A' noGraph O P f env' c (encTys N tps) vs' = .Stuck := fun f h =>
    construct_of_call hc' hI (fails_rl (hat.callsEnc C.base A' f (env_types env') _).2 h)
  have hR1 := Rel.tupleCons hR .tupleNil
  rcases hcall with h1 | ⟨r, h1, h2⟩
  · exact (C.call_stuck hFS hFP hEnc hTb hR1 hfn h1).mono fun f h' => back f (.inl h')
  · rcases C.call_ok hFS hFP hEnc hTb hR1 h1 with ⟨r', hRr, e⟩ | e
    · have hne : r' ≠ .BoolV true ∧ ∀ t e, r' ≠ .PropV t e := by
        subst hkb
        cases hRr
        exact ⟨h2, fun _ _ h => by cases h⟩
      exact e.mono fun f h' => back f (.inr ⟨r', h', hne⟩)
    · exact e.mono fun f h' => back f (.inl h')

/-- An application of a function to arguments that relate: where the input's is stuck, so is the
encoded one. -/
theorem apply_stuck (hcl : S.totalFns = true) {ks : List Kind} {k : Kind} {fv fv' : Value}
    (hRf : Rel O P N R E T0 S (.fn ks k) fv fv') {vs vs' : List Value}
    (hR : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) {fuel : Int}
    (hfn : fuel ≤ n) (hst : fapplyA A noGraph O Ps fuel fv vs = .Stuck) :
    Ev fun f => fapplyA A' noGraph O P f fv' vs' = .Stuck := by
  cases hRf with
  | @closure Tc cb ub hub hcb Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
      hv1 hv2 =>
    obtain rfl := hcb hcl
    rw [apply_eq] at hst
    have hpos : ¬ fuel ≤ 0 := fun h => by rw [dite_eq_left_of_eq_true (eq_true h)] at hst; cases hst
    rw [dite_eq_right_of_eq_false (eq_false hpos)] at hst
    cases hbnd : bind_all (param_ids ps) vs with
    | Stuck =>
      exact .of 1 fun f hf => by
        rw [apply_eq, dite_eq_right_of_eq_false (eq_false (by omega)), ← hp, rel_bind_stuck hR hbnd]; rfl
    | OutOfFuel => rw [hbnd] at hst; cases hst
    | Ok bs =>
      rw [hbnd] at hst
      obtain ⟨bs', hbs', hl, hn⟩ := rel_bind_app vars vars' hR hbnd
      obtain ⟨m, -, hm⟩ := C.below (fuel - 1).toNat (by omega) hb
        (Env.Env tys (append_env bs vars)) (Env.Env tys' (append_env bs' vars'))
        ⟨by simpa [env_types] using hTc, fun x kx hx => by
          simp only [List.lookup_append] at hx
          simp only [env_vars]
          rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
          · exact hl x _ hz
          · obtain ⟨u, u', h1, h2, h3⟩ := rel_lookups hr hv1 hv2 x kx hx
            obtain ⟨g1, g2⟩ := hn x hz
            exact ⟨u, u', by rw [g1, h1], by rw [g2, h2], h3⟩⟩
        (fuel - 1) (Int.self_le_toNat _) hst
      exact .of (max (m + 1) 1) fun f hf => by
        rw [apply_eq, dite_eq_right_of_eq_false (eq_false (by omega)), ← hp, hbs']
        exact hm _ (by omega)
  | @const b w _ _ hb _ ks ps ps' tys tys' vars vars' hp ht hty =>
    rw [apply_eq] at hst
    have hpos : ¬ fuel ≤ 0 := fun h => by rw [dite_eq_left_of_eq_true (eq_true h)] at hst; cases hst
    rw [dite_eq_right_of_eq_false (eq_false hpos)] at hst
    cases hbnd : bind_all (param_ids ps) vs with
    | Stuck =>
      exact .of 1 fun f hf => by
        rw [apply_eq, dite_eq_right_of_eq_false (eq_false (by omega)), ← hp, rel_bind_stuck hR hbnd]; rfl
    | OutOfFuel => rw [hbnd] at hst; cases hst
    | Ok bs =>
      rw [hbnd] at hst
      exfalso
      cases b <;> simp [constVal] at hb <;> simp [bindR, fevalA] at hst

omit C in
theorem tupleNil : StuckAt O Ps P N R E T0 S A A' n Te Γ (.Tuple []) (.Tuple []) := by
  intro env env' hE fuel hfn hst
  simp [fevalA, feval_listA] at hst

theorem tupleCons {u : Bool} {e e' : Expr} {es es' : List Expr} {k : Kind} {ks : List Kind}
    (he : Encodes N S Te true Γ e e' k u)
    (hr : Encodes N S Te true Γ (.Tuple es) (.Tuple es') (.tuple ks) u)
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e')
    (ihr : StuckAt O Ps P N R E T0 S A A' n Te Γ (.Tuple es) (.Tuple es')) :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.Tuple (e :: es)) (.Tuple (e' :: es')) := by
  intro env env' hE fuel hfn hst
  rw [tuple_stuck, feval_listA] at hst
  have s := C.sub he ihe hE hfn
  cases hw : fevalA A noGraph O Ps fuel env e with
  | Stuck =>
    exact (s.1 hw).mono fun f h' => by simp only [tuple_stuck, feval_listA, h']
  | OutOfFuel => rw [hw] at hst; cases hst
  | Ok w =>
    rw [hw] at hst
    have hrs : fevalA A noGraph O Ps fuel env (.Tuple es) = .Stuck := by
      rw [tuple_stuck]
      cases hl : feval_listA A noGraph O Ps fuel env es <;> rw [hl] at hst <;> first | rfl | cases hst
    rcases s.2 w hw with ⟨w', -, ew⟩ | sw
    · exact (ew.and (ihr env env' hE fuel hfn hrs)).mono fun f h' => by
        simp only [tuple_stuck, feval_listA, h'.1, tuple_stuck.1 h'.2]
    · exact sw.mono fun f h' => by simp only [tuple_stuck, feval_listA, h']

omit C in
/-- The components of a tuple, from those of the rest. -/
theorem tupleCons_each {e e' : Expr} {es es' : List Expr}
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e')
    (ihr : StuckEach O Ps P N R E T0 S A A' n Te Γ es es') :
    StuckEach O Ps P N R E T0 S A A' n Te Γ (e :: es) (e' :: es') := by
  simp only [StuckEach]
  exact ⟨ihe, ihr⟩

theorem tupleSelect {u : Bool} {t t' : Expr} {ks : List Kind} (i : Int)
    (ht : Encodes N S Te true Γ t t' (.tuple ks) u)
    (iht : StuckAt O Ps P N R E T0 S A A' n Te Γ t t') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.TupleSelect t i) (.TupleSelect t' i) := by
  intro env env' hE fuel hfn hst
  have s := C.sub ht iht hE hfn
  cases hw : fevalA A noGraph O Ps fuel env t with
  | Stuck => exact (s.1 hw).mono fun f h' => by simp only [fevalA, h']
  | OutOfFuel => simp only [fevalA, hw] at hst; cases hst
  | Ok w =>
    rcases s.2 w hw with ⟨w', hR, ew⟩ | sw
    · obtain ⟨vs, vs', rfl, rfl⟩ := rel_tuple_inv hR rfl
      simp only [fevalA, hw] at hst
      exact ew.mono fun f h' => by simp only [fevalA, h']; exact rel_nth_stuck hR hst
    · exact sw.mono fun f h' => by simp only [fevalA, h']

theorem adt {u : Bool} {c s : Id} {fs : List (Id × Kind)} (tps tps' : List Ty) {es es' : List Expr}
    (hc : S.ctors c = some (s, fs)) (htps : tps' = encTys N tps) (hnb : noBags N tps = true)
    (hi : ∀ g, S.invs s = some g → InvCall S Te true u g tps (.adt s))
    (ha : Encodes N S Te true Γ (.Tuple es) (.Tuple es') (.tuple (fs.map Prod.snd)) u)
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ (.Tuple es) (.Tuple es')) :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.ADT c tps es) (.ADT c tps' es') := by
  subst htps
  intro env env' hE fuel hfn hst
  have sa := C.args ha iha hE hfn
  simp only [fevalA] at hst
  split at hst
  · rename_i vs hvs
    rcases sa.2 vs hvs with ⟨vs', hR, ev⟩ | sv
    · have hR' := Rel.adt hc hR (.inr (tps_enc C.base.sound N hE.1.2.2.1 hnb))
      exact (ev.and (C.construct_stuck (C.base.ctorS _ _ _ hc) (C.base.ctor _ _ _ hc) hi hnb hE.1
        hR' hfn hst)).mono fun f h' => by simp only [fevalA, h'.1, h'.2]
    · exact sv.mono fun f h' => by simp only [fevalA, h']
  · rename_i hvs
    exact (sa.1 hvs).mono fun f h' => by simp only [fevalA, h']
  · cases hst

theorem adtApp {u : Bool} {c s : Id} {fs : List (Id × Kind)} {ks : List Kind} (tps tps' : List Ty)
    {es es' : List Expr} (hc : S.pctors c = some (s, fs))
    (ha : Encodes N S Te true Γ (.Tuple es) (.Tuple es') (.tuple ((substFields ks fs).map Prod.snd)) u)
    (htps : tps' = encTys N tps) (hnb : noBags N tps = true)
    (hi : ∀ g, S.invs s = some g → InvCall S Te true u g tps (.app s ks))
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ (.Tuple es) (.Tuple es')) :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.ADT c tps es) (.ADT c tps' es') := by
  subst htps
  intro env env' hE fuel hfn hst
  have sa := C.args ha iha hE hfn
  simp only [fevalA] at hst
  split at hst
  · rename_i vs hvs
    rcases sa.2 vs hvs with ⟨vs', hR, ev⟩ | sv
    · have hR' := Rel.app hc hR (tps_enc C.base.sound N hE.1.2.2.1 hnb).1
        (tps_enc C.base.sound N hE.1.2.2.1 hnb).2
      exact (ev.and (C.construct_stuck (C.base.pctorS _ _ _ hc) (C.base.pctor _ _ _ hc) hi hnb
        hE.1 hR' hfn hst)).mono fun f h' => by simp only [fevalA, h'.1, h'.2]
    · exact sv.mono fun f h' => by simp only [fevalA, h']
  · rename_i hvs
    exact (sa.1 hvs).mono fun f h' => by simp only [fevalA, h']
  · cases hst

theorem sel {u : Bool} {e e' : Expr} {s : Id} (sl : Id) (he : Encodes N S Te true Γ e e' (.adt s) u)
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.ADTSelector e sl) (.ADTSelector e' sl) := by
  intro env env' hE fuel hfn hst
  have s := C.sub he ihe hE hfn
  cases hw : fevalA A noGraph O Ps fuel env e with
  | Stuck => exact (s.1 hw).mono fun f h' => by simp only [fevalA, h']
  | OutOfFuel => simp only [fevalA, hw] at hst; cases hst
  | Ok w =>
    rcases s.2 w hw with ⟨w', hR, ew⟩ | sw
    · cases hR with
      | @adt c _ fs tps tps' vs vs' hc hr _ =>
      obtain ⟨hps, hsel⟩ := sel_eval (C.base.ctorS _ _ _ hc) hw sl
      rw [hsel] at hst
      exact ew.mono fun f h' => by
        obtain ⟨hps', hsel'⟩ := sel_eval (C.base.ctor _ _ _ hc) h' sl
        rw [hsel']
        exact rel_select_stuck (hps.trans hps'.symm) hr hst
    · exact sw.mono fun f h' => by simp only [fevalA, h']

theorem selApp {u : Bool} {e e' : Expr} {s : Id} {ks : List Kind} (sl : Id)
    (he : Encodes N S Te true Γ e e' (.app s ks) u)
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.ADTSelector e sl) (.ADTSelector e' sl) := by
  intro env env' hE fuel hfn hst
  have s := C.sub he ihe hE hfn
  cases hw : fevalA A noGraph O Ps fuel env e with
  | Stuck => exact (s.1 hw).mono fun f h' => by simp only [fevalA, h']
  | OutOfFuel => simp only [fevalA, hw] at hst; cases hst
  | Ok w =>
    rcases s.2 w hw with ⟨w', hR, ew⟩ | sw
    · cases hR with
      | @app c _ fs _ tps tps' vs vs' hc hr =>
      obtain ⟨hps, hsel⟩ := sel_eval (C.base.pctorS _ _ _ hc) hw sl
      rw [hsel] at hst
      exact ew.mono fun f h' => by
        obtain ⟨hps', hsel'⟩ := sel_eval (C.base.pctor _ _ _ hc) h' sl
        rw [hsel']
        exact rel_select_stuck (hps.trans hps'.symm) hr hst
    · exact sw.mono fun f h' => by simp only [fevalA, h']

theorem isCtor {u : Bool} {e e' : Expr} {s : Id} (c : Id) (he : Encodes N S Te true Γ e e' (.adt s) u)
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.IsConstructor e c) (.IsConstructor e' c) := by
  intro env env' hE fuel hfn hst
  have s := C.sub he ihe hE hfn
  cases hw : fevalA A noGraph O Ps fuel env e with
  | Stuck => exact (s.1 hw).mono fun f h' => by simp only [fevalA, h']
  | OutOfFuel => simp only [fevalA, hw] at hst; cases hst
  | Ok w =>
    rcases s.2 w hw with ⟨w', hR, ew⟩ | sw
    · cases hR
      simp [fevalA, hw] at hst
    · exact sw.mono fun f h' => by simp only [fevalA, h']

theorem isCtorApp {u : Bool} {e e' : Expr} {s : Id} {ks : List Kind} (c : Id)
    (he : Encodes N S Te true Γ e e' (.app s ks) u)
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.IsConstructor e c) (.IsConstructor e' c) := by
  intro env env' hE fuel hfn hst
  have s := C.sub he ihe hE hfn
  cases hw : fevalA A noGraph O Ps fuel env e with
  | Stuck => exact (s.1 hw).mono fun f h' => by simp only [fevalA, h']
  | OutOfFuel => simp only [fevalA, hw] at hst; cases hst
  | Ok w =>
    rcases s.2 w hw with ⟨w', hR, ew⟩ | sw
    · cases hR
      simp [fevalA, hw] at hst
    · exact sw.mono fun f h' => by simp only [fevalA, h']

theorem callPoly {u : Bool} {f : Id} {is : List Nat} {tps : List Ty} {ks : List Kind} {k : Kind}
    {es es' : List Expr} (hf : S.funs f is = some (ks, k)) (hts : ElemTys Te is tps)
    (hnb : noBags N tps = true) (hcl : S.total f is = true)
    (ha : Encodes N S Te true Γ (.Tuple es) (.Tuple es') (.tuple ks) u)
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ (.Tuple es) (.Tuple es')) :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FunctionInvocation f tps es)
      (.FunctionInvocation f (encTys N tps) es') := by
  intro env env' hE fuel hfn hst
  obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := C.funs.1 _ _ _ _ hf
  rw [hcl] at hEnc
  have hT : TysAt O N S.quant Tf T0 (bind_types tparams tps (env_types env))
      (bind_types tparams (encTys N tps) (env_types env')) :=
    .ofAnd C.base.sound (hTf _ _ (poly_tys C.base.toBaseCore hE.1 hts).1) (hE.1.2.2.1.bind tparams hnb)
  have sa := C.args ha iha hE hfn
  simp only [fevalA] at hst
  split at hst
  · rename_i vs hvs
    rcases sa.2 vs hvs with ⟨vs', hR, ev⟩ | sv
    · exact (ev.and (C.call_stuck hFS hFP hEnc hT hR hfn hst)).mono fun f' h' => by
        simp only [fevalA, h'.1, h'.2]
    · exact sv.mono fun f' h' => by simp only [fevalA, h']
  · rename_i hvs
    exact (sa.1 hvs).mono fun f' h' => by simp only [fevalA, h']
  · cases hst

/-- `callPoly`, also at type arguments whose erasures are of elements, for a function of
`Sig.erased`. -/
theorem callPolyE {u : Bool} {f : Id} {is : List Nat} {tps : List Ty} {ks : List Kind} {k : Kind}
    {es es' : List Expr} (hf : S.funs f is = some (ks, k))
    (hts : ElemTys Te is tps ∨ S.erased f = true ∧ ElemTys Te is (erase_all tps) ∧ NoFn S k)
    (hnb : noBags N tps = true) (hcl : S.total f is = true)
    (ha : Encodes N S Te true Γ (.Tuple es) (.Tuple es') (.tuple ks) u)
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ (.Tuple es) (.Tuple es')) :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FunctionInvocation f tps es)
      (.FunctionInvocation f (encTys N tps) es') := by
  rcases hts with hts | ⟨he, hts, -⟩
  · exact C.callPoly hf hts hnb hcl ha iha
  intro env env' hE fuel hfn hst
  obtain ⟨-, -, -, hC⟩ := C.base.erasedFns f he
  have h1 := ((hC A).1.eval fuel env tps es).1.stuck hst
  have h2 := C.callPoly hf hts (noBags_erase N tps hnb) hcl ha iha env env' hE fuel hfn h1
  rw [← erase_all_enc] at h2
  exact h2.mono fun f' h' => ((hC A').2.eval f' env' (encTys N tps) es').2.stuck h'

theorem callAt {f : Id} {tps : List Ty} {ks : List Kind} {k : Kind} {es es' : List Expr}
    (hf : S.funsAt f tps = some (ks, k))
    (ha : Encodes N S Te true Γ (.Tuple es) (.Tuple es') (.tuple ks) false)
    (hnb : noBags N tps = true) (hcl : S.totalAt f tps = true)
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ (.Tuple es) (.Tuple es')) :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FunctionInvocation f tps es)
      (.FunctionInvocation f (encTys N tps) es') := by
  intro env env' hE fuel hfn hst
  obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := C.funs.2.2.1 _ _ _ _ hf
  rw [hcl] at hEnc
  have hT : TysAt O N S.quant Tf T0 (bind_types tparams tps (env_types env))
      (bind_types tparams (encTys N tps) (env_types env')) :=
    .ofAnd C.base.sound (hTf _) (hE.1.2.2.1.bind tparams hnb)
  have sa := C.args ha iha hE hfn
  simp only [fevalA] at hst
  split at hst
  · rename_i vs hvs
    rcases sa.2 vs hvs with ⟨vs', hR, ev⟩ | sv
    · exact (ev.and (C.call_stuck hFS hFP hEnc hT hR hfn hst)).mono fun f' h' => by
        simp only [fevalA, h'.1, h'.2]
    · exact sv.mono fun f' h' => by simp only [fevalA, h']
  · rename_i hvs
    exact (sa.1 hvs).mono fun f' h' => by simp only [fevalA, h']
  · cases hst

omit C in
/-- A lambda has a value, its closure. -/
theorem lambda {ps ps' : List Param} {body body' : Expr} :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.Lambda ps body) (.Lambda ps' body') := by
  intro env env' hE fuel hfn hst
  simp [fevalA] at hst

theorem app {u : Bool} {f f' : Expr} {es es' : List Expr} {ks : List Kind} {k : Kind}
    (hcl : S.totalFns = true) (hf : Encodes N S Te true Γ f f' (.fn ks k) u)
    (ha : Encodes N S Te true Γ (.Tuple es) (.Tuple es') (.tuple ks) u)
    (ihf : StuckAt O Ps P N R E T0 S A A' n Te Γ f f')
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ (.Tuple es) (.Tuple es')) :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.Application f es) (.Application f' es') := by
  intro env env' hE fuel hfn hst
  have sf := C.sub hf ihf hE hfn
  have sa := C.args ha iha hE hfn
  simp only [fevalA] at hst
  split at hst
  · rename_i fv hfv
    rcases sf.2 fv hfv with ⟨fv', hRf, ef⟩ | sf'
    · split at hst
      · rename_i vs hvs
        rcases sa.2 vs hvs with ⟨vs', hR, ea⟩ | sa'
        · exact ((ef.and ea).and (C.apply_stuck hcl hRf hR hfn hst)).mono fun _ h' => by
            simp only [fevalA, h'.1.1, h'.1.2, h'.2]
        · exact (ef.and sa').mono fun _ h' => by simp only [fevalA, h'.1, h'.2]
      · rename_i hvs
        exact (ef.and (sa.1 hvs)).mono fun _ h' => by simp only [fevalA, h'.1, h'.2]
      · cases hst
    · exact sf'.mono fun _ h' => by simp only [fevalA, h']
  · rename_i hfv
    exact (sf.1 hfv).mono fun _ h' => by simp only [fevalA, h']
  · cases hst

theorem uninterp {u : Bool} {is : List Nat} {f : Id} {tps : List Ty} {ks : List Kind} {k : Kind}
    {es es' : List Expr} (hf : S.unint f is = some (ks, k)) (hts : ElemTys Te is (erase_all tps))
    (hcl : S.total f is = true)
    (ha : Encodes N S Te true Γ (.Tuple es) (.Tuple es') (.tuple ks) u)
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ (.Tuple es) (.Tuple es')) :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.UninterpretedCall f tps es)
      (.UninterpretedCall f (encTys N tps) es') := by
  intro env env' hE fuel hfn hst
  obtain ⟨_, hrS, hrP⟩ := poly_tys C.base.toBaseCore hE.1 hts
  rw [erase_resolve_erase_all C.base.sound] at hrS
  rw [← erase_all_enc, erase_resolve_erase_all C.base.sound] at hrP
  have sa := C.args ha iha hE hfn
  obtain ⟨Tu, params, body, body', hIS, hIP, hEnc, hTu⟩ | ⟨hNS, hNP⟩ := C.funs.2.1 _ _ _ _ hf
  case inr =>
    rw [uninterp_eq_none hNS hrS] at hst
    cases hl : feval_listA A noGraph O Ps fuel env es with
    | Stuck => exact (sa.1 hl).mono fun _ h' => by rw [uninterp_eq_none hNP hrP]; simp only [h', bindR]
    | OutOfFuel => rw [hl] at hst; cases hst
    | Ok vs =>
      rw [hl] at hst
      simp only [bindR] at hst
      have hpos : ¬ fuel ≤ 0 := fun h => by rw [dite_eq_left_of_eq_true (eq_true h)] at hst; cases hst
      rcases sa.2 vs hl with ⟨vs', hR, ev⟩ | sv
      · obtain ⟨m1, -, h1⟩ := ev
        exact .of (max m1 1) fun f' hf' => by
          rw [uninterp_eq_none hNP hrP]
          simp only [h1 f' (by omega), bindR]
          rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      · exact sv.mono fun _ h' => by rw [uninterp_eq_none hNP hrP]; simp only [h', bindR]
  rw [hcl] at hEnc
  rw [uninterp_eq hIS hrS] at hst
  cases hl : feval_listA A noGraph O Ps fuel env es with
  | Stuck => exact (sa.1 hl).mono fun _ h' => by rw [uninterp_eq hIP hrP]; simp only [h', bindR]
  | OutOfFuel => rw [hl] at hst; cases hst
  | Ok vs =>
    rw [hl] at hst
    simp only [bindR] at hst
    have hpos : ¬ fuel ≤ 0 := fun h => by rw [dite_eq_left_of_eq_true (eq_true h)] at hst; cases hst
    rw [dite_eq_right_of_eq_false (eq_false hpos)] at hst
    rcases sa.2 vs hl with ⟨vs', hR, ev⟩ | sv
    · obtain ⟨m1, -, h1⟩ := ev
      cases hb : bind_all params vs with
      | Stuck =>
        exact .of (max m1 1) fun f' hf' => by
          rw [uninterp_eq hIP hrP]
          simp only [h1 f' (by omega), bindR]
          rw [dite_eq_right_of_eq_false (eq_false (by omega)), rel_bind_stuck hR hb]
      | OutOfFuel => rw [hb] at hst; cases hst
      | Ok bs =>
        rw [hb] at hst
        obtain ⟨bs', hbs', hl'⟩ := rel_bind hR hb
        obtain ⟨m, -, hm⟩ := C.below (fuel - 1).toNat (by omega) hEnc (Env.Env [] bs)
          (Env.Env [] bs') ⟨.of C.base.sound hTu.1 hTu.2 (TysRel.nil N), fun x k hx => hl' x k hx⟩
          (fuel - 1) (Int.self_le_toNat _) hst
        exact .of (max m1 (max (m + 1) 1)) fun f' hf' => by
          rw [uninterp_eq hIP hrP]
          simp only [h1 f' (by omega), bindR]
          rw [dite_eq_right_of_eq_false (eq_false (by omega)), hbs']
          exact hm _ (by omega)
    · exact sv.mono fun _ h' => by rw [uninterp_eq hIP hrP]; simp only [h', bindR]

end FwdCtx

end

end Inox.AsmConverse
