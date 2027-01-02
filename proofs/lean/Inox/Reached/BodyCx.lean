/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.BodyInst2Sound
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Counterexamples of the quantifiers whose negations bodies assume

A body may assume the negation of a universal quantifier of one variable,
`assume(!(forall x: T. q)); ...`. Inox names the quantifier with a constant, whose definition is
the instance of the quantifier at a counterexample `k` (a `Step.skolem k q ψ`, whose clause is
`(=> ψ q)`), and states that, where the evaluation of a call goes through the assumption, the
constant is false. `bodyCxB` accepts the quantifier `q` of such a step where the evaluation of a call
goes through the assumption of its negation: a quantifier of the body, with the arguments of the call
for the parameters, that is `q` with another name for its variable (`alphaQ`). Then `q` is false
(`bodyCxB_sound`), and so is `ψ`, by the clause of the step.

This module proves:

* `eval_rename`: renaming a variable of a term without binders to one it doesn't mention gives it
  the value that the first has where the second has it;
* `alphaQ_eval`: what `alphaQ` accepts has the same value;
* `asmC_as_propNot`: an assumption of the negation of a quantifier holds where the quantifier fails;
* `bodyCxB_sound`.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

/-! ## Renaming the variable of a quantifier -/

/-- `t` doesn't mention the variable `s` of sort `T`: putting anything in its place leaves it as it
is. -/
def varFree (s : native_String) (T : SmtType) (t : SmtTerm) : Bool :=
  decide (substVar s T .None t = t)

/-- The negations of the existential quantifiers `φ` and `q` of a negation, `(not (exists s T (not
b)))`, are the same, or the second is the first with another name for its variable, which the body
of the first doesn't mention. -/
def alphaQ (φ q : SmtTerm) : Bool :=
  decide (φ = q) || match φ, q with
  | .not (.exists s T (.not b)), .not (.exists s' T' (.not b')) =>
    decide (T = T') && noBinder b && varFree s' T b && decide (substVar s T (.Var s' T) b = b')
  | _, _ => false

section Rename

variable (s s' : native_String) (T : SmtType) (w : SmtValue)

theorem substVar_var_ne {x : native_String} {X : SmtType}
    (h : substVar s' T .None (.Var x X) = .Var x X) : ¬(x = s' ∧ X = T) := by
  intro hx
  simp only [substVar, hx, and_self, ↓reduceIte] at h
  cases h

/-- Renaming the variable `s` of a term without binders to `s'`, which it doesn't mention, gives it
the value that it has where `s` has the value that `s'` has. -/
theorem eval_rename (M : SmtModel) (t : SmtTerm) (hb : noBinder t = true)
    (hf : substVar s' T .None t = t) :
    __smtx_model_eval (native_model_push M s' T w) (substVar s T (.Var s' T) t) =
      __smtx_model_eval (native_model_push M s T w) t := by
  cases t
  case UConst a A => simp only [substVar, __smtx_model_eval, Inox.Fresh.lookup_push]
  case Var x X =>
    simp only [substVar]
    have hne := substVar_var_ne s' T hf
    by_cases h : x = s ∧ X = T
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ↓reduceIte, __smtx_model_eval, var_push_self]
    · simp only [h, ↓reduceIte, __smtx_model_eval, Inox.Fresh.var_push_other M w h,
        Inox.Fresh.var_push_other M w hne]
  case Apply f x =>
    simp only [noBinder, Bool.and_eq_true] at hb
    simp only [substVar, SmtTerm.Apply.injEq] at hf
    have ihf := eval_rename M f hb.1 hf.1
    have ihx := eval_rename M x hb.2 hf.2
    cases f
    case Var y Y =>
      simp only [substVar] at ihf ⊢
      rw [eval_apply_plain _ (f := if y = s ∧ Y = T then .Var s' T else .Var y Y)
        (by split <;> simp_all [plainHead]), ihf, ihx]
      simp only [__smtx_model_eval, model_eval_apply_push]
    all_goals
      simp only [substVar] at ihf ⊢
      (try simp only [__smtx_model_eval, model_eval_apply_push] at ihf)
      simp only [__smtx_model_eval, ihf, ihx, model_eval_apply_push, dt_sel_push]
  case «forall» => simp [noBinder] at hb
  case «exists» => simp [noBinder] at hb
  case choice => simp [noBinder] at hb
  case bind => simp [noBinder] at hb
  all_goals
    simp only [noBinder, Bool.and_eq_true] at hb
    simp only [substVar] at hf
    try simp at hf
    simp only [substVar, __smtx_model_eval, Inox.Fresh.lookup_push, model_eval_apply_push,
      map_diff_push, seq_nth_push, eval_rename M, hb, hf]
termination_by structural t

end Rename

/-- What `alphaQ` accepts has the same value. -/
theorem alphaQ_eval {φ q : SmtTerm} (h : alphaQ φ q = true) (M : SmtModel) :
    __smtx_model_eval M φ = __smtx_model_eval M q := by
  unfold alphaQ at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [of_decide_eq_true h]
  split at h
  · rename_i _ _ s T b s' T' b' _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hnb⟩, hfr⟩, rfl⟩ := h
    have hfr : substVar s' T .None b = b := of_decide_eq_true hfr
    have hw : ∀ w, __smtx_model_eval (native_model_push M s T w) (.not b) =
        __smtx_model_eval (native_model_push M s' T w) (.not (substVar s T (.Var s' T) b)) := by
      intro w
      simp only [__smtx_model_eval]
      rw [eval_rename s s' T w M b hnb hfr]
    classical
    show __smtx_model_eval_not _ = __smtx_model_eval_not _
    congr 1
    show (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
        __smtx_value_canonical M.usortDom w = true ∧
        __smtx_model_eval (native_model_push M s T w) (.not b) = .Boolean true)
      then SmtValue.Boolean true else SmtValue.Boolean false) =
      (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
        __smtx_value_canonical M.usortDom w = true ∧
        __smtx_model_eval (native_model_push M s' T w) (.not (substVar s T (.Var s' T) b)) =
          .Boolean true)
      then SmtValue.Boolean true else SmtValue.Boolean false)
    simp only [hw]
  · cases h

/-! ## The check -/

/-- The parameter and the body of a universal quantifier of one variable that `p` negates. -/
def negAll : Expr → Option (Id × Ty × Expr)
  | .PropNot (.Forall [.Param x T] b) => some (x, T, b)
  | _ => none

/-- The quantifiers of one variable that the assumption `p` assumes the negations of: `p`, or a
conjunct of `p`. -/
def negAlls : Expr → List (Id × Ty × Expr)
  | .PropAnd es => es.filterMap negAll
  | p => (negAll p).toList

/-- The evaluation of the call `c'` goes through an assumption of the negation of a universal
quantifier of one variable, `PropAssume (PropNot (Forall [x: T] b))`, or of a conjunction of such
negations and other propositions (`negAlls`), of the fragment (`inferForall`), over a sort without
reals, under the literals `K`: that of the body read from the equation of the function of `c'`, with
the arguments of `c'`, which have no variables, for its parameters, whose quantifier, with these
arguments, is `q` (`alphaQ`). -/
def bodyCxB (D : List Data) (S : List Sig) (eqs : List Equation) (K : List (SmtTerm × Bool))
    (q c' : SmtTerm) : Bool :=
  dataCheck D && (smtArgs c').all noVarB && eqs.any fun e =>
    decide (smtHead (lhsOf e) = smtHead c') && paramsB e.params (smtArgs c') &&
      goesW D S (sigOf e).params (substSmt (bindParams e.params (smtArgs c'))) K (fun e' =>
        match e' with
        | .PropAssume p _ => (negAlls p).any fun (x, T, b) =>
          inferForall D S (sigOf e).params (.Forall [.Param x T] b) && smtNoReal (trT D T) &&
            alphaQ (substSmt (bindParams e.params (smtArgs c'))
              (tr D S (sigOf e).params (.Forall [.Param x T] b))) q
        | _ => false) (bodyOf e)

/-- The negations of the instances of the counterexamples of `r.fresh` whose quantifiers the calls
of `J` assume the negations of (`bodyCxB`), guarded by the literals of these calls: for the step
`Step.skolem k q ψ`, whose clause is `(=> ψ q)`, where `q` fails, so does `ψ`. -/
def bodyCxClauses (D : List Data) (S : List Sig) (p : Paths) (J : List (SmtTerm × SmtTerm))
    (fresh : List Step) : List SmtTerm :=
  fresh.flatMap fun st => match st with
    | .skolem _ q ψ => J.filterMap fun g =>
        if decide (__smtx_typeof g.1 = .Bool) && decide (__smtx_typeof (__eo_to_smt ψ) = .Bool) &&
            bodyCxB D S p.eqs (p.under g.1) (__eo_to_smt q) g.2 then
          some (.imp g.1 (.not (__eo_to_smt ψ)))
        else none
    | _ => []

/-! ## Soundness -/

variable [FunTyping] [FunCodes]

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

omit [FunTyping] [FunCodes] in
theorem ftruth_allA_true_mem {A : Asm} {m : Int} {env : Env} :
    ∀ {es : List Expr}, ftruth_allA A G O P m env es = .Ok true →
      ∀ a ∈ es, ftruthA A G O P m env a = .Ok true
  | [], _, a, ha => by cases ha
  | e :: rest, h, a, ha => by
    rw [ftruth_allA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hb
        · exact ftruth_allA_true_mem h a ha
      · cases h
    · cases h
    · cases h

omit [FunTyping] [FunCodes] in
/-- Where an assumption holds, the quantifiers whose negations it assumes (`negAlls`) fail. -/
theorem ftruth_negAlls {A : Asm} {m : Int} {env : Env} {p : Expr}
    (h : ftruthA A G O P m env p = .Ok true) {x : Id} {T : Ty} {b : Expr}
    (hx : (x, T, b) ∈ negAlls p) :
    ftruthA A G O P m env (.Forall [.Param x T] b) = .Ok false ∧
      ∀ z, occurs_free z (.Forall [.Param x T] b) = true → occurs_free z p = true := by
  have hneg : ∀ {a : Expr}, negAll a = some (x, T, b) →
      ftruthA A G O P m env a = .Ok true →
      ftruthA A G O P m env (.Forall [.Param x T] b) = .Ok false ∧
        ∀ z, occurs_free z (.Forall [.Param x T] b) = true → occurs_free z a = true := by
    intro a ha hta
    unfold negAll at ha
    split at ha
    · next x' T' b' =>
      cases ha
      refine ⟨?_, fun z hz => by simpa [occurs_free] using hz⟩
      rw [ftruthA] at hta
      split at hta
      · next r hr =>
        cases r
        · exact hr
        · simp at hta
      · cases hta
      · cases hta
    · cases ha
  unfold negAlls at hx
  split at hx
  · next es =>
    obtain ⟨a, ha, hna⟩ := List.mem_filterMap.mp hx
    rw [ftruthA] at h
    obtain ⟨h1, h2⟩ := hneg hna (ftruth_allA_true_mem h a ha)
    refine ⟨h1, fun z hz => ?_⟩
    have hz' := h2 z hz
    simp only [occurs_free]
    clear h h1 h2 hx hna
    induction es with
    | nil => cases ha
    | cons e es ih =>
      rw [occurs_free_exprs]
      rcases List.mem_cons.mp ha with rfl | ha
      · simp [hz']
      · simp [ih ha]
  · exact hneg (Option.mem_toList.mp hx) h

omit [FunTyping] [FunCodes] in
/-- An assumption of the negation of a quantifier, alone or in a conjunction (`negAlls`), holds
where the quantifier fails. -/
theorem asmC_of_negAlls (hO : O.Sound) {env : Env} {p : Expr}
    (h : (asmC G O P).as env p = some true) {x : Id} {T : Ty} {b : Expr}
    (hx : (x, T, b) ∈ negAlls p) :
    asmC G O P env [.Param x T] b = some false := by
  rw [asmC, dstar] at h
  obtain ⟨m, hm⟩ := Inox.FMono.asmD_node_as_inv h
  obtain ⟨hf, hfv⟩ := ftruth_negAlls hm hx
  rw [ftruthA] at hf
  split at hf
  · next r hr =>
    cases hf
    have hc : capture (capture env p) (.Forall [.Param x T] b) = capture env (.Forall [.Param x T] b) :=
      Inox.FMono.capture_sub hfv
    rw [← Inox.FMono.asmD_capture, hc, Inox.FMono.asmD_capture] at hr
    exact (Inox.FMono.asmD_le_asmC hO _).1 _ _ _ _ hr
  · cases hf

/-- The quantifier of a counterexample whose negation a body assumes (`bodyCxB`), where evaluation
goes through the assumption in a call that gives a value, is false, in a program without
refinements. -/
theorem bodyCxB_sound [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G O P D S e) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {q c' : SmtTerm} (hpar : Called G O P D S M c') (h : bodyCxB D S eqs K q c' = true) :
    __smtx_model_eval M q = SmtValue.Boolean false := by
  simp only [bodyCxB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨hDc, hnv⟩, e, he, ⟨hhead, hparams⟩, hgo⟩ := h
  have hD : DataOk D := dataOk_of_check hDc
  have hF : FoData D := foData_of_check hDc
  obtain ⟨hs, hbody, hbty, hpe, hterm⟩ := hE e he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  simp only [lhsOf, hterm, decide_eq_true_eq, smtHead_spine, smtArgs_spine, smtHead, smtArgs,
    List.nil_append] at hhead hparams hnv hgo
  have hss : sigOf e = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hc' := fun m => hc0' m (hcalls m)
  have hM' : setConsts M (bindingValues M (bindParams e.params us)) =
      setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D))) := by
    rw [bindingValues_bindParams, hpe, hus]
  have hT : Through D S (sigOf e).params (substSmt (bindParams e.params us)) M
      (setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D)))) := by
    intro e' T' h'
    rw [← hM']
    exact eval_subst hσ M _ (noBinder_tr h')
  have hnvσ : ∀ q ∈ bindParams e.params us, noVarB q.2.2 = true :=
    fun q hq => hnv _ (mem_bindParams_snd hq)
  obtain ⟨bs, m, _w, hbs, hEnv, hev, -⟩ := hbody.run hvs (hcall.call hP hs hbody)
  obtain ⟨e', T', v', h', he', hm⟩ :=
    passed_of_goesW hO hty hS hP.data (call_ty' hO hty hS hP m) hbty _ _ hEnv hev _ hw' (hc' m)
      (hV' bs hbs) M _ hw hT K hK _ hgo
  dsimp only at hm
  split at hm
  swap
  · cases hm
  rename_i pa b0
  obtain ⟨⟨x, Tx, b⟩, hx, hm⟩ := List.any_eq_true.mp hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨hinf, hR⟩, hα⟩ := hm
  rw [fevalA] at he'
  split at he'
  swap
  · cases he'
  swap
  · cases he'
  rename_i has
  have hfalse := asmC_of_negAlls hO has hx
  rcases inferForall_spec hF hinf with ⟨x', T'', b', heq, hB, hib, hsafe⟩ |
    ⟨ps, b', heq, hlen, -⟩
  · simp only [Expr.Forall.injEq, List.cons.injEq, Param.Param.injEq, and_true] at heq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
    have hb : HasTy D S ((x, Tx) :: (sigOf e).params) b .BooleanType :=
      infer_sound hD hF S _ b .bool hib
    have hBd : EnvBd (sigOf e).params (Env.Env (bind_types [] [] []) bs) := fun y U hy => by
      obtain ⟨u', hu', -⟩ := bind_lookup (sigOf e).params vs bs hbs hvs y U hy
      exact ⟨u', hu'⟩
    have hQ := ev_forall hO hS hP.data hpl hB hR hb
      (fun m => ev hO hty hS hP.data (call_ty' hO hty hS hP m) hb)
      (fun _ m => noStuck hO hty hS hP.data (call_ty' hO hty hS hP m) hb hsafe) _ false hEnv hBd
      hfalse _ hw' hc' (hV' _ hbs)
    have hqo : quantOnly (tr D S (sigOf e).params (.Forall [.Param x Tx] b)) = true :=
      quantOnly_tr_foralls (ps := [(x, Tx)]) hb
    rw [← alphaQ_eval hα M, eval_substQ (fun b hb => ⟨(hσ b hb).1, (hσ b hb).2, hnvσ b hb⟩) M _
      hqo, hM']
    exact hQ
  · have := congrArg (fun e => match e with | Expr.Forall ps _ => ps.length | _ => 0) heq
    simp at this
    omega

/-- The clauses of `bodyCxClauses` hold, in a program without refinements, where the clauses of the
counterexample steps do. -/
theorem bodyCxClauses_sound [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P)
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    (hE : ∀ e ∈ p.eqs, EqBody G O P D S e) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {fresh : List Step}
    (hsk : ∀ k q ψ, Step.skolem k q ψ ∈ fresh →
      __smtx_model_eval M (.imp (__eo_to_smt ψ) (__eo_to_smt q)) = SmtValue.Boolean true)
    {c : SmtTerm} (hc : c ∈ bodyCxClauses D S p J fresh) :
    __smtx_model_eval M c = SmtValue.Boolean true := by
  simp only [bodyCxClauses, List.mem_flatMap] at hc
  obtain ⟨st, hst, hc⟩ := hc
  split at hc
  swap
  · cases hc
  rename_i k q ψ
  obtain ⟨g, hg, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  swap
  · cases hc
  rename_i hb
  cases hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hgt, hψt⟩, hb⟩ := hb
  show __smtx_model_eval_imp (__smtx_model_eval M g.1) (__smtx_model_eval M (.not (__eo_to_smt ψ))) = _
  obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hgt
  obtain ⟨bψ, hbψ⟩ := eval_bool hty hM.wf hψt
  cases bg
  · rw [hbg]
    simp only [__smtx_model_eval, hbψ]
    cases bψ <;> rfl
  · have hK := kSound_under hty hM.wf (kSound_append
      (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g.1 true hbg)) hM.known)
    have hpar := hJ g hg hbg
    have hq := bodyCxB_sound hO hty hS hP hpl hE hM.wf hM.calls hK hpar hb
    have hi := hsk k q ψ hst
    simp only [__smtx_model_eval, hq, hbψ] at hi
    rw [hbg]
    simp only [__smtx_model_eval, hbψ]
    cases bψ
    · rfl
    · exfalso
      revert hi
      decide

end Sound

end Inox.Bridge
