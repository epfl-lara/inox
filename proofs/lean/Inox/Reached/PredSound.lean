/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.Sound
import Inox.Reached.PredCheck
import Inox.QuantSubst
import Inox.SubstVar

/-!
# The unfoldings of predicates hold

Where a solution makes an expression of the query hold, each of its conjuncts holds, and so does a
call of a predicate among them. Its arguments then have values, at which the call holds, so that
the term of the call is true in the models where the calls of the predicates agree with their
truth (`pev`), and so is the term of the body of the predicate with its parameters set to these
values (`pcall_eval`). Substituting the terms of the arguments for the parameters of the body,
which has no binders but quantifiers, gives the same value (`eval_substQ`), so the instance of the
equation at these arguments holds (`predEq_sound`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-- The equation `e` is that of the predicate read from it, with the body read from it. -/
def PredEq (G : Graph) (P : Program) (D : List Data) (S : List Sig) (e : Equation) : Prop :=
  sigOf e ∈ S ∧ HasBody G P (sigOf e) (bodyOf e) ∧ e.params = ptys D (sigOf e).params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (sigOf e).params (bodyOf e))

section
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem ftruth_all_mem {A : Asm} {n : Int} {env : Env} :
    ∀ {es : List Expr}, ftruth_allA A G O P n env es = .Ok true →
      ∀ e ∈ es, ftruthA A G O P n env e = .Ok true
  | [], _, _, he => by cases he
  | e :: es, h, e', he' => by
    rw [ftruth_allA] at h
    split at h
    · rename_i b hb
      cases b
      · cases h
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hb
        · exact ftruth_all_mem h e' he'
    · cases h
    · cases h

/-- A conjunct of a proposition that holds is a proposition that holds. -/
theorem conj_holds {Γ : List (Id × Ty)} {pc : Bool} {n : Int} {env : Env} {q c : Expr}
    (hq : PTy D S pc Γ q) (ht : ftruth G O P n env q = .Ok true) (hc : c ∈ conjuncts q) :
    PTy D S pc Γ c ∧ ftruth G O P n env c = .Ok true := by
  unfold conjuncts at hc
  split at hc
  · rename_i es
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨hq, ht⟩
    · refine ⟨?_, ?_⟩
      · cases hq with
        | bool h => cases h
        | and h => exact h c hc
      · rw [ftruthA] at ht
        exact ftruth_all_mem ht c hc
  · rcases List.mem_singleton.mp hc with rfl
    exact ⟨hq, ht⟩

/-- A call that is a Boolean of the fragment calls a function that is not a predicate. -/
theorem hasTy_call_inv {Γ : List (Id × Ty)} :
    ∀ {e : Expr} {T : Ty}, HasTy D S Γ e T → ∀ {f : Id} {tps : List Ty} {args : List Expr},
      e = .FunctionInvocation f tps args → ∃ s, findSig S f = some s ∧ s.prop = false := by
  intro e T h
  cases h <;> intro f tps args heq <;> (try cases heq)
  case invoke s _ hs _ hp _ => exact ⟨s, hs, hp⟩

end

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem smtHead_uconst_spine (s : native_String) (T : SmtType) (us : List SmtTerm) :
    smtHead (spine (.UConst s T) us) = .UConst s T := by
  rw [smtHead_spine]; rfl

theorem smtArgs_uconst_spine (s : native_String) (T : SmtType) (us : List SmtTerm) :
    smtArgs (spine (.UConst s T) us) = us := by
  rw [smtArgs_spine]; rfl

theorem typeof_or_bool' {x y : SmtTerm} (h : __smtx_typeof (SmtTerm.or x y) = SmtType.Bool) :
    __smtx_typeof x = SmtType.Bool ∧ __smtx_typeof y = SmtType.Bool := by
  simp only [__smtx_typeof, native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.Bool <;> by_cases h2 : __smtx_typeof y = SmtType.Bool <;>
    simp_all

/-- What `instImp` decides: where the quantifier `B` holds, so does the local symbol. -/
theorem holdsK_sound {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    ∀ (t : SmtTerm), holdsK K t = true → __smtx_model_eval M t = .Boolean true
  | t, h => by
    cases t
    case and x y =>
      simp only [holdsK, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
      rcases h with h | ⟨hx, hy⟩
      · exact hK _ h
      · simp only [__smtx_model_eval, holdsK_sound hK x hx, holdsK_sound hK y hy]; rfl
    case not z =>
      simp only [holdsK, Bool.or_eq_true, List.contains_iff_mem] at h
      rcases h with h | h
      · exact hK _ h
      · have hz := hK _ h
        simp only at hz
        simp only [__smtx_model_eval, hz]; rfl
    case Boolean b =>
      cases b
      · simp only [holdsK, Bool.or_eq_true, List.contains_iff_mem, Bool.false_eq_true,
          or_false] at h
        exact hK _ h
      · rfl
    all_goals
      simp only [holdsK, Bool.or_eq_true, List.contains_iff_mem, Bool.false_eq_true,
        or_false] at h
      exact hK _ h

theorem guardK_sound {M : SmtModel} {fresh : List Step}
    (hfr : ∀ st ∈ fresh, ∀ t ∈ st.clauses, __smtx_model_eval M (__eo_to_smt t) = .Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {g : SmtTerm} (h : guardK fresh K g = true) :
    __smtx_model_eval M g = .Boolean true := by
  simp only [guardK, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨st, hst, h⟩
  · exact holdsK_sound hK g h
  · cases st with
    | define c rhs =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hc, hr⟩ := h
      have hcl := hfr _ hst (Extend.mkEq c rhs) (by simp [Step.clauses])
      rw [eo_to_smt_mkEq] at hcl
      rw [← hc]
      exact Inox.eval_eq_bool hcl (holdsK_sound hK _ hr)
    | _ => simp at h

theorem instImp_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {fresh : List Step}
    (hfr : ∀ st ∈ fresh, ∀ t ∈ st.clauses, __smtx_model_eval M (__eo_to_smt t) = .Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {B : SmtTerm} {c : native_String}
    {cT : SmtType} (h : instImp fresh K B c cT = true)
    (hB : __smtx_model_eval M B = .Boolean true) :
    __smtx_model_eval M (.UConst c cT) = .Boolean true := by
  unfold instImp at h
  split at h
  swap
  · cases h
  rename_i s T b
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨hnb, hbt⟩, hT⟩, st, hst, h⟩ := h
  cases st with
  | defineGuarded c' g' rhs' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨⟨hc', hg'⟩, kc, -, hkT, hr⟩ := h
    have hcl := hfr _ hst (Extend.mkImp g' (Extend.mkEq c' rhs')) (by simp [Step.clauses])
    rw [eo_to_smt_mkImp, eo_to_smt_mkEq] at hcl
    have hgv := guardK_sound hfr hK hg'
    have heq : __smtx_model_eval M (.eq (__eo_to_smt c') (__eo_to_smt rhs')) = .Boolean true := by
      rcases imp_true hcl with h0 | h0
      · rw [hgv] at h0; cases h0
      · exact h0
    have hinst : __smtx_model_eval M (substVar s T (.UConst kc.1 T) b) = .Boolean true :=
      forall_inst hw hnb hT (fun w hwT hwc => eval_bool hty (wf_push hw s hwT hwc) hbt) hB
    have hrv : __smtx_model_eval M (__eo_to_smt rhs') = .Boolean true := by
      rcases hr with hr | hr
      · rw [hr]; exact hinst
      · rw [hr]; simp only [__smtx_model_eval, hinst]; rfl
    rw [← hc']
    exact Inox.eval_eq_bool heq hrv
  | _ => simp at h

/-- What `implies` decides: where `B` holds, so does `R`. -/
theorem implies_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {fresh : List Step}
    (hfr : ∀ st ∈ fresh, ∀ t ∈ st.clauses, __smtx_model_eval M (__eo_to_smt t) = .Boolean true)
    : ∀ (K : List (SmtTerm × Bool)) (n : Nat) (B R : SmtTerm), KSound M K →
      implies fresh K n B R = true → __smtx_typeof R = .Bool →
      __smtx_model_eval M B = .Boolean true → __smtx_model_eval M R = .Boolean true
  | _, 0, _, _, _, h, _, _ => by simp [implies] at h
  | K, n + 1, B, R, hK, h, hR, hB => by
    simp only [implies, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · subst h; exact hB
    · split at h
      · simp only [__smtx_model_eval] at hB; cases hB
      · rename_i B1 B2
        simp only [Bool.and_eq_true] at h
        rcases or_eq_true (show __smtx_model_eval_or _ _ = _ from hB) with h1 | h2
        · exact implies_sound hty hw hfr K n B1 R hK h.1 hR h1
        · exact implies_sound hty hw hfr K n B2 R hK h.2 hR h2
      · cases h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨-, h⟩ := h
      split at h
      · rename_i R1 R2
        obtain ⟨h1t, h2t⟩ := typeof_or_bool' hR
        obtain ⟨b1, hb1⟩ := eval_bool hty hw h1t
        obtain ⟨b2, hb2⟩ := eval_bool hty hw h2t
        show __smtx_model_eval_or _ _ = _
        rw [hb1, hb2]
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · have := implies_sound hty hw hfr K n B R1 hK h h1t hB
          rw [hb1] at this; cases this; rfl
        · cases b1
          · have hK' : KSound M ((R1, false) :: K) := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hb1
              · exact hK p hp
            have := implies_sound hty hw hfr _ n B R2 hK' h h2t hB
            rw [hb2] at this; cases this; rfl
          · rfl
      · exact instImp_sound hty hw hfr hK h hB
      · cases h

/-- An unfolding of a predicate whose call is a conjunct of an expression of the query that holds
is true in the models of the clauses of the steps where the calls of the functions and of the
predicates and the variables agree. -/
theorem predEq0_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P) (hPB : PredBodies G P D S)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, (sigOf e).prop = true → PredEq G P D S e)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {qs : List Expr}
    (hQ : ∀ q ∈ qs, PTy D S true Γ q ∧ ∃ n, ftruth G O P n env q = .Ok true)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M)
    (hpc : ∀ m, PCallsOk G O P D S m M) (hV : VarsOk D Γ env M) {fresh : List Step}
    (hfr : ∀ st ∈ fresh, ∀ t ∈ st.clauses, __smtx_model_eval M (__eo_to_smt t) = .Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {lhs rhs : SmtTerm}
    (h : predEq0 D S Γ eqs qs fresh K lhs rhs = true) :
    __smtx_model_eval M (.eq lhs rhs) = .Boolean true := by
  simp only [predEq0, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, hcall⟩, hRt⟩, e, he, h⟩ := h
  obtain ⟨⟨⟨⟨⟨hpr, hhead⟩, hparams⟩, hnv⟩, hq⟩, himp⟩ := h
  simp only [queryCall, List.any_eq_true] at hcall
  obtain ⟨q, hq', c, hc', hm⟩ := hcall
  split at hm
  swap
  · cases hm
  rename_i f args
  have htr : tr D S Γ (.FunctionInvocation f [] args) = lhs := of_decide_eq_true hm
  obtain ⟨hPq, n, hn⟩ := hQ q hq'
  obtain ⟨hPc, hct⟩ := conj_holds hPq hn hc'
  have hlhs : __smtx_model_eval M lhs = .Boolean true := by
    rw [← htr]
    exact pev hO hty hS hP.data hpl (fun m => call_ty' hO hty hS hP m) hPc n env true hEnv hct M
      hw hc (fun _ => hpc) hV
  obtain ⟨hsS, hb, hpe, hterm⟩ := hE e he hpr
  have hlhsOf : smtHead (lhsOf e) = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty := by
    simp only [lhsOf, hterm, smtHead_uconst_spine]
  cases hPc with
  | bool hB =>
    obtain ⟨s', hs', hp'⟩ := hasTy_call_inv hB rfl
    rw [← htr] at hhead
    simp only [tr, hs', smtHead_uconst_spine, hlhsOf] at hhead
    have hn' : (sigOf e).name = s'.name :=
      (nm_inj (uconst_inj hhead)).trans (findSig_spec hs').2.symm
    have := sig_eq_of_name hS.nodup hsS (findSig_spec hs').1 hn'
    rw [this, hp'] at hpr; cases hpr
  | @call s _ _ hs hp _ hl hargs =>
    rw [ftruth_call] at hct
    cases hvs : feval_list G O P n env args with
    | Stuck => simp only [hvs] at hct; cases hct
    | OutOfFuel => simp only [hvs] at hct; cases hct
    | Ok vs =>
    simp only [hvs] at hct
    obtain ⟨hvsT, hvsM⟩ := ev_list hEnv args (s.params.map Prod.snd) vs (by simpa using hl)
      (fun p hp => ev hO hty hS hP.data (call_ty' hO hty hS hP n) (hargs p hp)) hvs
    have hlt : lhs = spine (.UConst (nm s.name) (s.toDef D).ty) (args.map (tr D S Γ)) := by
      rw [← htr]; simp only [tr, hs, trs_eq]
    have hmem := (findSig_spec hs).1
    rw [hlt, smtHead_uconst_spine, hlhsOf] at hhead
    have hss : sigOf e = s := sig_eq_of_name hS.nodup hsS hmem (nm_inj (uconst_inj hhead))
    rw [hlt, smtArgs_uconst_spine] at hparams hnv himp
    rw [hterm] at hq himp
    simp only [List.all_eq_true] at hnv
    simp only [quantOnly, Bool.and_eq_true] at hq
    simp only at himp
    obtain ⟨hσ, -⟩ := params_of_paramsB hty hw hparams
    have hbody : __smtx_model_eval M (substSmt (bindParams e.params (args.map (tr D S Γ)))
        (tr D S (sigOf e).params (bodyOf e))) = .Boolean true := by
      rw [eval_substQ (fun b hb => ⟨(hσ b hb).1, (hσ b hb).2,
        hnv _ (mem_bindParams_snd hb)⟩) M _ hq.2, bindingValues_bindParams, hpe,
        hvsM M hw (hc n) hV]
      subst hss
      exact pcall_eval hO hty hS hP hpl hPB hw hc hmem hpr hb hvsT
        (by rw [← ptruth_tenv hP hmem n (env_types env)]; exact hct)
    have hrhs := implies_sound hty hw hfr _ _ _ _ hK himp hRt hbody
    show __smtx_model_eval_eq _ _ = _
    rw [hlhs, hrhs]; rfl

/-- An unfolding of a predicate that `predEq` accepts holds. -/
theorem predEq_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P) (hPB : PredBodies G P D S)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, (sigOf e).prop = true → PredEq G P D S e)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {qs : List Expr}
    (hQ : ∀ q ∈ qs, PTy D S true Γ q ∧ ∃ n, ftruth G O P n env q = .Ok true)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M)
    (hpc : ∀ m, PCallsOk G O P D S m M) (hV : VarsOk D Γ env M) {fresh : List Step}
    (hfr : ∀ st ∈ fresh, ∀ t ∈ st.clauses, __smtx_model_eval M (__eo_to_smt t) = .Boolean true)
    {φ : SmtTerm} (h : predEq D S Γ eqs qs fresh φ = true) :
    __smtx_model_eval M φ = .Boolean true := by
  unfold predEq at h
  split at h
  · rename_i g lhs rhs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨bg, hbg⟩ := eval_bool hty hw h.1
    show __smtx_model_eval_imp _ _ = _
    cases bg
    · obtain ⟨b, hb⟩ := eval_eq_bool' (__smtx_model_eval M lhs) (__smtx_model_eval M rhs)
      rw [hbg, show __smtx_model_eval M (.eq lhs rhs) = _ from hb]
      cases b <;> rfl
    · rw [predEq0_sound hO hty hS hP hpl hPB hE hEnv hQ hw hc hpc hV hfr (lits_sound _ true hbg)
        h.2]
      exact eval_imp_true hty hw h.1
  · exact predEq0_sound hO hty hS hP hpl hPB hE hEnv hQ hw hc hpc hV hfr (fun _ hp => by cases hp) h
  · cases h

end Sound

end Inox.Bridge
