/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Quant

/-!
# Propositions and predicates

A predicate is a function whose body is a proposition (`Sig.prop`): its calls evaluate to
propositions, which the semantics doesn't decide by evaluation, and whether they hold is their
truth (`ftruth`). The model has, at the arguments of a predicate, whether its call holds
(`PCallsOk`).

The propositions of the fragment (`PTy`) are the Booleans of the fragment, the universal
quantifiers of parameters of `QBinder` over such Booleans, the calls of predicates to arguments of
the fragment, and the connectives of propositions over propositions. Their term is the
translation of the connectives of Booleans, and where a proposition holds or fails, its term is
true or false, in the models where the calls of the functions and of the predicates agree
(`pev`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics
open Inox.FMono

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

variable {D : List Data}

/-- `e` is a proposition of the fragment, where the functions have the signatures `S` and the
variables the types `Γ`, which calls predicates when `pc` is set. -/
inductive PTy (D : List Data) (S : List Sig) (pc : Bool) : List (Id × Ty) → Expr → Prop where
  | bool {Γ : List (Id × Ty)} {e : Expr} : HasTy D S Γ e .BooleanType → PTy D S pc Γ e
  | all {Γ : List (Id × Ty)} {ps : List (Id × Ty)} {q : Expr} : ps ≠ [] →
      (∀ p ∈ ps, QBinder D S p.1 p.2) → (∀ p ∈ ps, smtNoReal (trT D p.2) = true) →
      (ps.map Prod.fst).Nodup → HasTy D S (ps ++ Γ) q .BooleanType →
      PTy D S pc Γ (.Forall (ps.map fun p => .Param p.1 p.2) q)
  | and {Γ : List (Id × Ty)} {es : List Expr} : (∀ e ∈ es, PTy D S pc Γ e) → PTy D S pc Γ (.PropAnd es)
  | or {Γ : List (Id × Ty)} {es : List Expr} : (∀ e ∈ es, PTy D S pc Γ e) → PTy D S pc Γ (.PropOr es)
  | not {Γ : List (Id × Ty)} {a : Expr} : PTy D S pc Γ a → PTy D S pc Γ (.PropNot a)
  | implies {Γ : List (Id × Ty)} {a b : Expr} : PTy D S pc Γ a → PTy D S pc Γ b →
      PTy D S pc Γ (.PropImplies a b)
  | equals {Γ : List (Id × Ty)} {a b : Expr} : PTy D S pc Γ a → PTy D S pc Γ b →
      PTy D S pc Γ (.PropEquals a b)
  | ite {Γ : List (Id × Ty)} {c a b : Expr} : PTy D S pc Γ c → PTy D S pc Γ a → PTy D S pc Γ b →
      PTy D S pc Γ (.PropIf c a b)
  | call {Γ : List (Id × Ty)} {s : Sig} {args : List Expr} : pc = true → findSig S s.name = some s →
      s.prop = true → s.ret = .BooleanType → args.length = s.params.length →
      (∀ p ∈ args.zip (s.params.map Prod.snd), HasTy D S Γ p.1 p.2) →
      PTy D S pc Γ (.FunctionInvocation s.name [] args)

theorem HasBody.unique {G : Graph} {P : Program} {s : Sig} {b b' : Expr} (h : HasBody G P s b)
    (h' : HasBody G P s b') : b = b' := by
  obtain ⟨-, h⟩ := h
  obtain ⟨-, h'⟩ := h'
  cases P
  dsimp only at h h'
  rw [h] at h'
  cases h'
  rfl

/-- A formula of the fragment is a proposition of the fragment. -/
theorem PTy.of_formula {pc : Bool} {Γ : List (Id × Ty)} {p : Expr} (h : Formula D S Γ p)
    (hR : qNoReal (tr D S Γ p) = true) : PTy D S pc Γ p := by
  cases h with
  | leaf h => exact .bool h
  | @forall_ x T b hb hq =>
    have hR' := qNoReal_forall hR
    exact .all (ps := [(x, T)]) (by simp) (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact hb) (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact hR' _ (List.mem_singleton_self _))
      (by simp) hq
  | foralls hne hB hn hq =>
    have hR' := qNoReal_forall hR
    exact .all hne hB (fun p hp => hR' p (by simpa [paramPairs_map] using hp)) hn hq

theorem eval_exs_bool (M : SmtModel) (k : native_String × SmtType)
    (ks : List (native_String × SmtType)) (t : SmtTerm) :
    ∃ b, __smtx_model_eval M (exs (k :: ks) t) = .Boolean b := by
  classical
  obtain ⟨s, T⟩ := k
  simp only [exs]
  show ∃ b, (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M.usortDom w = true ∧
      __smtx_model_eval (native_model_push M s T w) (exs ks t) = .Boolean true)
    then SmtValue.Boolean true else SmtValue.Boolean false) = _
  split
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- The term of a proposition is a Boolean in a well-formed model. -/
theorem ptr_bool (hty : LogosTyping) {S : List Sig} (hS : SigOk D S) {Γ : List (Id × Ty)}
    {e : Expr} {pc : Bool} (h : PTy D S pc Γ e) {M : SmtModel} (hw : model_wf M) :
    ∃ b, __smtx_model_eval M (tr D S Γ e) = .Boolean b := by
  induction h with
  | bool h => exact Inox.Extend.eval_bool hty hw (tr_typeof hS h)
  | @all ps q hne _ _ _ =>
    obtain ⟨k, ks, hks⟩ : ∃ k ks, ptys D ps = k :: ks := by
      cases ps with
      | nil => exact absurd rfl hne
      | cons p ps => exact ⟨_, _, rfl⟩
    simp only [tr, paramPairs_map, hks]
    obtain ⟨b, hb⟩ := eval_exs_bool M k ks
      (.not (substSmt (boundSubst (k :: ks)) (tr D S (ps ++ Γ) q)))
    rw [eval_not_def, hb]
    exact ⟨!b, rfl⟩
  | @and es hes ih =>
    clear hes
    simp only [tr, trs_eq]
    induction es with
    | nil => exact ⟨true, rfl⟩
    | cons e es ihl =>
      obtain ⟨b, hb⟩ := ih e (.head _)
      obtain ⟨c, hc⟩ := ihl (fun e' he' => ih e' (.tail _ he'))
      simp only [List.map_cons, andT, __smtx_model_eval, hb, hc]
      exact ⟨_, rfl⟩
  | @or es hes ih =>
    clear hes
    simp only [tr, trs_eq]
    induction es with
    | nil => exact ⟨false, rfl⟩
    | cons e es ihl =>
      obtain ⟨b, hb⟩ := ih e (.head _)
      obtain ⟨c, hc⟩ := ihl (fun e' he' => ih e' (.tail _ he'))
      simp only [List.map_cons, orT, __smtx_model_eval, hb, hc]
      exact ⟨_, rfl⟩
  | not _ ih =>
    obtain ⟨b, hb⟩ := ih
    simp only [tr, __smtx_model_eval, hb]
    exact ⟨_, rfl⟩
  | implies _ _ iha ihb =>
    obtain ⟨b, hb⟩ := iha
    obtain ⟨c, hc⟩ := ihb
    simp only [tr, __smtx_model_eval, hb, hc]
    exact ⟨_, rfl⟩
  | equals _ _ iha ihb =>
    obtain ⟨b, hb⟩ := iha
    obtain ⟨c, hc⟩ := ihb
    simp only [tr, __smtx_model_eval, hb, hc]
    exact ⟨_, rfl⟩
  | ite _ _ _ ihc iha ihb =>
    obtain ⟨b, hb⟩ := ihc
    obtain ⟨c, hc⟩ := iha
    obtain ⟨d, hd⟩ := ihb
    simp only [tr, __smtx_model_eval, hb, hc, hd]
    cases b <;> exact ⟨_, rfl⟩
  | @call s args _ hs _ hret hl hargs =>
    have hmem := (findSig_spec hs).1
    apply Inox.Extend.eval_bool hty hw
    have h2 : __smtx_typeof (tr D S Γ (.FunctionInvocation s.name [] args)) = trT D s.ret := by
      simp only [tr, hs, trs_eq]
      apply typeof_spine hS.data s.params _ _ rfl
        (typeof_uconst_wf (toDef_ty_wf hS.data (hS.params s hmem) (hS.ret s hmem)))
      apply forall₂_map_left
      exact forall₂_of_zip_map (g := Prod.snd)
        (R := fun a T => __smtx_typeof (tr D S Γ a) = trT D T)
        (by simpa using hl) (fun p hp => tr_typeof hS (hargs p hp)) (hS.params s hmem)
    rw [h2, hret]; rfl

/-! ## The agreement of propositions -/

section Agree
variable {G : Graph} {O : Oracle} {P : Program} {S : List Sig}

/-- Whether the call of the predicate `f` to the values `vs` with `n` fuel holds or fails: the
truth of the proposition that it evaluates to. -/
noncomputable def ptruth (G : Graph) (O : Oracle) (P : Program) (n : Int) (f : Id) (tenv : List TypeBinding)
    (vs : List Value) : Result Bool :=
  leafT (fcall G O P n f [] tenv vs) fun t penv =>
    if n ≤ 0 then .OutOfFuel else if propForm t then ftruth G O P (n - 1) penv t else .Stuck

/-- The calls of the predicates of `S` with `n` fuel that hold or fail are true or false in `M`. -/
def PCallsOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (n : Int)
    (M : SmtModel) : Prop :=
  ∀ s ∈ S, s.prop = true → ∀ tenv vs b, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    ptruth G O P n s.name tenv vs = .Ok b →
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty)) (vs.map (trV D)) =
      .Boolean b

theorem ftruth_call (n : Int) (env : Env) (f : Id) (args : List Expr) :
    ftruth G O P n env (.FunctionInvocation f [] args) =
      match feval_list G O P n env args with
      | .Ok vs => ptruth G O P n f (env_types env) vs
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA]
  cases h : feval_list G O P n env args <;> simp only [h] <;> rfl

/-- Where a proposition of the fragment holds or fails with `n` fuel, its term is true or false
in the models where the calls of the functions and of the predicates and the variables agree. -/
theorem pev (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hpl : ProgPlain D P) (hct : ∀ m, CallTy G O P D S m) {Γ : List (Id × Ty)} {e : Expr}
    {pc : Bool} (h : PTy D S pc Γ e) : ∀ n env b, EnvTy D Γ env → ftruth G O P n env e = .Ok b →
      ∀ M, model_wf M → (∀ m, CallsOk G O P D S m M) → (pc = true → ∀ m, PCallsOk G O P D S m M) →
        VarsOk D Γ env M → __smtx_model_eval M (tr D S Γ e) = .Boolean b := by
  induction h with
  | bool he =>
    intro n env b hE ht M hw hc _ hV
    have hev := ev hO hty hS hPD (hct n) he
    have hb := ftruth_bool ht (bool_of_ev hev hE)
    exact (hev env _ hE hb).2 M hw (hc n) hV
  | @all ps q hne hB hR hn hq =>
    intro n env b hE ht M hw hc _ hV
    rw [ftruthA] at ht
    split at ht
    · rename_i r hr
      cases ht
      exact ev_foralls hO hS hPD hpl hne hB hR hn hq (fun m => ev hO hty hS hPD (hct m) hq)
        env _ hE hr M hw hc hV
    · cases ht
  | @and es hes ih =>
    intro n env b hE ht M hw hc hpc hV
    rw [ftruthA] at ht
    simp only [tr, trs_eq]
    induction es generalizing b with
    | nil => rw [ftruth_allA] at ht; cases ht; rfl
    | cons e es ihl =>
      rw [ftruth_allA] at ht
      split at ht
      · rename_i c hc'
        have he := ih e (.head _) n env c hE hc' M hw hc hpc hV
        have hrest := ptr_bool hty hS (PTy.and (fun e' he' => hes e' (.tail _ he'))) hw
        simp only [tr, trs_eq] at hrest
        obtain ⟨r, hr⟩ := hrest
        cases c
        · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at ht
          cases ht
          simp only [List.map_cons, andT, __smtx_model_eval, he, hr]; rfl
        · rw [dite_eq_left_of_eq_true (eq_true rfl)] at ht
          have := ihl (fun e' he' => hes e' (.tail _ he')) (fun e' he' => ih e' (.tail _ he')) b ht
          simp only [List.map_cons, andT, __smtx_model_eval, he, this]; rfl
      · cases ht
      · cases ht
  | @or es hes ih =>
    intro n env b hE ht M hw hc hpc hV
    rw [ftruthA] at ht
    simp only [tr, trs_eq]
    induction es generalizing b with
    | nil => rw [ftruth_anyA] at ht; cases ht; rfl
    | cons e es ihl =>
      rw [ftruth_anyA] at ht
      split at ht
      · rename_i c hc'
        have he := ih e (.head _) n env c hE hc' M hw hc hpc hV
        have hrest := ptr_bool hty hS (PTy.or (fun e' he' => hes e' (.tail _ he'))) hw
        simp only [tr, trs_eq] at hrest
        obtain ⟨r, hr⟩ := hrest
        cases c
        · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at ht
          have := ihl (fun e' he' => hes e' (.tail _ he')) (fun e' he' => ih e' (.tail _ he')) b ht
          simp only [List.map_cons, orT, __smtx_model_eval, he, this]; rfl
        · rw [dite_eq_left_of_eq_true (eq_true rfl)] at ht
          cases ht
          simp only [List.map_cons, orT, __smtx_model_eval, he, hr]; rfl
      · cases ht
      · cases ht
  | not _ ih =>
    intro n env b hE ht M hw hc hpc hV
    rw [ftruthA] at ht
    split at ht
    · rename_i c hc'
      cases ht
      simp only [tr, __smtx_model_eval, ih n env c hE hc' M hw hc hpc hV]; rfl
    · cases ht
    · cases ht
  | implies ha hb iha ihb =>
    intro n env b hE ht M hw hc hpc hV
    rw [ftruthA] at ht
    split at ht
    · rename_i c hc'
      have h1 := iha n env c hE hc' M hw hc hpc hV
      obtain ⟨r, hr⟩ := ptr_bool hty hS hb hw
      cases c
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at ht
        cases ht
        simp only [tr, __smtx_model_eval, h1, hr]; rfl
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at ht
        simp only [tr, __smtx_model_eval, h1, ihb n env b hE ht M hw hc hpc hV]; rfl
    · cases ht
    · cases ht
  | equals _ _ iha ihb =>
    intro n env b hE ht M hw hc hpc hV
    rw [ftruthA] at ht
    split at ht
    · rename_i c hc'
      split at ht
      · rename_i d hd
        cases ht
        simp only [tr, __smtx_model_eval, iha n env c hE hc' M hw hc hpc hV,
          ihb n env d hE hd M hw hc hpc hV]
        cases c <;> cases d <;> rfl
      · cases ht
      · cases ht
    · cases ht
    · cases ht
  | ite _ _ _ ihc iha ihb =>
    intro n env b hE ht M hw hc hpc hV
    rw [ftruthA] at ht
    split at ht
    · rename_i c hc'
      have h1 := ihc n env c hE hc' M hw hc hpc hV
      cases c
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at ht
        simp only [tr, __smtx_model_eval, h1, ihb n env b hE ht M hw hc hpc hV]; rfl
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at ht
        simp only [tr, __smtx_model_eval, h1, iha n env b hE ht M hw hc hpc hV]; rfl
    · cases ht
    · cases ht
  | @call s args hpc' hs hp _ hl hargs =>
    intro n env b hE ht M hw hc hpc hV
    rw [ftruth_call] at ht
    split at ht
    · rename_i vs hvs
      have hmem := (findSig_spec hs).1
      obtain ⟨hvsT, hvsM⟩ := ev_list hE args (s.params.map Prod.snd) vs (by simpa using hl)
        (fun p hp => ev hO hty hS hPD (hct n) (hargs p hp)) hvs
      simp only [tr, hs, trs_eq]
      rw [eval_spine M _ _ rfl, hvsM M hw (hc n) hV]
      exact hpc hpc' n s hmem hp _ vs b hvsT ht
    · cases ht
    · cases ht

/-- The bodies of the predicates are propositions of the fragment over their parameters that
call no predicate. -/
def PredBodies (G : Graph) (P : Program) (D : List Data) (S : List Sig) : Prop :=
  ∀ s ∈ S, s.prop = true → ∀ body, HasBody G P s body → PTy D S false s.params body

theorem ptruth_tenv (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) (n : Int)
    (tenv : List TypeBinding) (vs : List Value) :
    ptruth G O P n s.name tenv vs = ptruth G O P n s.name [] vs := by
  unfold ptruth; rw [call_tenv hP hs]

/-- A call of a predicate holds or fails as its body does, with the parameters bound. -/
theorem ptruth_body (hO : O.Sound) {s : Sig} {body : Expr} (hb : HasBody G P s body) {n : Int}
    {vs : List Value} {b : Bool} (h : ptruth G O P n s.name [] vs = .Ok b) :
    ∃ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs ∧
      ftruth G O P n (Env.Env (bind_types [] [] []) bs) body = .Ok b := by
  unfold ptruth at h
  by_cases hn : n ≤ 0
  · rw [fcall_zero hn] at h; cases h
  rw [fcall_body hb hn] at h
  cases hbs : bind_all (s.params.map Prod.fst) vs with
  | Stuck => rw [hbs] at h; cases h
  | OutOfFuel => rw [hbs] at h; cases h
  | Ok bs =>
    rw [hbs] at h
    simp only [hn, ↓reduceIte] at h
    refine ⟨bs, rfl, ?_⟩
    by_cases hf : propForm body = false
    · rw [ftruthA_leaf _ _ _ _ _ _ hf]; simp only [hn, ↓reduceIte]
      cases hv : feval G O P (n - 1) (Env.Env (bind_types [] [] []) bs) body with
      | Ok v =>
        rw [(feval_mono_all hO (by omega : n - 1 ≤ n) body _).ok hv]
        rw [hv] at h; exact h
      | Stuck => rw [hv] at h; cases h
      | OutOfFuel => rw [hv] at h; cases h
    · have hp : propForm body = true := by simpa using hf
      rw [feval_propForm hp] at h
      simp only [leafT, hp, if_true] at h
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at h
      exact (ftruth_mono_allA hO (Asm.Le.refl _) (by omega : n - 1 ≤ n) body _).ok h

/-- A call of a predicate that holds or fails makes the term of its body true or false in the
models where the calls of the functions agree and the parameters are set to the arguments. -/
theorem pcall_eval (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hpl : ProgPlain D P) (hPB : PredBodies G P D S) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) {s : Sig} (hs : s ∈ S) (hpr : s.prop = true)
    {body : Expr} (hb : HasBody G P s body) {vs : List Value} {n : Int} {b : Bool}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (h : ptruth G O P n s.name [] vs = .Ok b) :
    __smtx_model_eval (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))
      (tr D S s.params body) = .Boolean b := by
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  obtain ⟨bs, hbs, ht⟩ := ptruth_body hO hb h
  have hE : EnvTy D s.params (Env.Env (bind_types [] [] []) bs) := by
    intro x T hx w hw
    obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
    rw [lookup_var_det hw hu]; exact huT
  exact pev hO hty hS hP.data hpl (fun m => call_ty' hO hty hS hP m) (hPB s hs hpr body hb)
    n _ b hE ht _ hwf' (fun m => hcallsT m (hc m)) (fun h => by cases h) (hVgen bs hbs)

open Classical in
/-- The interpretation of the predicates of `S`: true on the arguments where a call holds. -/
noncomputable def predInterp (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (d : Def) (ws : List SmtValue) (I : SmtValue) : SmtValue :=
  if ∃ s ∈ S, s.prop = true ∧ s.toDef D = d then
    .Boolean (decide (∃ s ∈ S, ∃ vs n, s.toDef D = d ∧
      List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧ ws = vs.map (trV D) ∧
      ptruth G O P n s.name [] vs = .Ok true))
  else I

/-- The interpretation of the functions and of the predicates of `S`. -/
noncomputable def interpP (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (d : Def) (ws : List SmtValue) : SmtValue :=
  predInterp G O P D S d ws (interpOf G O P D S d ws)

theorem predInterp_other (hS : SigOk D S) {s : Sig} (hs : s ∈ S) (hp : s.prop = false)
    (ws : List SmtValue) (I : SmtValue) : predInterp G O P D S (s.toDef D) ws I = I := by
  rw [predInterp, if_neg]
  rintro ⟨s', hs', hp', hd⟩
  have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
  subst this
  rw [hp] at hp'; cases hp'

theorem ProgTy.prop_of_app (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S)
    (ha : s.app = true) : s.prop = false := by
  cases hpr : s.prop
  · rfl
  · rw [((hP.1 s hs).2 hpr).1] at ha; cases ha

theorem ProgTy.prop_of_fail (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S)
    (hf : s.fail = true) : s.prop = false := by
  cases hpr : s.prop
  · rfl
  · rw [((hP.1 s hs).2 hpr).2.2.1] at hf; cases hf

theorem SRes.prop_false (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) {n : Int}
    {vs : List Value} {v : Value} (hc : SRes G O P n s vs v) : s.prop = false := by
  cases ha : s.app
  · exact hc.prop_of ha
  · exact hP.prop_of_app hs ha

/-- The calls of the functions agree with the model of the functions and of the predicates. -/
theorem callsOk_starP (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) (n : Int) :
    CallsOk G O P D S n (Model.star (defs D S) (interpP G O P D S) M0 cd N) :=
  callsOk_of hO hty hS hP _ M0 N cd n (fun _ hs _ _ hvs hc => by
    rw [interpP, predInterp_other hS hs (hc.prop_false hP hs)]
    exact interpOf_eq hO hS hP (fun m => call_congr hO hty hS hP cd hM0 hN hu _ m rfl) hs hvs hc)
    fun s hs hfl f vs hvs => by
      rw [interpP, predInterp_other hS hs (hP.prop_of_fail hs hfl)]
      exact failInterp_fail hS hs hfl (hP.fails s hs hfl) hvs _

open Classical in
/-- The calls of the predicates agree with the model of the functions and of the predicates. -/
theorem pcallsOk_star (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P) (hPB : PredBodies G P D S) {M0 N : SmtModel}
    (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N) (hu : N.usortDom = M0.usortDom)
    (n : Int) : PCallsOk G O P D S n (Model.star (defs D S) (interpP G O P D S) M0 cd N) := by
  intro s hs hpr tenv vs b hvs h
  rw [ptruth_tenv hP hs] at h
  obtain ⟨-, -, -, hret, body, hb⟩ := (hP.1 s hs).2 hpr
  have hv : HasV D (.BoolV b) s.ret := by rw [hret]; trivial
  refine star_apply hS (interpP G O P D S) M0 N cd hs hvs hv ?_
  rw [interpP, predInterp, if_pos ⟨s, hs, hpr, rfl⟩]
  show SmtValue.Boolean _ = SmtValue.Boolean b
  congr 1
  cases b
  · refine decide_eq_false ?_
    rintro ⟨s', hs', vs', n', hd, hvs', hm, h'⟩
    have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
    subst this
    have hw := wf_star (defs D S) (interpOf G O P D S) M0 cd hM0 hN hu
    have hc := fun m => callsOk_star (G := G) (O := O) (P := P) hO hty hS hP cd hM0 hN hu m
    have e1 := pcall_eval hO hty hS hP hpl hPB hw hc hs hpr hb hvs h
    have e2 := pcall_eval hO hty hS hP hpl hPB hw hc hs hpr hb hvs' h'
    rw [← hm] at e2
    rw [e1] at e2; cases e2
  · exact decide_eq_true ⟨s, hs, vs, n, rfl, hvs, rfl, h⟩

end Agree

end Inox.Bridge
