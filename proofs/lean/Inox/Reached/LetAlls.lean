/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.BodyInst2Sound
import all Inox.FEval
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
# The quantifiers that a body assumes after its local values

A body may assume a universal quantifier under `let`s, whose variables the quantifier reads. The
rules of `Inox/Reached/BodyInst2.lean` read a quantifier with the terms of the arguments of a call
for the parameters. `qasms` gives each quantifier that the evaluation of a body goes through, with
its context, where the terms of the local values stand for their variables too. Where the call gives
a value, each holds there (`qasms_hold`, `qasms_of_called`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Semantics
open Inox.Model

/-- A universal quantifier over `ps` of `q` that a body assumes where the variables of `ctx` are
bound, and the terms `σ` for the constants of these variables. -/
structure QAsm where
  ctx : List (Id × Ty)
  σ : List (native_String × SmtType × SmtTerm)
  ps : List Param
  q : Expr

/-- The universal quantifiers that the evaluation of the expression assumes, in a chain of
assumptions, of local values and of the branches of conditionals whose conditions `K` decides. -/
def qasms (D : List Data) (S : List Sig) (K : List (SmtTerm × Bool)) :
    List (Id × Ty) → List (native_String × SmtType × SmtTerm) → Expr → List QAsm
  | Γ, σ, .PropAssume p b =>
    (match p with
      | .Forall ps q => if safeB D S (paramPairs ps ++ Γ) q then [⟨Γ, σ, ps, q⟩] else []
      | _ => []) ++ qasms D S K Γ σ b
  | Γ, σ, .Assume _ b => qasms D S K Γ σ b
  | Γ, σ, .Let x v b =>
    qasms D S K ((x, tyE D S Γ v) :: Γ)
      ((nm x, trT D (tyE D S Γ v), substSmt σ (tr D S Γ v)) :: σ) b
  | Γ, σ, .IfExpr c a b =>
    if red K (substSmt σ (tr D S Γ c)) = .Boolean true then qasms D S K Γ σ a
    else if red K (substSmt σ (tr D S Γ c)) = .Boolean false then qasms D S K Γ σ b
    else []
  | _, _, _ => []

/-- The universal quantifiers that the evaluation of the expression assumes, whatever their bodies and
the conditions of the conditionals that they are under, each with terms of which one is true where the
evaluation takes other branches. -/
def qasmsC (D : List Data) (S : List Sig) :
    List (Id × Ty) → List (native_String × SmtType × SmtTerm) → Expr → List (List SmtTerm × QAsm)
  | Γ, σ, .PropAssume p b =>
    (match p with
      | .Forall ps q => [([], ⟨Γ, σ, ps, q⟩)]
      | _ => []) ++ qasmsC D S Γ σ b
  | Γ, σ, .Assume _ b => qasmsC D S Γ σ b
  | Γ, σ, .Let x v b =>
    qasmsC D S ((x, tyE D S Γ v) :: Γ)
      ((nm x, trT D (tyE D S Γ v), substSmt σ (tr D S Γ v)) :: σ) b
  | Γ, σ, .IfExpr c a b =>
    let c := substSmt σ (tr D S Γ c)
    (qasmsC D S Γ σ a).map (fun q => (.not c :: q.1, q.2)) ++
      (qasmsC D S Γ σ b).map fun q => (c :: q.1, q.2)
  | _, _, _ => []

/-- The terms `σ` replace the constants of variables, and have no variables. -/
def SubstOk (σ : List (native_String × SmtType × SmtTerm)) : Prop :=
  ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧ noVarB e.2.2 = true

variable [FunTyping] [FunCodes]

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The context `Γ` has the values `bs` where the terms `σ` stand for its variables in `M`. -/
structure CtxAt (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (M : SmtModel)
    (Γ : List (Id × Ty)) (σ : List (native_String × SmtType × SmtTerm)) (bs : List Binding) :
    Prop where
  subst : SubstOk σ
  wf : model_wf (setConsts M (bindingValues M σ))
  calls : ∀ m, CallsOk G O P D S m (setConsts M (bindingValues M σ))
  vars : VarsOk D Γ (Env.Env (bind_types [] [] []) bs) (setConsts M (bindingValues M σ))
  ty : EnvTy D Γ (Env.Env (bind_types [] [] []) bs)
  bound : EnvBd Γ (Env.Env (bind_types [] [] []) bs)

/-- The quantifier is one over a Boolean of the fragment, and holds with the values of its
context. -/
def QAsm.Holds (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (M : SmtModel)
    (a : QAsm) : Prop :=
  ∃ ps bs, a.ps = ps.map (fun p => .Param p.1 p.2) ∧ ps ≠ [] ∧ (∀ p ∈ ps, QBinder D S p.1 p.2) ∧
    (ps.map Prod.fst).Nodup ∧ HasTy D S (ps ++ a.ctx) a.q .BooleanType ∧
    safeB D S (ps ++ a.ctx) a.q = true ∧ CtxAt G O P D S M a.ctx a.σ bs ∧
    asmC G O P (Env.Env (bind_types [] [] []) bs) a.ps a.q = some true

/-- The quantifier holds with the values of its context, whatever its body. -/
def QAsm.HoldsA (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (M : SmtModel)
    (a : QAsm) : Prop :=
  ∃ bs, CtxAt G O P D S M a.ctx a.σ bs ∧
    asmC G O P (Env.Env (bind_types [] [] []) bs) a.ps a.q = some true

omit [FunTyping] [FunCodes] in
theorem setConsts_cons (M : SmtModel) (e : native_String × SmtType × SmtValue)
    (B : List (native_String × SmtType × SmtValue)) :
    setConsts M (e :: B) = setConsts (setConsts M B) [e] := by
  simp only [setConsts]
  congr 1
  funext k
  by_cases hk : k.isVar = true
  · simp [hk]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte, bindingOf, List.find?_cons, List.find?_nil]
    cases e.1 == k.name && e.2.1 == k.ty <;> rfl

/-- The context of the body of a `let`, with the term of its value for its variable. -/
theorem CtxAt.letIn [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : ∀ n, CallTy G O P D S n) {M : SmtModel} {Γ : List (Id × Ty)}
    {σ : List (native_String × SmtType × SmtTerm)} {bs : List Binding}
    (hC : CtxAt G O P D S M Γ σ bs) {x : Id} {a : Expr} {T : Ty} (hx : ∀ s ∈ S, x ≠ s.name)
    (hu : Unreserved (nm x)) (ha : HasTy D S Γ a T) {n : Int} {u : Value}
    (he : feval G O P n (Env.Env (bind_types [] [] []) bs) a = .Ok u) :
    CtxAt G O P D S M ((x, T) :: Γ) ((nm x, trT D T, substSmt σ (tr D S Γ a)) :: σ)
      (.Binding x u :: bs) := by
  obtain ⟨huT, huM⟩ := ev hO hty hS hPD (hct n) ha _ u hC.ty he
  have hM := huM _ hC.wf (hC.calls n) hC.vars
  have hv : __smtx_model_eval M (substSmt σ (tr D S Γ a)) =
      __smtx_model_eval (setConsts M (bindingValues M σ)) (tr D S Γ a) :=
    eval_subst (fun e h => (hC.subst e h).1) M _ (noBinder_tr ha)
  have hEq : setConsts M (bindingValues M ((nm x, trT D T, substSmt σ (tr D S Γ a)) :: σ)) =
      setConsts (setConsts M (bindingValues M σ))
        (bindingValues (setConsts M (bindingValues M σ)) [(nm x, trT D T, tr D S Γ a)]) := by
    simp only [bindingValues, List.map_cons, List.map_nil, hv]
    exact setConsts_cons M _ _
  have hL := fun m => letIn_model (n := m) hS hx huT hC.wf (hC.calls m) hC.vars hM
  refine ⟨fun e h => ?_, ?_, fun m => ?_, ?_, ?_, envBd_bound hC.bound x T u⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact ⟨⟨hu, plainHead_substSmt (fun e h => (hC.subst e h).1.2) (plainHead_tr ha)⟩,
        noVarB_substSmt (fun e h => (hC.subst e h).2) _ (noVarB_tr ha)⟩
    · exact hC.subst e h
  · rw [hEq]; exact (hL 0).1
  · rw [hEq]; exact (hL m).2.1
  · rw [hEq]; exact (hL 0).2.2
  · exact envTy_bind hC.ty huT

/-- The quantifiers of `qasms` hold where the expression has a value. -/
theorem qasms_hold [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : ∀ n, CallTy G O P D S n) {M : SmtModel} (hw : model_wf M) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {n : Int} {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    ∀ {σ : List (native_String × SmtType × SmtTerm)} {bs : List Binding} {v : Value},
      CtxAt G O P D S M Γ σ bs → feval G O P n (Env.Env (bind_types [] [] []) bs) e = .Ok v →
      ∀ a ∈ qasms D S K Γ σ e, a.Holds G O P D S M := by
  induction h with
  | ite htc _ _ _ iha ihb =>
    intro σ bs v hC he a hm
    rw [fevalA] at he
    ok_split he
    rename_i b hb
    have hcM := (eval_subst (fun e h => (hC.subst e h).1) M _ (noBinder_tr htc)).trans
      ((ev hO hty hS hPD (hct n) htc _ _ hC.ty (eval_bool_ok hb)).2 _ hC.wf (hC.calls n) hC.vars)
    simp only [qasms] at hm
    split at hm
    · next hr =>
      have hb' := red_agrees hty hw hK hcM hr
      subst hb'
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      exact iha hC he a hm
    · split at hm
      · next hr =>
        have hb' := red_agrees hty hw hK hcM hr
        subst hb'
        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
        exact ihb hC he a hm
      · simp at hm
  | assume htp _ _ ihb =>
    intro σ bs v hC he a hm
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    cases x
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      exact ihb hC he a hm
  | letIn hx hu ha _ _ ihb =>
    intro σ bs v hC he a hm
    rw [fevalA] at he
    ok_split he
    rename_i u hu'
    simp only [qasms, tyE_eq ha] at hm
    exact ihb (hC.letIn hO hty hS hPD hct hx hu ha hu') he a hm
  | @assumeAll Γ x T U q b hB hq hsq _ _ ihb =>
    intro σ bs v hC he a hm
    obtain ⟨hy, he⟩ := Inox.FMono.feval_assume_inv hO he
    simp only [qasms, hsq, paramPairs, ↓reduceIte, List.cons_append,
      List.nil_append, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨[(x, T)], bs, rfl, by simp, by simpa using hB, by simp, hq, hsq, hC, hy⟩
    · exact ihb hC he a hm
  | @assumeAlls Γ ps U q b hne hB hn hq hsq _ _ ihb =>
    intro σ bs v hC he a hm
    obtain ⟨hy, he⟩ := Inox.FMono.feval_assume_inv hO he
    simp only [qasms, hsq, paramPairs_map, ↓reduceIte, List.cons_append,
      List.nil_append, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨ps, bs, rfl, fun h => by simp [h] at hne, hB, hn, hq, hsq, hC, hy⟩
    · exact ihb hC he a hm
  | @assumeP Γ p b U hp _ ihb =>
    intro σ bs v hC he a hm
    have hn : qasms D S K Γ σ (.PropAssume p b) = qasms D S K Γ σ b := by
      simp only [qasms]
      split
      · next ps q =>
        simp only [trackB] at hp
        simp [hp]
      · rfl
    rw [hn] at hm
    obtain ⟨w, he⟩ : ∃ w, fevalA (asmC G O P) G O P n (Env.Env (bind_types [] [] []) bs) b = .Ok w := by
      rw [fevalA] at he
      split at he <;> first | exact ⟨_, he⟩ | cases he
    exact ihb hC he a hm
  | _ => intro σ bs v hC he a hm; simp [qasms] at hm

/-- The quantifiers of `qasmsC` hold where the expression has a value, unless one of their conditions
does. -/
theorem qasmsC_hold [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : ∀ n, CallTy G O P D S n) {M : SmtModel} {n : Int} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) :
    ∀ {σ : List (native_String × SmtType × SmtTerm)} {bs : List Binding} {v : Value},
      CtxAt G O P D S M Γ σ bs → feval G O P n (Env.Env (bind_types [] [] []) bs) e = .Ok v →
      ∀ a ∈ qasmsC D S Γ σ e, (∃ g ∈ a.1, __smtx_model_eval M g = SmtValue.Boolean true) ∨
        a.2.HoldsA G O P D S M := by
  induction h with
  | ite htc _ _ _ iha ihb =>
    intro σ bs v hC he a hm
    rw [fevalA] at he
    ok_split he
    rename_i b hb
    have hcM := (eval_subst (fun e h => (hC.subst e h).1) M _ (noBinder_tr htc)).trans
      ((ev hO hty hS hPD (hct n) htc _ _ hC.ty (eval_bool_ok hb)).2 _ hC.wf (hC.calls n) hC.vars)
    simp only [qasmsC, List.mem_append, List.mem_map] at hm
    cases b with
    | true =>
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      rcases hm with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact (iha hC he q hq).imp_left fun ⟨g, hg, h⟩ => ⟨g, List.mem_cons_of_mem _ hg, h⟩
      · exact .inl ⟨_, List.mem_cons_self, hcM⟩
    | false =>
      rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      rcases hm with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · refine .inl ⟨_, List.mem_cons_self, ?_⟩
        rw [__smtx_model_eval, hcM]
        rfl
      · exact (ihb hC he q hq).imp_left fun ⟨g, hg, h⟩ => ⟨g, List.mem_cons_of_mem _ hg, h⟩
  | assume htp _ _ ihb =>
    intro σ bs v hC he a hm
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    cases x
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      exact ihb hC he a hm
  | letIn hx hu ha _ _ ihb =>
    intro σ bs v hC he a hm
    rw [fevalA] at he
    ok_split he
    rename_i u hu'
    simp only [qasmsC, tyE_eq ha] at hm
    exact ihb (hC.letIn hO hty hS hPD hct hx hu ha hu') he a hm
  | assumeAll _ _ _ _ _ ihb | assumeAlls _ _ _ _ _ _ _ ihb =>
    intro σ bs v hC he a hm
    obtain ⟨hy, he⟩ := Inox.FMono.feval_assume_inv hO he
    simp only [qasmsC, List.cons_append, List.nil_append, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact .inr ⟨bs, hC, hy⟩
    · exact ihb hC he a hm
  | @assumeP Γ p b U _ _ ihb =>
    intro σ bs v hC he a hm
    have hb : ∃ w, fevalA (asmC G O P) G O P n (Env.Env (bind_types [] [] []) bs) b = .Ok w := by
      rw [fevalA] at he
      split at he <;> first | exact ⟨_, he⟩ | cases he
    obtain ⟨w, hw'⟩ := hb
    simp only [qasmsC, List.mem_append] at hm
    rcases hm with hm | hm
    · split at hm
      · rw [List.mem_singleton.mp hm]
        exact .inr ⟨bs, hC, (Inox.FMono.feval_assume_inv hO he).1⟩
      · cases hm
    · exact ihb hC hw' a hm
  | _ => intro σ bs v hC he a hm; simp [qasmsC] at hm

/-- Where a call gives a value, so does the body of its function, in the context of its parameters
with the terms of its arguments. -/
theorem body_of_called [G.Reads] (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {e : Equation} (he : EqBody G O P D S e) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {c' : SmtTerm} (hpar : Called G O P D S M c')
    (hnv : ∀ t ∈ smtArgs c', noVarB t = true) (hhead : smtHead (lhsOf e) = smtHead c')
    (hparams : paramsB e.params (smtArgs c') = true) :
    ∃ bs n v, CtxAt G O P D S M (sigOf e).params (bindParams e.params (smtArgs c')) bs ∧
      feval G O P n (Env.Env (bind_types [] [] []) bs) (bodyOf e) = .Ok v := by
  obtain ⟨hs, hbody, hbty, hpe, hterm, _⟩ := he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  simp only [lhsOf, hterm, smtHead_spine] at hhead
  have hss : s' = sigOf e := (sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))).symm
  subst hss
  have hargs : smtArgs (spine (SmtTerm.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) us) =
      us := by
    simp only [smtArgs_spine, smtArgs, List.nil_append]
  rw [hargs] at hnv hparams ⊢
  rw [hpe] at hparams ⊢
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hM' : setConsts M (bindingValues M (bindParams (ptys D (sigOf e).params) us)) =
      setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D))) := by
    rw [bindingValues_bindParams, hus]
  obtain ⟨bs, m0, w0, hbs, -, hcall', -⟩ := hbody.run hvs (SRes.call hcall hP hs hbody)
  refine ⟨bs, m0, w0, ⟨fun q hq =>
    ⟨hσ q hq, hnv _ (mem_bindParams_snd hq)⟩, by rw [hM']; exact hw',
    fun m => by rw [hM']; exact hc0' m (hcalls m), by rw [hM']; exact hV' bs hbs, ?_, ?_⟩, hcall'⟩
  · intro y U hy v' hv'
    obtain ⟨u', hu', hu'T⟩ := bind_lookup (sigOf e).params vs bs hbs hvs y U hy
    rw [lookup_var_det hv' hu']
    exact hu'T
  · intro y U hy
    obtain ⟨u', hu', -⟩ := bind_lookup (sigOf e).params vs bs hbs hvs y U hy
    exact ⟨u', hu'⟩

/-- The quantifiers that the body of the function of a call assumes, with the terms of its arguments
for the parameters, hold where the call gives a value. -/
theorem qasms_of_called [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {e : Equation} (he : EqBody G O P D S e) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {c' : SmtTerm} (hpar : Called G O P D S M c') (hnv : ∀ t ∈ smtArgs c', noVarB t = true)
    (hhead : smtHead (lhsOf e) = smtHead c') (hparams : paramsB e.params (smtArgs c') = true) :
    ∀ a ∈ qasms D S K (sigOf e).params (bindParams e.params (smtArgs c')) (bodyOf e),
      a.Holds G O P D S M := by
  obtain ⟨bs, n, v, hC, hv⟩ := body_of_called hty hS hP he hw hcalls hpar hnv hhead hparams
  exact qasms_hold hO hty hS hP.data (fun m => call_ty' hO hty hS hP m) hw hK he.2.2.1 hC hv

/-- `qasms_of_called`, for the quantifiers of `qasmsC`. -/
theorem qasmsC_of_called [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {e : Equation} (he : EqBody G O P D S e) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {c' : SmtTerm} (hpar : Called G O P D S M c')
    (hnv : ∀ t ∈ smtArgs c', noVarB t = true)
    (hhead : smtHead (lhsOf e) = smtHead c') (hparams : paramsB e.params (smtArgs c') = true) :
    ∀ a ∈ qasmsC D S (sigOf e).params (bindParams e.params (smtArgs c')) (bodyOf e),
      (∃ g ∈ a.1, __smtx_model_eval M g = SmtValue.Boolean true) ∨ a.2.HoldsA G O P D S M := by
  obtain ⟨bs, n, v, hC, hv⟩ := body_of_called hty hS hP he hw hcalls hpar hnv hhead hparams
  exact qasmsC_hold hO hty hS hP.data (fun m => call_ty' hO hty hS hP m) he.2.2.1 hC hv

end Sound

end Inox.Bridge
