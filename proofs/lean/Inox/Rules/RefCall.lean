/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.FailOk
public import Inox.Reached.Fields
public import Inox.QuantSubst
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
# A predicate of a call and its result, where the call gives a value

The clauses that say something of the result of a call, such as the typing by truth of a call of
a Boolean function whose result type is refined (`(=> b (=> (f xs) p))`), state a predicate `p` of
the parameters of the function and of its result `y`, at the arguments of the call and at the call
itself. `eval_ref_of_called` says that such a clause holds in the models where the calls agree,
wherever the call gives a value (`Called`) and the predicate holds, in the semantics, of the values
of the arguments and of the call. It is stated for every function and every predicate of the
fragment, whatever the types of the parameters and of the result: where the fact that the
predicate holds comes from (an assumption that the body of the function goes through, or a typing
of the program) is up to the rule that uses it.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

variable [FunCodes]



omit [FunCodes] in
theorem mem_bindParams_term : ∀ {ps : List (native_String × SmtType)} {us : List SmtTerm}
    {e : native_String × SmtType × SmtTerm}, e ∈ bindParams ps us → e.2.2 ∈ us
  | [], _, _, h => by simp [bindParams] at h
  | _ :: _, [], _, h => by simp [bindParams] at h
  | p :: ps, u :: us, e, h => by
    simp only [bindParams, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_bindParams_term (ps := ps) (by simpa [bindParams] using h))

omit [FunCodes] in
theorem noVarB_spine' : ∀ (us : List SmtTerm) (f : SmtTerm), noVarB f = true →
    (∀ u ∈ us, noVarB u = true) → noVarB (spine f us) = true
  | [], _, hf, _ => hf
  | a :: as, f, hf, h =>
    noVarB_spine' as (.Apply f a) (by simp [noVarB, hf, h a (.head _)])
      fun u hu => h u (.tail _ hu)

/-- Where the body with the checks of its result has a value, the checks hold of it. -/
theorem feval_wrapRefs_checks {G : Graph} {O : Oracle} {P : Program} (hO : O.Sound) {n : Int} :
    ∀ (ws : List (Id × Expr)) {b : Expr} {env : Env} {v : Value},
      feval G O P n env (wrapRefs ws b) = .Ok v →
        ∀ q ∈ ws, CheckHolds G O P n (env_bind env q.1 v) q.2
  | [], _, _, _, _, q, hq => by cases hq
  | (y, p) :: ws, b, env, v, h, q, hq => by
    have h1 := feval_wrapRefs_ok ws h
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [fevalA] at h1
      split at h1
      · next u hu =>
        obtain ⟨h2, hc⟩ := feval_refCheck hO h1
        rw [fevalA, lookup_env_bind, ite_eq_left rfl] at h2
        cases h2
        exact hc
      · cases h1
      · cases h1
    · exact feval_wrapRefs_checks hO ws h q hq

/-- The result `y` of `s` followed by its parameters: the variables of the checks of its result,
in the order in which its body binds them (`env_bind` of the result over the parameters). -/
def resultFirst (s : Sig) (y : Id) : List (Id × Ty) := (y, s.ret) :: s.params

/-- The term of a check `p` of the result `y` of `s`, at the arguments `us` of a call of `s` and at
that call. -/
def checkAt (D : List Data) (S : List Sig) (s : Sig) (y : Id) (us : List SmtTerm) (p : Expr) :
    SmtTerm :=
  substSmt (bindParams (ptys D (resultFirst s y)) (spine (.UConst (nm s.name) (s.toDef D).ty) us :: us))
    (tr D S (resultFirst s y) p)

/-- A check of the result of a function holds of a call that gives a value: the body of the
function checks it (`HasBodyW`), and where it holds or fails in the semantics, its term is true or
false (`pev`), for a check that is a proposition of the fragment (`PTy`), such as the equality
of the result with a universal quantifier. -/
theorem eval_check_of_called [FunTyping] {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hpl : ProgPlain D P)
    {s : Sig} (hs : s ∈ S) (happ : s.app = false) {y : Id} (hy : ∀ s' ∈ S, y ≠ s'.name)
    {ws : List (Id × Expr)} {body : Expr} (hbody : HasBodyW G P s ws body)
    {p : Expr} (hmem : (y, p) ∈ ws) (hp : PTy D S false (resultFirst s y) p)
    {M : SmtModel} (hwf : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    {us : List SmtTerm}
    (hpar : paramsB (ptys D (resultFirst s y))
      (spine (.UConst (nm s.name) (s.toDef D).ty) us :: us) = true)
    (hnv : ∀ u ∈ us, noVarB u = true)
    (hq : quantOnly (tr D S (resultFirst s y) p) = true)
    (hcalled : Called G O P D S M (spine (.UConst (nm s.name) (s.toDef D).ty) us)) :
    __smtx_model_eval M (checkAt D S s y us p) = .Boolean true := by
  obtain ⟨s', hs', us', vs, hc, hus, hvs, n, v, hres⟩ := hcalled
  have hhead := congrArg smtHead hc
  simp only [smtHead_spine] at hhead
  have hn : nm s.name = nm s'.name := by
    simp only [smtHead] at hhead
    injection hhead
  have hss : s = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj hn)
  subst hss
  have hargs : us = us' := by
    have := congrArg smtArgs hc
    rw [smtArgs_spine, smtArgs_spine] at this
    simpa [smtArgs] using this
  subst hargs
  rcases hres with ⟨hprop, hres⟩ | ⟨happ', -⟩
  swap
  · rw [happ'] at happ
    cases happ
  have hvT : HasV D v s.ret := (call_ty' hO hty hS hP n).1 s hs hprop [] vs v hvs hres
  have hcv : __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef D).ty) us) = trV D v := by
    rw [eval_spine M _ us rfl, hus]
    exact (hC n).1 s hs hprop [] vs v hvs hres
  -- the body of the call checks its result
  have hn0 : ¬n ≤ 0 := by
    intro hn0
    rw [fcall_zero hn0] at hres
    cases hres
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := s.params.map Prod.fst) (vs := vs)
    (by simpa using hvs.length_eq.symm)
  rw [fcall_bodyW hbody hn0, hbs] at hres
  have hck := feval_wrapRefs_checks hO ws hres (y, p) hmem
  -- the check, as the truth of a proposition
  have ht : ∃ m, ftruth G O P m (env_bind (Env.Env (bind_types [] [] []) bs) y v) p = .Ok true := by
    unfold CheckHolds at hck
    split at hck
    · exact hck
    · refine ⟨n - 1, ?_⟩
      rename_i hpf
      have hf : Inox.FMono.propForm p = false := by simpa using hpf
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf]
      unfold feval_boolA at hck
      revert hck
      cases fevalA (asmC G O P) G O P (n - 1) (env_bind (Env.Env (bind_types [] [] []) bs) y v) p with
      | Ok w => cases w <;> simp [Inox.FMono.leafT]
      | Stuck => simp
      | OutOfFuel => simp
  -- the result and the parameters, as the parameters of a signature
  let s₁ : Sig := { s with params := resultFirst s y }
  have hfr : ∀ q ∈ s₁.params, ∀ s'' ∈ S, q.1 ≠ s''.name := by
    intro q hq s'' hs''
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hy s'' hs''
    · exact hS.fresh s hs q hq s'' hs''
  have hvs₁ : List.Forall₂ (HasV D) (v :: vs) (s₁.params.map Prod.snd) := .cons hvT hvs
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hwf hvs₁
  have hbs₁ : bind_all (s₁.params.map Prod.fst) (v :: vs) = .Ok (.Binding y v :: bs) := by
    simp [s₁, resultFirst, bind_all, hbs]
  have hE : EnvTy D s₁.params (Env.Env (bind_types [] [] []) (.Binding y v :: bs)) := by
    intro x T hx w hw
    obtain ⟨u, hu, huT⟩ := bind_lookup s₁.params (v :: vs) _ hbs₁ hvs₁ x T hx
    rw [lookup_var_det hw hu]
    exact huT
  obtain ⟨m, ht⟩ := ht
  have hBd : EnvBd s₁.params (Env.Env (bind_types [] [] []) (.Binding y v :: bs)) := fun x T hx =>
    let ⟨u, hu, _⟩ := bind_lookup s₁.params (v :: vs) _ hbs₁ hvs₁ x T hx; ⟨u, hu⟩
  have hev := pev hO hty hS hP.data hpl (call_ty' hO hty hS hP) hp m _ true hE hBd ht _ hwf'
    (fun k => hcallsT k (hC k)) (by simp) (hVgen _ hbs₁)
  obtain ⟨hσ, -⟩ := params_of_paramsB hty hwf hpar
  have hσ' : ∀ e ∈ bindParams (ptys D (resultFirst s y))
      (spine (.UConst (nm s.name) (s.toDef D).ty) us :: us),
      Unreserved e.1 ∧ plainHead e.2.2 = true ∧ noVarB e.2.2 = true := by
    intro e he
    refine ⟨(hσ e he).1, (hσ e he).2, ?_⟩
    have hmem' : e.2.2 ∈ spine (.UConst (nm s.name) (s.toDef D).ty) us :: us :=
      mem_bindParams_term he
    rcases List.mem_cons.mp hmem' with hu | hu
    · rw [hu]
      exact noVarB_spine' us _ rfl hnv
    · exact hnv _ hu
  have hvals : (spine (.UConst (nm s.name) (s.toDef D).ty) us :: us).map (__smtx_model_eval M) =
      (v :: vs).map (trV D) := by
    simp only [List.map_cons, hus, hcv]
  simp only [checkAt]
  rw [eval_substQ hσ' M _ hq, bindingValues_bindParams, hvals]
  exact hev

end Inox.Bridge
