/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.Steps
import Inox.Rules.Equality

/-!
# The rule `Unfold`, of lambda applications

An instance of the template of a lambda unfolds an application of a dispatcher to the code of the
lambda: `(= (dyn code args) body)`, with the arguments in place of the lambda's parameters, under
the instance's start. The start of such an instance means that the application gives a value
(`Called`, whose dispatcher case is `SRes`'s application of a function value). The lemma of the
rule (`lam_unfold`): where the application gives a value and the code is the code of the closure
of the lambda's body, the application and the body have the same value.

The application gives a value for the function value that the evaluation applied, which has the
code of the closure but may be another value. That it has the closure's results is what the
coding has to say: function values of the dispatcher's type with equal codes have equal results
(`AppInj`), a named hypothesis. It holds of the coding of the closures with the same values
(`Inox/Extensional.lean`); for the coding by classes of equivalent closures it needs `fapply` to
respect equivalence, as `apply_respects` (`Inox/Equivalent.lean`) has it for `apply`.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section LamUnfold
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

variable (G O P D) in
/-- Function values of the type of the first parameter of the dispatcher `s` that have the same
code have the same results: where one gives a value at a list of arguments with some fuel, the
other gives, with some fuel, a value that is the same value of Logos. The coding tells apart the
function values that applying them tells apart. For the coding by classes of equivalent closures
the two values are equivalent, not equal, which is why only their codes are the same. -/
def AppInj (s : Sig) : Prop :=
  ∀ T f g, s.params.head?.map Prod.snd = some T → HasV D f T → HasV D g T →
    trV D f = trV D g → ∀ vs a, (∃ n, fapply G O P n f vs = .Ok a) →
      ∃ n a', fapply G O P n g vs = .Ok a' ∧ trV D a' = trV D a

/-- **Unfold, of a lambda application.** Where the application of the dispatcher of the lambda of
`e` to its code and the terms `us` gives a value (`Called`), and the code is that of the closure
of the lambda's body in `env` (`LamAt`), the application has the value of the body, read in the
context `Γe` of the lambda with `us` for its parameters. -/
theorem lam_unfold (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {Γe : List (Id × Ty)} {tys : List TypeBinding} {vars : List Binding} {e : Equation}
    (hL : LamAt D S Γe (.Env tys vars) M e) (hEe : EnvTy D Γe (.Env tys vars))
    (hVe : VarsOk D Γe (.Env tys vars) M)
    (hinj : ∀ s ∈ S, s.app = true → s.name = (sigOf e).name → AppInj G O P D s)
    {c : Id} {C : Ty} {xs : List (Id × Ty)} (hps : (sigOf e).params = (c, C) :: xs)
    {us : List SmtTerm}
    (hparams : paramsB e.params (.UConst (nm c) (trT D C) :: us) = true)
    (hnb : noBinder (tr D S (xs ++ Γe) (bodyOf e)) = true)
    (hcalled : Called G O P D S M
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) (.UConst (nm c) (trT D C) :: us))) :
    __smtx_model_eval M (.eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) (.UConst (nm c) (trT D C) :: us))
      (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us))
        (tr D S (xs ++ Γe) (bodyOf e)))) = SmtValue.Boolean true := by
  obtain ⟨c0, C0, xs0, s0, hps0, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, hclo, hcM, hcΓ⟩ := hL
  rw [hps] at hps0
  simp only [List.cons.injEq, Prod.mk.injEq] at hps0
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps0
  have hhd : SmtTerm.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty =
      .UConst (nm s0.name) (s0.toDef D).ty := by
    rw [hs0n, toDef_ty_eq hs0p.symm hs0r.symm]
  obtain ⟨s', hs', us', vs', hsp, hus', hvs', n, a, hres⟩ := hcalled
  -- the application is one of `s0`, at the code and `us`
  have hargs : us' = .UConst (nm c) (trT D C) :: us := by
    have := congrArg smtArgs hsp
    rw [smtArgs_uconst_spine, smtArgs_uconst_spine] at this
    exact this.symm
  have hname : s0.name = s'.name := by
    have := congrArg smtHead hsp
    rw [smtHead_uconst_spine, smtHead_uconst_spine, hhd] at this
    exact nm_inj (uconst_inj this)
  have hss := sig_eq_of_name hS.nodup hs0 hs' hname
  subst hss
  subst hargs
  rcases sres_cases hP hs0 hres with ⟨hna, -, -⟩ | ⟨-, f, ws, rfl, hfa⟩
  · rw [happ] at hna
    cases hna
  simp only [List.map_cons, List.cons.injEq] at hus'
  obtain ⟨hfc, hmap⟩ := hus'
  have hps' : s0.params.map Prod.snd = C :: xs.map Prod.snd := by
    rw [hs0p, hps]
    rfl
  rw [hps'] at hvs'
  obtain ⟨hfT, hwsT⟩ := List.forall₂_cons.mp hvs'
  have hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs := List.forall₂_map_right_iff.mp hwsT
  -- the closure has the results of the function value that the evaluation applied
  obtain ⟨m, a', hfa', hta⟩ := hinj s0 hs0 happ hs0n C f _
    (by simpa [List.head?_map] using congrArg List.head? hps') hfT hclo (hfc.symm.trans hcM) ws a
    ⟨n, hfa⟩
  have hn : ¬ m ≤ 0 := by
    intro hn
    rw [fapplyA, dite_eq_left hn] at hfa'
    cases hfa'
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := xs.map Prod.fst) (vs := ws)
    (by simpa using hxs.length_eq.symm)
  rw [Inox.Bridge.fapply_closure hbs hn] at hfa'
  have hEb := envTy_bounds hEe hxs hbs
  rw [hps] at hpnd
  simp only [List.map_cons, List.nodup_cons] at hpnd
  have hV1 := varsOk_closure hVe hpnd hcΓ rfl hxs hbs
  have hvs1 : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps]
    exact .cons hclo (List.forall₂_map_right_iff.mpr hxs)
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw hvs1
  rw [hps] at hwf' hcallsT
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  have hsub : __smtx_model_eval M (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us))
        (tr D S (xs ++ Γe) (bodyOf e))) =
      __smtx_model_eval (setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: ws).map (trV D))))
        (tr D S (xs ++ Γe) (bodyOf e)) := by
    rw [eval_subst hσ M _ hnb, bindingValues_bindParams, hpe, hps]
    simp only [List.map_cons]
    rw [hcM, hmap]
  obtain ⟨hvT, hev⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP (m - 1)) hbty _ a' hEb hfa'
  have hrhs := hev _ hwf' (hcallsT (m - 1) (hC (m - 1))) hV1
  have hcA := (hC n).2.1 s0 hs0 happ f ws a (by rw [hps']; exact .cons hfT hwsT) hfa
  simp only [List.map_cons] at hcA
  rw [eval_eq_term, hsub, hrhs, hhd, eval_spine _ _ _ rfl]
  simp only [List.map_cons]
  rw [hfc, hmap, hcA, ← hta, eval_eq_trV hS.data hvT]
  simp [trV]

/-- **DispatchFailure, of a lambda.** The function of failures of the dispatcher of the lambda of
`e`, at its code and at arguments of the types of its parameters, says whether the body has no
value in the closure's environment with the arguments bound to the parameters: an application
dispatched to the lambda evaluates its body, so it fails exactly where the body does. -/
theorem lam_fails (hO : O.Sound) {M : SmtModel}
    (hC : ∀ n, CallsOk G O P D S n M)
    {Γe : List (Id × Ty)} {tys : List TypeBinding} {vars : List Binding} {e : Equation}
    (hL : LamAt D S Γe (.Env tys vars) M e)
    {c : Id} {C : Ty} {xs : List (Id × Ty)} (hps : (sigOf e).params = (c, C) :: xs)
    {sF : Sig} (hsF : sF ∈ S) (hfail : sF.fail = true)
    (htys : sF.params.map Prod.snd = (sigOf e).params.map Prod.snd)
    {ws : List Value} (hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs)
    {bs : List Binding} (hbs : bind_all (xs.map Prod.fst) ws = .Ok bs) :
    ∃ b, applyAll M (__smtx_model_eval M (.UConst (nm sF.name) (sF.toDef D).ty))
        (__smtx_model_eval M (.UConst (nm c) (trT D C)) :: ws.map (trV D)) = .Boolean b ∧
      (b = true ↔ ∀ k v, feval G O P k (.Env tys (append_env bs vars)) (bodyOf e) ≠ .Ok v) := by
  obtain ⟨c0, C0, xs0, s0, hps0, -, -, -, -, -, -, -, -, -, -, -, hclo, hcM, -⟩ := hL
  rw [hps] at hps0
  simp only [List.cons.injEq, Prod.mk.injEq] at hps0
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps0
  rw [hcM]
  have hvs : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: ws)
      (sF.params.map Prod.snd) := by
    rw [htys, hps]
    exact .cons hclo (List.forall₂_map_right_iff.mpr hxs)
  have h := (hC 0).2.2 sF hsF hfail _ ws hvs
  simp only [List.map_cons] at h
  rw [h]
  refine ⟨_, rfl, ?_⟩
  rw [decide_eq_true_iff]
  constructor
  · intro hF k v hk
    apply hF (max k 0 + 1) v
    rw [Inox.Bridge.fapply_closure hbs (by omega)]
    exact (Inox.FMono.feval_mono_all hO (G := G) (O := O) (P := P) (n := k)
      (m := max k 0 + 1 - 1) (by omega) (bodyOf e) (.Env tys (append_env bs vars))).ok hk
  · intro hB n a ha
    by_cases hn : n ≤ 0
    · rw [fapplyA, dite_eq_left hn] at ha
      cases ha
    · rw [Inox.Bridge.fapply_closure hbs hn] at ha
      exact hB _ _ ha

/-- Closures of one lambda in environments of the same types that give the variables free in the
lambda the same values are equivalent. -/
theorem ev_clo_agree {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vars1 vars2 : List Binding}
    (hag : ∀ z, occurs_free z (.Lambda ps b) = true → lookup_var vars1 z = lookup_var vars2 z) :
    Inox.Equivalent.EV (.ClosureV ps b (.Env tys vars1)) (.ClosureV ps b (.Env tys vars2)) := by
  obtain ⟨xs, hx, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self tys) Inox.Equivalent.Diag.nil (Expr.Lambda ps b)
  refine Inox.Equivalent.ev_closure (pairs := xs) (by have h := hx; unfold pair_expr at h; exact h) ?_
  rw [Inox.Equivalent.captures_iff]
  intro x y hm
  obtain rfl := hd x y hm
  obtain ⟨h1, -⟩ := Inox.Equivalent.fr_expr hx hm
  rw [Inox.Equivalent.lookup_eq, hag x h1]
  cases hl : lookup_var vars2 x with
  | Ok v => simp [Inox.Equivalent.lk, Inox.Equivalent.eqv_refl]
  | Stuck => simp [Inox.Equivalent.lk]
  | OutOfFuel => exact absurd hl (Inox.Equivalent.lookup_not_oof _ _)

/-- **LambdaEquality, where equal closures give equal lambdas.** Two lambdas with the same
dispatcher, parameters and body, whose closures give the variables that they capture the same
values, have the same code. That holds of every coding, as the closures are equivalent and so of
one class (`FunCodes.same`): a lambda's value is its body over what it captures. -/
theorem lam_eq_ext {M : SmtModel}
    {Γ1 Γ2 : List (Id × Ty)} {tys : List TypeBinding} {vars1 vars2 : List Binding}
    {e1 e2 : Equation}
    (hL1 : LamAt D S Γ1 (.Env tys vars1) M e1) (hL2 : LamAt D S Γ2 (.Env tys vars2) M e2)
    {c1 c2 : Id} {C : Ty} {xs : List (Id × Ty)}
    (hps1 : (sigOf e1).params = (c1, C) :: xs) (hps2 : (sigOf e2).params = (c2, C) :: xs)
    (hbody : bodyOf e1 = bodyOf e2)
    (hag : ∀ z, occurs_free z (.Lambda (lamParams xs) (bodyOf e1)) = true →
      lookup_var vars1 z = lookup_var vars2 z) :
    __smtx_model_eval M (.UConst (nm c1) (trT D C)) =
      __smtx_model_eval M (.UConst (nm c2) (trT D C)) := by
  obtain ⟨c, C', xs', -, hps0, -, -, -, -, -, -, -, -, -, -, -, -, hcM1, -⟩ := hL1
  rw [hps1] at hps0
  simp only [List.cons.injEq, Prod.mk.injEq] at hps0
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps0
  obtain ⟨c', C'', xs'', -, hps0', -, -, -, -, -, -, -, -, -, -, -, -, hcM2, -⟩ := hL2
  rw [hps2] at hps0'
  simp only [List.cons.injEq, Prod.mk.injEq] at hps0'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps0'
  rw [hcM1, hcM2, ← hbody]
  exact trV_same D (.step (ev_clo_agree hag))

/-- **The assumptions of a lambda application.** Where the application of the dispatcher of the
lambda of `e` to its code and the terms `us` gives a value (`Called`), and the code is that of the
closure of the lambda's body in `env` (`LamAt`), each assumption that the evaluation of the body
goes through, with `us` for its parameters and under literals `K` that have their values, holds:
a precondition, an `Assume` of the body, or a divisor that isn't zero. -/
theorem lam_assumed (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {Γe : List (Id × Ty)} {tys : List TypeBinding} {vars : List Binding} {e : Equation}
    (hL : LamAt D S Γe (.Env tys vars) M e) (hEe : EnvTy D Γe (.Env tys vars))
    (hVe : VarsOk D Γe (.Env tys vars) M)
    (hinj : ∀ s ∈ S, s.app = true → s.name = (sigOf e).name → AppInj G O P D s)
    {c : Id} {C : Ty} {xs : List (Id × Ty)} (hps : (sigOf e).params = (c, C) :: xs)
    {us : List SmtTerm}
    (hparams : paramsB e.params (.UConst (nm c) (trT D C) :: us) = true)
    (hcalled : Called G O P D S M
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) (.UConst (nm c) (trT D C) :: us)))
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {ψ : SmtTerm}
    (hr : assumesW D S (xs ++ Γe) (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)))
      K ψ (bodyOf e) = true)
    (hnbψ : noBinder ψ = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  obtain ⟨c0, C0, xs0, s0, hps0, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, hclo, hcM, hcΓ⟩ := hL
  rw [hps] at hps0
  simp only [List.cons.injEq, Prod.mk.injEq] at hps0
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps0
  have hhd : SmtTerm.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty =
      .UConst (nm s0.name) (s0.toDef D).ty := by
    rw [hs0n, toDef_ty_eq hs0p.symm hs0r.symm]
  obtain ⟨s', hs', us', vs', hsp, hus', hvs', n, a, hres⟩ := hcalled
  have hargs : us' = .UConst (nm c) (trT D C) :: us := by
    have := congrArg smtArgs hsp
    rw [smtArgs_uconst_spine, smtArgs_uconst_spine] at this
    exact this.symm
  have hname : s0.name = s'.name := by
    have := congrArg smtHead hsp
    rw [smtHead_uconst_spine, smtHead_uconst_spine, hhd] at this
    exact nm_inj (uconst_inj this)
  have hss := sig_eq_of_name hS.nodup hs0 hs' hname
  subst hss
  subst hargs
  rcases sres_cases hP hs0 hres with ⟨hna, -, -⟩ | ⟨-, f, ws, rfl, hfa⟩
  · rw [happ] at hna
    cases hna
  simp only [List.map_cons, List.cons.injEq] at hus'
  obtain ⟨hfc, hmap⟩ := hus'
  have hps' : s0.params.map Prod.snd = C :: xs.map Prod.snd := by
    rw [hs0p, hps]
    rfl
  rw [hps'] at hvs'
  obtain ⟨hfT, hwsT⟩ := List.forall₂_cons.mp hvs'
  have hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs := List.forall₂_map_right_iff.mp hwsT
  obtain ⟨m, a', hfa', -⟩ := hinj s0 hs0 happ hs0n C f _
    (by simpa [List.head?_map] using congrArg List.head? hps') hfT hclo (hfc.symm.trans hcM) ws a
    ⟨n, hfa⟩
  have hn : ¬ m ≤ 0 := by
    intro hn
    rw [fapplyA, dite_eq_left hn] at hfa'
    cases hfa'
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := xs.map Prod.fst) (vs := ws)
    (by simpa using hxs.length_eq.symm)
  rw [Inox.Bridge.fapply_closure hbs hn] at hfa'
  have hEb := envTy_bounds hEe hxs hbs
  rw [hps] at hpnd
  simp only [List.map_cons, List.nodup_cons] at hpnd
  have hV1 := varsOk_closure hVe hpnd hcΓ rfl hxs hbs
  have hvs1 : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps]
    exact .cons hclo (List.forall₂_map_right_iff.mpr hxs)
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw hvs1
  rw [hps] at hwf' hcallsT
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  have hT : Through D S (xs ++ Γe) (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)))
      M (setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: ws).map (trV D)))) := by
    intro e' T' h'
    rw [eval_subst hσ M _ (noBinder_tr h'), bindingValues_bindParams, hpe, hps]
    simp only [List.map_cons]
    rw [hcM, hmap]
  obtain h | ⟨x, T, q, _, _, rfl, _⟩ | ⟨ps, q, hl, _, _, _, rfl, _⟩ :=
    holds_of_assumesW hO hty hS hP.data (call_ty' hO hty hS hP (m - 1)) hbty _ a' hEb hfa' _ hwf'
      (hcallsT (m - 1) (hC (m - 1))) hV1 M _ hw hT K hK ψ hr
  · exact h.2
  · simp [tr, exs, ptys, paramPairs, substSmt, noBinder] at hnbψ
  · match ps, hl with
    | _ :: _ :: _, _ => simp [tr, exs, ptys, paramPairs, paramPairs_map, substSmt, noBinder] at hnbψ

end LamUnfold

end Inox.Rules
