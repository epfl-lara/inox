/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassClo
public import Inox.Joined.ScopedTyping
public import Inox.Joined.TypedEval
public import Inox.Truth
public import Inox.Bridge.Complete
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The closures of lambdas with lets around them

A lambda that a function body creates may capture variables that lets of the body bind. The query
passes the function that it lifts the lambda to the codes of the other captured variables only, so
the function reads the lambda with these lets around it (`Inox.Lowered.letsE`). A type-checked
expression has, in environments whose values have the same codes, values of the same code
(`let_val`), so the codes of the captured variables give the one of the closure, whatever the lets
are (`letsFn`).

Where a let has no value, the lambda has none, and the function stands for the closure of the
lambda whose body has the lets, whose applications have no values either: the applications of
`letsFn` are, in both cases, those of that closure (`letsFn_apply`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

variable {O : Oracle} {P : Program} {br : ByResults}

/-- An expression has values of one class in environments of one class, where the first may be
another expression `e1` of the same type, in an environment whose types agree with `σ`, if the
closures of the two are equivalent. Where the classes don't go by results, this holds for every
expression that type checks (`let_val`). -/
def EvalSame [ByResults] (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (e : Expr) (U : Ty) : Prop :=
  ∀ (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty)) (tys : List TypeBinding) (e1 : Expr)
    (vs1 vs2 : List Binding), GTOk P GT → TyAgree σ tys → tcE (pCs P) (pSs P) GT σ Γ e1 = some U →
    Inox.Equivalent.EV (.ClosureV [] e1 (.Env tys vs1)) (.ClosureV [] e (.Env [] vs1)) →
    CtxBound Γ vs1 (.Lambda [] e1) → CtxBound Γ vs1 (.Lambda [] e) → CtxBound Γ vs2 (.Lambda [] e) →
    EnvSame O P Γ vs1 vs2 →
    (∀ n v, eval O P true n (.Env tys vs1) e1 = .Ok v →
      ∃ m v', eval O P true m (.Env [] vs2) e = .Ok v' ∧ CSame O P (erase U) v v') ∧
    ∀ n v, eval O P true n (.Env [] vs2) e = .Ok v → ∃ m v', eval O P true m (.Env tys vs1) e1 = .Ok v'

/-- `EvalSame` for the values of `e` itself in environments that bind no types. -/
theorem EvalSame.nil {Γ : List (Id × Ty)} {e : Expr} {U : Ty} (h : EvalSame O P Γ e U)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    (hT : tcE (pCs P) (pSs P) GT [] Γ e = some U) {vs1 vs2 : List Binding}
    (hbd : CtxBound Γ vs1 (.Lambda [] e)) (hbd2 : CtxBound Γ vs2 (.Lambda [] e))
    (hs : EnvSame O P Γ vs1 vs2) {n : Int} {v : Value} (hv : eval O P true n (.Env [] vs1) e = .Ok v) :
    ∃ m v', eval O P true m (.Env [] vs2) e = .Ok v' ∧ CSame O P (erase U) v v' :=
  (h GT [] [] e vs1 vs2 hGT tyAgree_nil hT (Inox.Equivalent.eqv_refl _) hbd hbd hbd2 hs).1 n v hv

/-- A type-checked expression `e` that has a value in an environment has one of the same code in any
environment of values of the same codes, and has none in both or in neither: the expression is the
body of a closure without parameters. The first environment may bind type parameters, to types that
agree with `σ`, and evaluate another expression `e1` of the same type at `σ`, where the closures of
the two are equivalent. -/
theorem let_val [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
    {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys)
    {e1 e : Expr} {U : Ty} (hT1 : tcE (pCs P) (pSs P) GT σ Γ e1 = some U)
    (hT : tcE (pCs P) (pSs P) GT [] Γ e = some U)
    (hL : LamsOk (.admitted O P) P GT [] Γ (.Lambda [] e))
    (hl : ByResults.on → EvalSame O P Γ e U) {vs1 vs2 : List Binding}
    (hev : Inox.Equivalent.EV (.ClosureV [] e1 (.Env tys vs1)) (.ClosureV [] e (.Env [] vs1)))
    (hfv : ∀ x, occurs_free x (.Lambda [] e1) = true → occurs_free x (.Lambda [] e) = true)
    (hbd : CtxBound Γ vs1 (.Lambda [] e))
    (hbd2 : CtxBound Γ vs2 (.Lambda [] e))
    (h : EnvSame O P Γ vs1 vs2) :
    (∀ {n : Int} {v : Value}, eval O P true n (.Env tys vs1) e1 = .Ok v →
      SelfT O P (erase U) v ∧ ∃ m v', eval O P true m (.Env [] vs2) e = .Ok v' ∧
        chainCodeT O P (erase U) v = chainCodeT O P (erase U) v') ∧
    ∀ {n : Int} {v : Value}, eval O P true n (.Env [] vs2) e = .Ok v →
      ∃ m v', eval O P true m (.Env tys vs1) e1 = .Ok v' := by
  have hbd1 : CtxBound Γ vs1 (.Lambda [] e1) := fun x hx => hbd x (hfv x hx)
  by_cases on : ByResults.on
  · obtain ⟨h1, h2⟩ := hl on GT σ tys e1 vs1 vs2 hGT hag hT1 hev hbd1 hbd hbd2 h
    refine ⟨fun hv => ?_, fun hv => h2 _ _ hv⟩
    obtain ⟨m, v', hv', hc⟩ := h1 _ _ hv
    exact ⟨(csame_self hc).1, m, v', hv', chainCodeT_eq hc⟩
  have hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → TCV O P (erase T) a := by
    intro x T a hx ha
    rcases h x T hx with ⟨a', _, h1, _, h2⟩ | ⟨h1, _⟩ <;> rw [h1] at ha <;> cases ha
    exact (csame_self h2).1.1
  have hb : tcE (pCs P) (pSs P) GT [] ((param_ids []).zip
      (erase_all ((param_types []).map (esubst fun x => List.lookup x []))) ++ Γ) e = some U := by
    simpa [param_ids, param_types] using hT
  have h0 := hL.lams _ _ _ .lam _ hb [] vs1 tyAgree_nil tysOk_nil hbd hval
  have : Asked (CloAsk (Ask.admitted O P) (erase_all ((param_types []).map
      (esubst fun x => σ.lookup x))) (erase U) (.ClosureV [] e1 (.Env tys vs1))) :=
    ⟨h0.imp (KeepsAdmitted.ev _ _ _ hev) (KeepsAdmitted.ev _ _ _ hev)⟩
  have hc : TCV O P (.FunctionType [] (erase U)) (.ClosureV [] e1 (.Env tys vs1)) :=
    .clo GT hGT σ Γ (ps := []) (by simpa [param_ids, param_types] using hT1) hbd1 hval hag
  have hcode := lam_csame hGT (ps := []) (b := e) (Γ := Γ) (U := U) hb hL
    (clo_csame GT hGT [] Γ [] hb tyAgree_nil tysOk_nil hL on)
    hbd hbd2 h rfl (selfT_of_tcv hc fun on' => (on on').elim) hev
  -- the bodies of the closures are the expressions
  have happ : ∀ {n : Int} {tys : List TypeBinding} {vs : List Binding} {e : Expr} {v : Value},
      eval O P true n (.Env tys vs) e = .Ok v →
        ∃ m, apply O P true m (.ClosureV [] e (.Env tys vs)) [] = .Ok v := by
    intro n tys vs e v h
    refine ⟨max n 0 + 1, ?_⟩
    rw [apply.eq_def]
    simp only [param_ids, bind_all, append_env]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    rw [← eval_with_answer] at h ⊢
    exact (Inox.BridgeWith.eval_mono_all hO (by omega) e _).ok h
  have hbody : ∀ {n : Int} {tys : List TypeBinding} {vs : List Binding} {e : Expr} {v : Value},
      apply O P true n (.ClosureV [] e (.Env tys vs)) [] = .Ok v →
        eval O P true (n - 1) (.Env tys vs) e = .Ok v := by
    intro n tys vs e v h
    rw [apply.eq_def] at h
    simp only [param_ids, bind_all, append_env] at h
    split at h
    · cases h
    · exact h
  have hcs := csame_apply_fun hO hTW (xs := []) (Ts := []) selfsW_nil
    hcode
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨m, v', hv', hs⟩ := hcs.1 _ _ (happ hv).choose_spec
    exact ⟨selfT_of_tcv (apply_tcv hO hc .nil (happ hv).choose_spec) fun on' => (on on').elim,
      _, v', hbody hv', chainCodeT_eq hs⟩
  · obtain ⟨m, v', hv', -⟩ := hcs.2 _ _ (happ hv).choose_spec
    exact ⟨_, v', hbody hv'⟩

/-- `let_val` of one expression, in environments that bind no types. -/
theorem let_val_nil [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P) {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {Γ : List (Id × Ty)} {e : Expr} {U : Ty}
    (hT : tcE (pCs P) (pSs P) GT [] Γ e = some U)
    (hL : LamsOk (.admitted O P) P GT [] Γ (.Lambda [] e))
    (hl : ByResults.on → EvalSame O P Γ e U) {vs1 vs2 : List Binding}
    (hbd : CtxBound Γ vs1 (.Lambda [] e)) (hbd2 : CtxBound Γ vs2 (.Lambda [] e))
    (h : EnvSame O P Γ vs1 vs2) :
    (∀ {n : Int} {v : Value}, eval O P true n (.Env [] vs1) e = .Ok v →
      SelfT O P (erase U) v ∧ ∃ m v', eval O P true m (.Env [] vs2) e = .Ok v' ∧
        chainCodeT O P (erase U) v = chainCodeT O P (erase U) v') ∧
    ∀ {n : Int} {v : Value}, eval O P true n (.Env [] vs2) e = .Ok v →
      ∃ m v', eval O P true m (.Env [] vs1) e = .Ok v' :=
  let_val hO hTW hGT tyAgree_nil hT hT hL hl (Inox.Equivalent.eqv_refl _) (fun _ h => h) hbd hbd2 h

open Classical in
/-- The function value of the lambda of the parameters `ps` and the body `b` with the lets of `ds`
around it, in the bindings `vs`: its closure, or, where a let has no value, the closure of the
lambda whose body has the lets. -/
noncomputable def letsFn (O : Oracle) (P : Program) (ds : List (Id × Expr)) (ps : List Param)
    (b : Expr) (vs : List Binding) : Value :=
  if h : ∃ v n, eval O P true n (.Env [] vs) (Inox.Lowered.letsE ds (.Lambda ps b)) = .Ok v then
    Classical.choose h
  else .ClosureV ps (Inox.Lowered.letsE ds b)
    (capture (.Env [] vs) (.Lambda ps (Inox.Lowered.letsE ds b)))

theorem letsFn_eq (hO : O.Sound) {ds : List (Id × Expr)} {ps : List Param} {b : Expr}
    {vs : List Binding} {n : Int} {v : Value}
    (h : eval O P true n (.Env [] vs) (Inox.Lowered.letsE ds (.Lambda ps b)) = .Ok v) :
    letsFn O P ds ps b vs = v := by
  have hx : ∃ v n, eval O P true n (.Env [] vs) (Inox.Lowered.letsE ds (.Lambda ps b)) = .Ok v :=
    ⟨v, n, h⟩
  rw [letsFn, dite_eq_left hx]
  obtain ⟨m, hm⟩ := Classical.choose_spec hx
  rw [← eval_with_answer] at h hm
  have := Inox.BridgeWith.eval_det hO (by rw [hm]; simp) (by rw [h]; simp)
  rw [hm, h] at this
  exact Result.Ok.inj this

/-- Without lets, it is the closure of the lambda. -/
theorem letsFn_nil (hO : O.Sound) {ps : List Param} {b : Expr} {vs : List Binding} :
    letsFn O P [] ps b vs = .ClosureV ps b (capture (.Env [] vs) (.Lambda ps b)) :=
  letsFn_eq hO (n := 0) (by simp [Inox.Lowered.letsE, eval])

theorem letsFn_none {ds : List (Id × Expr)} {ps : List Param} {b : Expr} {vs : List Binding}
    (h : ¬ ∃ v n, eval O P true n (.Env [] vs) (Inox.Lowered.letsE ds (.Lambda ps b)) = .Ok v) :
    letsFn O P ds ps b vs = .ClosureV ps (Inox.Lowered.letsE ds b)
      (capture (.Env [] vs) (.Lambda ps (Inox.Lowered.letsE ds b))) := by
  rw [letsFn, dite_eq_right_of_eq_false (eq_false h)]

/-- The function values of a lambda with lets around it, in environments whose values have the same
codes, are of its type and have the same code. -/
theorem letsFn_code [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
    {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) (hGT' : GTOk P GT')
    {Γ : List (Id × Ty)} {ds : List (Id × Expr)} {ps : List Param} {b : Expr} {U : Ty}
    (hT : tcE (pCs P) (pSs P) GT [] Γ (Inox.Lowered.letsE ds (.Lambda ps b)) = some U)
    (hT' : tcE (pCs P) (pSs P) GT' [] Γ (.Lambda ps (Inox.Lowered.letsE ds b)) = some U)
    (hL : LamsOk (.admitted O P) P GT [] Γ (.Lambda [] (Inox.Lowered.letsE ds (.Lambda ps b))))
    (hL' : LamsOk (.admitted O P) P GT' [] Γ (.Lambda [] (.Lambda ps (Inox.Lowered.letsE ds b))))
    (hl : ByResults.on → EvalSame O P Γ (Inox.Lowered.letsE ds (.Lambda ps b)) U)
    (hl' : ByResults.on → EvalSame O P Γ (.Lambda ps (Inox.Lowered.letsE ds b)) U)
    {vs1 vs2 : List Binding}
    (hbd : CtxBound Γ vs1 (.Lambda [] (Inox.Lowered.letsE ds (.Lambda ps b))))
    (hbd' : CtxBound Γ vs1 (.Lambda [] (.Lambda ps (Inox.Lowered.letsE ds b))))
    (hbd2 : CtxBound Γ vs2 (.Lambda [] (Inox.Lowered.letsE ds (.Lambda ps b))))
    (hbd2' : CtxBound Γ vs2 (.Lambda [] (.Lambda ps (Inox.Lowered.letsE ds b))))
    (h : EnvSame O P Γ vs1 vs2) :
    SelfT O P (erase U) (letsFn O P ds ps b vs1) ∧
      chainCodeT O P (erase U) (letsFn O P ds ps b vs1) =
        chainCodeT O P (erase U) (letsFn O P ds ps b vs2) := by
  have h1 := let_val_nil hO hTW hGT hT hL hl hbd hbd2 h
  by_cases hx : ∃ v n, eval O P true n (.Env [] vs1) (Inox.Lowered.letsE ds (.Lambda ps b)) = .Ok v
  · obtain ⟨v, n, hv⟩ := hx
    obtain ⟨ht, m, v', hv', hc⟩ := h1.1 hv
    rw [letsFn_eq hO hv, letsFn_eq hO hv']
    exact ⟨ht, hc⟩
  · have hx' : ¬ ∃ v n, eval O P true n (.Env [] vs2) (Inox.Lowered.letsE ds (.Lambda ps b)) =
        .Ok v := fun ⟨v, n, hv⟩ => let ⟨m, v', hv'⟩ := h1.2 hv; hx ⟨v', m, hv'⟩
    obtain ⟨ht, m, v', hv', hc⟩ := (let_val_nil hO hTW hGT' hT' hL' hl' hbd' hbd2' h).1 (n := 0)
      (v := .ClosureV ps (Inox.Lowered.letsE ds b)
        (capture (.Env [] vs1) (.Lambda ps (Inox.Lowered.letsE ds b)))) (by simp [eval])
    simp only [eval, Result.Ok.injEq] at hv'
    subst hv'
    rw [letsFn_none hx, letsFn_none hx']
    exact ⟨ht, hc⟩

/-- The lets of `ds` can be moved into a lambda of the parameters `ps`: no let binds a parameter,
nor reads one. -/
def letsIn (ps : List Param) (ds : List (Id × Expr)) : Bool :=
  ds.all fun d => !mem_id d.1 (param_ids ps) &&
    (param_ids ps).all fun x => !occurs_free x d.2

theorem mem_id_iff {x : Id} : ∀ {xs : List Id}, mem_id x xs = true ↔ x ∈ xs
  | [] => by simp [mem_id]
  | y :: xs => by simp [mem_id, mem_id_iff (xs := xs)]

theorem lookup_append_not_mem {bs vs : List Binding} {z : Id}
    (h : ∀ v, Binding.Binding z v ∉ bs) : lookup_var (bs ++ vs) z = lookup_var vs z := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    obtain ⟨y, v⟩ := p
    have hne : z ≠ y := fun e => h v (by rw [e]; exact List.mem_cons_self)
    simp only [List.cons_append, lookup_var, hne]
    exact ih fun v h' => h v (List.mem_cons_of_mem _ h')

theorem lookup_append_congr (bs : List Binding) {vs1 vs2 : List Binding} {z : Id}
    (h : lookup_var vs1 z = lookup_var vs2 z) :
    lookup_var (bs ++ vs1) z = lookup_var (bs ++ vs2) z := by
  induction bs with
  | nil => exact h
  | cons p bs ih =>
    cases p
    simp only [List.cons_append, lookup_var, ih]

/-- Bindings of the parameters bind nothing else. -/
theorem bind_all_names : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ {z v}, Binding.Binding z v ∈ bs → z ∈ ids
  | [], [], _, h, z, v, hz => by cases h; cases hz
  | [], _ :: _, _, h, _, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _, _ => by simp [bind_all] at h
  | x :: ids, w :: xs, bs, h, z, v, hz => by
    simp only [bind_all] at h
    split at h
    · next bs' hb =>
      cases h
      rcases List.mem_cons.mp hz with hz | hz
      · cases hz; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (bind_all_names hb hz)
    · cases h
    · cases h

/-- An application of the closure that a lambda gives with lets around it is one of the lambda whose
body has the lets. -/
theorem lets_applyA {A : Asm} (hA : Inox.FLocal.ALocal A) (hO : O.Sound) {ps : List Param} {b : Expr} {tys : List TypeBinding} {n k : Int}
    {f r : Value} {as : List Value} :
    ∀ {ds : List (Id × Expr)} {vs : List Binding}, letsIn ps ds = true →
    fevalA A noGraph O P n (.Env tys vs) (Inox.Lowered.letsE ds (.Lambda ps b)) = .Ok f →
    fapplyA A noGraph O P k f as = .Ok r →
    ∃ m, fapplyA A noGraph O P m (.ClosureV ps (Inox.Lowered.letsE ds b) (.Env tys vs)) as = .Ok r
  | [], vs, _, hf, hr => by
    simp only [Inox.Lowered.letsE, List.foldr_nil, fevalA, Result.Ok.injEq] at hf
    subst hf
    rw [Inox.FLocal.fapply_capture hA] at hr
    exact ⟨k, hr⟩
  | (x, a) :: ds, vs, hd, hf, hr => by
    simp only [letsIn, List.all_cons, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hd
    obtain ⟨⟨hx, ha⟩, hd⟩ := hd
    simp only [Inox.Lowered.letsE, List.foldr_cons, fevalA] at hf
    split at hf
    · next w hw =>
      obtain ⟨m, hm⟩ := lets_applyA hA hO (ds := ds) (vs := .Binding x w :: vs)
        (by simpa only [letsIn, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] using hd)
        hf hr
      rw [fapplyA_closure] at hm
      split at hm
      · cases hm
      next hm0 =>
      cases hbs : bind_all (param_ids ps) as with
      | Ok bs =>
        rw [hbs] at hm
        simp only at hm
        refine ⟨max m (max n 0 + 1), ?_⟩
        rw [fapplyA_closure, dite_eq_right_of_eq_false (eq_false (by omega)), hbs]
        have hw' : fevalA A noGraph O P (max m (max n 0 + 1) - 1) (.Env tys (append_env bs vs)) a =
            .Ok w := by
          rw [(Inox.FLocal.flocal_all hA _).1 a (Nat.lt_succ_self _) _ _ _ vs]
          · exact (feval_mono_all hO (by omega) a _).ok hw
          · intro z hz
            rw [Inox.FLocal.append_env_eq]
            exact lookup_append_not_mem fun v hv => by
              rw [ha z (bind_all_names hbs hv)] at hz
              cases hz
        simp only [Inox.Lowered.letsE, List.foldr_cons, fevalA, hw']
        have hl : fevalA A noGraph O P (m - 1) (.Env tys (.Binding x w :: append_env bs vs))
            (Inox.Lowered.letsE ds b) = .Ok r := by
          rw [← hm]
          refine (Inox.FLocal.flocal_all hA _).1 _ (Nat.lt_succ_self _) _ _ _ _ fun z _ => ?_
          simp only [Inox.FLocal.append_env_eq]
          by_cases hzx : z = x
          · subst hzx
            rw [lookup_append_not_mem fun v hv => by
              rw [mem_id_iff.mpr (bind_all_names hbs hv)] at hx
              cases hx]
            simp [lookup_var]
          · simp only [lookup_var, hzx]
            exact lookup_append_congr bs (by simp [lookup_var, hzx])
        exact (feval_mono_all hO (by omega) _ _).ok hl
      | Stuck => rw [hbs] at hm; cases hm
      | OutOfFuel => rw [hbs] at hm; cases hm
    all_goals simp at hf

/-- An application of the lambda whose body has the lets is one of the closure that the lambda gives
with the lets around it, where the lets have values. -/
theorem apply_letsA {A : Asm} (hA : Inox.FLocal.ALocal A) (hO : O.Sound) {ps : List Param} {b : Expr} {tys : List TypeBinding} {n k : Int}
    {f r : Value} {as : List Value} :
    ∀ {ds : List (Id × Expr)} {vs : List Binding}, letsIn ps ds = true →
    fevalA A noGraph O P n (.Env tys vs) (Inox.Lowered.letsE ds (.Lambda ps b)) = .Ok f →
    fapplyA A noGraph O P k (.ClosureV ps (Inox.Lowered.letsE ds b) (.Env tys vs)) as = .Ok r →
    fapplyA A noGraph O P k f as = .Ok r
  | [], vs, _, hf, hr => by
    simp only [Inox.Lowered.letsE, List.foldr_nil, fevalA, Result.Ok.injEq] at hf
    subst hf
    rw [Inox.FLocal.fapply_capture hA]
    exact hr
  | (x, a) :: ds, vs, hd, hf, hr => by
    simp only [letsIn, List.all_cons, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hd
    obtain ⟨⟨hx, ha⟩, hd⟩ := hd
    simp only [Inox.Lowered.letsE, List.foldr_cons, fevalA] at hf
    split at hf
    · next w hw =>
      refine apply_letsA hA hO (ds := ds) (vs := .Binding x w :: vs)
        (by simpa only [letsIn, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] using hd)
        hf ?_
      rw [fapplyA_closure] at hr ⊢
      split at hr
      · cases hr
      next hk0 =>
      rw [dite_eq_right_of_eq_false (eq_false hk0)]
      cases hbs : bind_all (param_ids ps) as with
      | Ok bs =>
        rw [hbs] at hr
        simp only at hr ⊢
        simp only [Inox.Lowered.letsE, List.foldr_cons, fevalA] at hr
        split at hr
        · next w' hw' =>
          rw [(Inox.FLocal.flocal_all hA _).1 a (Nat.lt_succ_self _) _ _ _ vs] at hw'
          · obtain rfl : w' = w := by
              have h1 := (feval_mono_all hO (Int.le_max_left n (k - 1)) a _).ok hw
              have h2 := (feval_mono_all hO (Int.le_max_right n (k - 1)) a _).ok hw'
              exact Result.Ok.inj (h2.symm.trans h1)
            rw [← hr]
            refine (Inox.FLocal.flocal_all hA _).1 _ (Nat.lt_succ_self _) _ _ _ _ fun z _ => ?_
            simp only [Inox.FLocal.append_env_eq]
            by_cases hzx : z = x
            · subst hzx
              rw [lookup_append_not_mem fun v hv => by
                rw [mem_id_iff.mpr (bind_all_names hbs hv)] at hx
                cases hx]
              simp [lookup_var]
            · simp only [lookup_var, hzx]
              exact lookup_append_congr bs (by simp [lookup_var, hzx])
          · intro z hz
            rw [Inox.FLocal.append_env_eq]
            exact lookup_append_not_mem fun v hv => by
              rw [ha z (bind_all_names hbs hv)] at hz
              cases hz
        all_goals simp at hr
      | Stuck => rw [hbs] at hr; cases hr
      | OutOfFuel => rw [hbs] at hr; cases hr
    all_goals simp at hf

/-- `lets_applyA`, of the evaluator of the proofs. -/
theorem lets_apply (hO : O.Sound) {ps : List Param} {b : Expr} {tys : List TypeBinding} {n k : Int}
    {f r : Value} {as : List Value} {ds : List (Id × Expr)} {vs : List Binding} (hd : letsIn ps ds = true)
    (hf : feval noGraph O P n (.Env tys vs) (Inox.Lowered.letsE ds (.Lambda ps b)) = .Ok f)
    (hr : fapply noGraph O P k f as = .Ok r) :
    ∃ m, fapply noGraph O P m (.ClosureV ps (Inox.Lowered.letsE ds b) (.Env tys vs)) as = .Ok r :=
  lets_applyA Inox.FLocal.asmC_local hO hd hf hr

/-- `apply_letsA`, of the evaluator of the proofs. -/
theorem apply_lets (hO : O.Sound) {ps : List Param} {b : Expr} {tys : List TypeBinding} {n k : Int}
    {f r : Value} {as : List Value} {ds : List (Id × Expr)} {vs : List Binding} (hd : letsIn ps ds = true)
    (hf : feval noGraph O P n (.Env tys vs) (Inox.Lowered.letsE ds (.Lambda ps b)) = .Ok f)
    (hr : fapply noGraph O P k (.ClosureV ps (Inox.Lowered.letsE ds b) (.Env tys vs)) as = .Ok r) :
    fapply noGraph O P k f as = .Ok r :=
  apply_letsA Inox.FLocal.asmC_local hO hd hf hr

end Inox.Joined
