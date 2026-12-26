/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRel
public import Inox.InputNormCalls
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputNormOps
import all Inox.InputNormCtrl
import all Inox.InputNormCalls
import all Inox.InputRel

@[expose] public section

/-!
# The simulation up to a relation of the expressions that values hold

`SimR R` is `SimAt` with the relation `RV R` in place of the rewriting `normV f`: wherever the
source has a value in an environment, the target has a related value in any related environment,
in a related program. A quantifier binds any value on both sides, and every value is related to
itself where `R` is reflexive, which `normV` can't say.

This module gives the relation of programs (`ProgR`) and the simulation of variables, bindings,
lambdas, the control constructs, applications, calls and propositions in value position.
-/

namespace Inox.InputNorm
open Inox.Semantics

/-! ## Related programs -/

section
variable (R : Expr → Expr → Prop)

/-- Functions of the same signature with related bodies. -/
def FDR : FunDef → FunDef → Prop
  | .FunDef g tps xs ts r b, .FunDef g' tps' xs' ts' r' b' =>
    g' = g ∧ tps' = tps ∧ xs' = xs ∧ ts' = ts ∧ r' = r ∧ R b b'

/-- Interpretations of the same signature with related bodies. -/
def IR : Interpretation → Interpretation → Prop
  | .Interpretation u tps xs ts r b, .Interpretation u' tps' xs' ts' r' b' =>
    u' = u ∧ tps' = tps ∧ xs' = xs ∧ ts' = ts ∧ r' = r ∧ R b b'

/-- Programs that differ in the bodies of their functions and interpretations, which are related. -/
def ProgR : Program → Program → Prop
  | .Program fs cs ss is eq ft, .Program fs' cs' ss' is' eq' ft' =>
    List.Forall₂ (FDR R) fs fs' ∧ cs' = cs ∧ ss' = ss ∧ List.Forall₂ (IR R) is is' ∧ eq' = eq ∧
      ft' = ft
end

variable {R : Expr → Expr → Prop}

theorem progR_norm {f : Expr → Expr} {Good : Expr → Prop} {P : Program} (hP : GoodP Good P) :
    ProgR (NormRel f Good) P (normP f P) := by
  cases P with
  | Program fs cs ss is eq ft =>
    obtain ⟨h1, h2⟩ := hP
    refine ⟨?_, rfl, rfl, ?_, rfl, rfl⟩
    · rw [List.forall₂_map_right_iff]
      refine List.forall₂_same.2 fun fd hm => ?_
      cases fd
      exact ⟨rfl, rfl, rfl, rfl, rfl, h1 _ hm, rfl⟩
    · rw [List.forall₂_map_right_iff]
      refine List.forall₂_same.2 fun i hm => ?_
      cases i
      exact ⟨rfl, rfl, rfl, rfl, rfl, h2 _ hm, rfl⟩

theorem ProgR.mono {R' : Expr → Expr → Prop} (hR : ∀ b b', R b b' → R' b b') {P P' : Program}
    (h : ProgR R P P') : ProgR R' P P' := by
  cases P; cases P'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1.imp ?_, h2, h3, h4.imp ?_, h5, h6⟩
  · intro a b hab; cases a; cases b
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hab
    exact ⟨e1, e2, e3, e4, e5, hR _ _ e6⟩
  · intro a b hab; cases a; cases b
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hab
    exact ⟨e1, e2, e3, e4, e5, hR _ _ e6⟩

theorem lookup_fun_r {g : Id} : ∀ {fs fs' : List FunDef} {fd : FunDef},
    List.Forall₂ (FDR R) fs fs' → lookup_fun fs g = .Ok fd →
    ∃ fd', lookup_fun fs' g = .Ok fd' ∧ FDR R fd fd'
  | [], _, _, _, h => by simp only [lookup_fun] at h; cases h
  | .FunDef g1 _ _ _ _ _ :: _, .FunDef g2 _ _ _ _ _ :: _, _, .cons hd hs, h => by
    have e1 := hd.1
    subst e1
    by_cases e : g = g2
    · simp only [lookup_fun, e, ↓reduceDIte] at h ⊢; cases h; exact ⟨_, rfl, hd⟩
    · simp only [lookup_fun, e, ↓reduceDIte] at h ⊢; exact lookup_fun_r hs h

theorem lookup_interpretation_r {g : Id} {tps : List Ty} : ∀ {is is' : List Interpretation}
    {i : Interpretation}, List.Forall₂ (IR R) is is' → lookup_interpretation is g tps = .Ok i →
    ∃ i', lookup_interpretation is' g tps = .Ok i' ∧ IR R i i'
  | [], _, _, _, h => by simp only [lookup_interpretation] at h; cases h
  | .Interpretation g1 us _ _ _ _ :: _, .Interpretation g2 us' _ _ _ _ :: _, _, .cons hd hs, h => by
    have e1 := hd.1
    have e2 := hd.2.1
    subst e1 e2
    by_cases e : g = g2 ∧ tps = us'
    · simp only [lookup_interpretation, e, and_self, ↓reduceDIte] at h ⊢
      cases h; exact ⟨_, rfl, hd⟩
    · simp only [lookup_interpretation, e, ↓reduceDIte] at h ⊢; exact lookup_interpretation_r hs h

/-! ## The simulation at a fuel -/

section
variable (R : Expr → Expr → Prop) (As As' : Asm) (O : Oracle) (P P' : Program)

/-- At the fuel `fuel`, wherever `a` has a value (with the assumptions `As`, in `P`), `a'` has a
related one (with the assumptions `As'`, in `P'`) in each related environment. -/
def SimR (fuel : Int) (a a' : Expr) : Prop :=
  ∀ env env' v, REnv R env env' → fevalA As noGraph O P fuel env a = .Ok v →
    ∃ v', fevalA As' noGraph O P' fuel env' a' = .Ok v' ∧ RV R v v'

/-- The same of lists of expressions, element by element. -/
def SimsR (fuel : Int) (as as' : List Expr) : Prop :=
  ∀ env env' vs, REnv R env env' → feval_listA As noGraph O P fuel env as = .Ok vs →
    ∃ vs', feval_listA As' noGraph O P' fuel env' as' = .Ok vs' ∧ RVs R vs vs'

/-- At the fuel `fuel`, the applications of related values to related arguments are related. -/
def AppR (fuel : Int) : Prop :=
  ∀ g g' vs vs' r, RV R g g' → RVs R vs vs' → fapplyA As noGraph O P fuel g vs = .Ok r →
    ∃ r', fapplyA As' noGraph O P' fuel g' vs' = .Ok r' ∧ RV R r r'

/-- At the fuel `fuel`, the calls of a function to related arguments are related. -/
def CallR (fuel : Int) : Prop :=
  ∀ g tps tenv vs vs' r, RVs R vs vs' → fcallA As noGraph O P fuel g tps tenv vs = .Ok r →
    ∃ r', fcallA As' noGraph O P' fuel g tps tenv vs' = .Ok r' ∧ RV R r r'

/-- Related bodies are simulated at the fuel `fuel`. -/
def BodiesR (fuel : Int) : Prop := ∀ b b', R b b' → SimR R As As' O P P' fuel b b'

/-- Where the source's assumptions hold `p` in an environment, the target's hold `p'` in each
related one. -/
def AsHoldsR (p p' : Expr) : Prop :=
  ∀ env env', REnv R env env' → As.as env p = some true → As'.as env' p' = some true
end

variable {As As' : Asm} {O : Oracle} {P P' : Program} {fuel : Int}

theorem simsR_nil : SimsR R As As' O P P' fuel [] [] := fun _ _ _ _ h => by
  simp only [feval_listA] at h ⊢; cases h; exact ⟨[], rfl, .nil⟩

theorem simsR_cons {a a' : Expr} {as as' : List Expr} (ha : SimR R As As' O P P' fuel a a')
    (hs : SimsR R As As' O P P' fuel as as') : SimsR R As As' O P P' fuel (a :: as) (a' :: as') := by
  intro env env' vs he h
  rw [feval_listA] at h ⊢
  rcases hv : fevalA As noGraph O P fuel env a with v | _ | _ <;> simp only [hv] at h <;>
    try cases h
  rcases hw : feval_listA As noGraph O P fuel env as with ws | _ | _ <;> simp only [hw] at h <;>
    cases h
  obtain ⟨v', e1, r1⟩ := ha env env' v he hv
  obtain ⟨ws', e2, r2⟩ := hs env env' ws he hw
  exact ⟨_, by simp only [e1, e2], .cons r1 r2⟩

theorem simsR_of_forall₂ {as as' : List Expr} (h : List.Forall₂ (SimR R As As' O P P' fuel) as as') :
    SimsR R As As' O P P' fuel as as' := by
  induction h with
  | nil => exact simsR_nil
  | cons ha _ ih => exact simsR_cons ha ih

theorem rcong_Variable (x : Id) : SimR R As As' O P P' fuel (.Variable x) (.Variable x) := by
  intro env env' v he h
  simp only [fevalA] at h ⊢
  exact he.lookup h

theorem rcong_Let (x : Id) {a a' b b' : Expr} (ha : SimR R As As' O P P' fuel a a')
    (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.Let x a b) (.Let x a' b') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hv : fevalA As noGraph O P fuel env a with w | _ | _ <;> simp only [hv] at h <;>
    try cases h
  obtain ⟨w', e1, r1⟩ := ha env env' w he hv
  obtain ⟨v', e2, r2⟩ := hb _ _ v (he.bind r1) h
  exact ⟨v', by rw [fevalA, e1]; exact e2, r2⟩

theorem rcong_Lambda (ps : List Param) {b b' : Expr} (hb : R b b')
    (hfv : ∀ x, occurs_free x (.Lambda ps b') = occurs_free x (.Lambda ps b)) :
    SimR R As As' O P P' fuel (.Lambda ps b) (.Lambda ps b') := by
  intro env env' v he h
  simp only [fevalA, Result.Ok.injEq] at h
  subst h
  exact ⟨_, by simp only [fevalA], .closure hb (he.capture hfv)⟩

theorem rcong_Application {g g' : Expr} {as as' : List Expr} (hg : SimR R As As' O P P' fuel g g')
    (hs : SimsR R As As' O P P' fuel as as') (happ : AppR R As As' O P P' fuel) :
    SimR R As As' O P P' fuel (.Application g as) (.Application g' as') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hv : fevalA As noGraph O P fuel env g with w | _ | _ <;> simp only [hv] at h <;>
    try cases h
  rcases hw : feval_listA As noGraph O P fuel env as with ws | _ | _ <;> simp only [hw] at h <;>
    try cases h
  obtain ⟨w', e1, r1⟩ := hg env env' w he hv
  obtain ⟨ws', e2, r2⟩ := hs env env' ws he hw
  obtain ⟨v', e3, r3⟩ := happ w w' ws ws' v r1 r2 h
  exact ⟨v', by rw [fevalA, e1]; simp only [e2, e3], r3⟩

/-! ## Control constructs -/

theorem simR_bool {a a' : Expr} (ha : SimR R As As' O P P' fuel a a') {env env' : Env} {b : Bool}
    (he : REnv R env env') (h : feval_boolA As noGraph O P fuel env a = .Ok b) :
    feval_boolA As' noGraph O P' fuel env' a' = .Ok b := by
  rw [feval_boolA] at h ⊢
  rcases hv : fevalA As noGraph O P fuel env a with v | _ | _ <;> simp only [hv] at h <;>
    try cases h
  obtain ⟨v', e, r⟩ := ha env env' v he hv
  rw [e]
  cases v <;> first | (cases h; rw [r.bool]) | cases h

theorem rcong_IfExpr {c c' a a' b b' : Expr} (hc : SimR R As As' O P P' fuel c c')
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.IfExpr c a b) (.IfExpr c' a' b') := by
  intro env env' v he h
  rw [fevalA] at h ⊢
  rcases hv : feval_boolA As noGraph O P fuel env c with x | _ | _ <;> simp only [hv] at h <;>
    try cases h
  rw [simR_bool hc he hv]
  cases x
  · exact hb env env' v he h
  · exact ha env env' v he h

theorem rcong_Assume {c c' a a' : Expr} (hc : SimR R As As' O P P' fuel c c')
    (ha : SimR R As As' O P P' fuel a a') :
    SimR R As As' O P P' fuel (.Assume c a) (.Assume c' a') := by
  intro env env' v he h
  rw [fevalA] at h ⊢
  rcases hv : feval_boolA As noGraph O P fuel env c with x | _ | _ <;> simp only [hv] at h <;>
    try cases h
  rw [simR_bool hc he hv]
  cases x
  · cases h
  · exact ha env env' v he h

theorem rcong_Implies {a a' b b' : Expr} (ha : SimR R As As' O P P' fuel a a')
    (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.Implies a b) (.Implies a' b') := by
  intro env env' v he h
  rw [fevalA] at h ⊢
  rcases hv : feval_boolA As noGraph O P fuel env a with x | _ | _ <;> simp only [hv] at h <;>
    try cases h
  rw [simR_bool ha he hv]
  cases x
  · cases h; exact ⟨_, rfl, .scalar rfl⟩
  · simp only [↓reduceDIte] at h ⊢
    rcases hw : feval_boolA As noGraph O P fuel env b with y | _ | _ <;> simp only [hw] at h <;>
      cases h
    rw [simR_bool hb he hw]
    exact ⟨_, rfl, .scalar rfl⟩

theorem rcong_Error : SimR R As As' O P P' fuel .Error .Error := by
  intro env env' v he h
  rw [fevalA] at h
  cases h

theorem andR {es es' : List Expr} (hs : List.Forall₂ (SimR R As As' O P P' fuel) es es')
    {env env' : Env} {v : Value} (he : REnv R env env')
    (h : feval_andA As noGraph O P fuel env es = .Ok v) :
    ∃ v', feval_andA As' noGraph O P' fuel env' es' = .Ok v' ∧ RV R v v' := by
  induction hs generalizing v with
  | nil => rw [feval_andA] at h ⊢; cases h; exact ⟨_, rfl, .scalar rfl⟩
  | @cons a a' _ _ ha _ ih =>
    rw [feval_andA] at h ⊢
    rcases hv : feval_boolA As noGraph O P fuel env a with x | _ | _ <;> simp only [hv] at h <;>
      try cases h
    rw [simR_bool ha he hv]
    cases x
    · cases h; exact ⟨_, rfl, .scalar rfl⟩
    · exact ih h

theorem orR {es es' : List Expr} (hs : List.Forall₂ (SimR R As As' O P P' fuel) es es')
    {env env' : Env} {v : Value} (he : REnv R env env')
    (h : feval_orA As noGraph O P fuel env es = .Ok v) :
    ∃ v', feval_orA As' noGraph O P' fuel env' es' = .Ok v' ∧ RV R v v' := by
  induction hs generalizing v with
  | nil => rw [feval_orA] at h ⊢; cases h; exact ⟨_, rfl, .scalar rfl⟩
  | @cons a a' _ _ ha _ ih =>
    rw [feval_orA] at h ⊢
    rcases hv : feval_boolA As noGraph O P fuel env a with x | _ | _ <;> simp only [hv] at h <;>
      try cases h
    rw [simR_bool ha he hv]
    cases x
    · exact ih h
    · cases h; exact ⟨_, rfl, .scalar rfl⟩

theorem rcong_And {es es' : List Expr} (hs : List.Forall₂ (SimR R As As' O P P' fuel) es es') :
    SimR R As As' O P P' fuel (.And es) (.And es') := by
  intro env env' v he h
  rw [fevalA] at h ⊢
  exact andR hs he h

theorem rcong_Or {es es' : List Expr} (hs : List.Forall₂ (SimR R As As' O P P' fuel) es es') :
    SimR R As As' O P P' fuel (.Or es) (.Or es') := by
  intro env env' v he h
  rw [fevalA] at h ⊢
  exact orR hs he h

theorem rcong_PropAssume {p p' a a' : Expr} (hp : AsHoldsR R As As' p p')
    (ha : SimR R As As' O P P' fuel a a') :
    SimR R As As' O P P' fuel (.PropAssume p a) (.PropAssume p' a') := by
  intro env env' v he h
  rw [fevalA] at h ⊢
  rcases hv : As.as env p with _ | _ | _ <;> simp only [hv] at h <;> try cases h
  rw [hp env env' he hv]
  exact ha env env' v he h

/-! ## Applications and calls -/

theorem appR (hb : 0 < fuel → BodiesR R As As' O P P' (fuel - 1)) : AppR R As As' O P P' fuel := by
  intro g g' vs vs' r hg hvs h
  cases hg with
  | @closure ps b b' e0 e0' hb' he =>
    cases he with
    | @env tys bs0 bs0' hbs =>
      simp only [fapplyA] at h ⊢
      by_cases hf : fuel ≤ 0
      · simp only [hf, ↓reduceDIte] at h; cases h
      simp only [hf, ↓reduceDIte] at h ⊢
      rcases e : bind_all (param_ids ps) vs with bs | _ | _ <;> simp only [e] at h <;> try cases h
      obtain ⟨bs', e', hr⟩ := hvs.bindAll e
      rw [e']
      exact hb (by omega) _ _ hb' _ _ r (.env (hr.append hbs)) h
  | scalar hs =>
    cases g <;> simp only [Scalar, reduceCtorEq] at hs <;> simp only [fapplyA] at h <;> cases h
  | _ => simp only [fapplyA] at h; cases h

theorem callR (hP : ProgR R P P') (hb : 0 < fuel → BodiesR R As As' O P P' (fuel - 1)) :
    CallR R As As' O P P' fuel := by
  intro g tps tenv vs vs' r hvs h
  cases P with
  | Program fs cs ss is eq ft =>
  cases P' with
  | Program fs' cs' ss' is' eq' ft' =>
    obtain ⟨h1, -⟩ := hP
    simp only [fcallA] at h ⊢
    by_cases hf : fuel ≤ 0
    · simp only [hf, ↓reduceDIte] at h; cases h
    simp only [hf, ↓reduceDIte] at h ⊢
    rcases e : lookup_fun fs g with fd | _ | _ <;> simp only [e] at h <;> try cases h
    obtain ⟨fd', e1, hd⟩ := lookup_fun_r h1 e
    simp only [noGraph, e1]
    cases fd with
    | FunDef _ tparams params _ _ body =>
    cases fd' with
    | FunDef _ tparams' params' _ _ body' =>
      obtain ⟨-, d2, d3, -, -, d6⟩ := hd
      subst d2 d3
      simp only at h ⊢
      rcases e2 : bind_all params' vs with bs | _ | _ <;> simp only [e2] at h <;> try cases h
      obtain ⟨bs', e3, hr⟩ := hvs.bindAll e2
      simp only [e3]
      exact hb (by omega) _ _ d6 _ _ r (.env hr) h

theorem rcong_FunctionInvocation {g : Id} {tps : List Ty} {as as' : List Expr}
    (hs : SimsR R As As' O P P' fuel as as') (hc : CallR R As As' O P P' fuel) :
    SimR R As As' O P P' fuel (.FunctionInvocation g tps as) (.FunctionInvocation g tps as') := by
  intro env env' v he h
  rw [fevalA] at h ⊢
  rcases hw : feval_listA As noGraph O P fuel env as with ws | _ | _ <;> simp only [hw] at h <;>
    try cases h
  obtain ⟨ws', e, r⟩ := hs env env' ws he hw
  rw [e, he.types]
  exact hc _ _ _ _ _ _ r h

theorem rcong_UninterpretedCall {g : Id} {tps : List Ty} {as as' : List Expr} (hP : ProgR R P P')
    (hb : 0 < fuel → BodiesR R As As' O P P' (fuel - 1)) (hs : SimsR R As As' O P P' fuel as as') :
    SimR R As As' O P P' fuel (.UninterpretedCall g tps as) (.UninterpretedCall g tps as') := by
  intro env env' v he h
  rw [fevalA] at h ⊢
  rcases hw : feval_listA As noGraph O P fuel env as with ws | _ | _ <;> simp only [hw] at h <;>
    try cases h
  obtain ⟨ws', e, r⟩ := hs env env' ws he hw
  rw [e, he.types]
  by_cases hf : fuel ≤ 0
  · simp only [hf, ↓reduceDIte] at h; cases h
  simp only [hf, ↓reduceDIte] at h ⊢
  cases P with
  | Program fs cs ss is eq ft =>
  cases P' with
  | Program fs' cs' ss' is' eq' ft' =>
    obtain ⟨-, -, -, h4, -⟩ := hP
    simp only at h ⊢
    rcases e1 : lookup_interpretation is g (erase_all (O.resolve_all (env_types env) tps))
      with i | _ | _ <;> simp only [e1] at h <;> try cases h
    obtain ⟨i', e2, hi⟩ := lookup_interpretation_r h4 e1
    simp only [e2]
    cases i with
    | Interpretation _ _ params _ _ body =>
    cases i' with
    | Interpretation _ _ params' _ _ body' =>
      obtain ⟨-, -, d3, -, -, d4⟩ := hi
      subst d3
      simp only at h ⊢
      rcases e3 : bind_all params' ws with bs | _ | _ <;> simp only [e3] at h <;> try cases h
      obtain ⟨bs', e4, hr⟩ := r.bindAll e3
      simp only [e4]
      exact hb (by omega) _ _ d4 _ _ v (.env hr) h

/-- A proposition in value position, which evaluates to itself in its captured environment, is
simulated by a related one that also evaluates to itself. -/
theorem rcong_prop {e e' : Expr}
    (hp : ∀ B Q env, fevalA B noGraph O Q fuel env e = .Ok (.PropV e (capture env e)))
    (hp' : ∀ B Q env, fevalA B noGraph O Q fuel env e' = .Ok (.PropV e' (capture env e')))
    (hR : R e e') (hfv : ∀ x, occurs_free x e' = occurs_free x e) :
    SimR R As As' O P P' fuel e e' := by
  intro env env' v he h
  rw [hp] at h
  cases h
  exact ⟨_, hp' _ _ _, .prop hR (he.capture hfv)⟩

theorem rcong_propForm {e e' : Expr} (h : PropForm e) (h' : PropForm e') (hR : R e e')
    (hfv : ∀ x, occurs_free x e' = occurs_free x e) :
    SimR R As As' O P P' fuel e e' :=
  rcong_prop (eval_propForm h) (eval_propForm h') hR hfv

/-- Related bodies are simulated at every fuel, where at each fuel they are simulated when they
are at the fuels below. -/
theorem bodiesR_all
    (step : ∀ n : Int, (0 < n → BodiesR R As As' O P P' (n - 1)) → BodiesR R As As' O P P' n) :
    ∀ n, BodiesR R As As' O P P' n := by
  suffices h : ∀ k : Nat, ∀ n : Int, n.toNat = k → BodiesR R As As' O P P' n from
    fun n => h _ n rfl
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih => exact fun n hn => step n fun hp => ih _ (by omega) _ rfl

end Inox.InputNorm

namespace Inox.InputNorm
open Inox.Semantics

/-- The oracle answers the questions about related values, in the related program `P'`, as it
answers them about the values in `P`: where it gives an answer about the latter, it gives the same
answer, or a related value, about the former. `NormResp` is the case of the rewriting. -/
structure RespR (R : Expr → Expr → Prop) (O : Oracle) (P P' : Program) : Prop where
  value_eq : ∀ fuel a a' b b' r, RV R a a' → RV R b b' → O.value_eq P fuel a b = .Ok r →
    O.value_eq P' fuel a' b' = .Ok r
  set_contains : ∀ fuel xs xs' a a' r, RVs R xs xs' → RV R a a' →
    O.set_contains P fuel xs a = .Ok r → O.set_contains P' fuel xs' a' = .Ok r
  subset : ∀ fuel xs xs' ys ys' r, RVs R xs xs' → RVs R ys ys' → O.subset P fuel xs ys = .Ok r →
    O.subset P' fuel xs' ys' = .Ok r
  bag_get : ∀ fuel es es' a a' r, RBag R es es' → RV R a a' → O.bag_get P fuel es a = .Ok r →
    O.bag_get P' fuel es' a' = .Ok r
  map_get : ∀ fuel es es' k k' d d' r, RMap R es es' → RV R k k' → RV R d d' →
    O.map_get P fuel es k d = .Ok r → ∃ r', O.map_get P' fuel es' k' d' = .Ok r' ∧ RV R r r'

end Inox.InputNorm
