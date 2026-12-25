/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ClosedEval
public import Inox.Closures
public import Inox.Joined.AnswerAsm
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Whether a term has a value

`ClosedEval.ceval` represents the value that a term has, if it has one. `hasV` tells that it has
one, with enough fuel, and `neverV` that it has none with any fuel: it gets stuck, as where it
assumes what is false. Both read the program, function values and constructions as `ceval` does, in
an environment that gives what is known of the values of the variables.

A term of `hasV` assumes no proposition, so it has its value whatever the truth of these: in the
semantics as in the evaluator of the proofs (`hasV_sound`).
-/

namespace Inox.ClosedEval

open Inox.Semantics Inox.Simplified Inox.Closures

/-- Whether `e` has a value, as found `n` deep, where `g` gives what is known of the values of its variables. -/
def hasV (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Nat → CEnv → Expr → Bool
  | 0, _, _ => false
  | n + 1, g, e =>
    let isB (e : Expr) : Option Bool := match ceval fns cs n g e with
      | .lit (.BoolV b) => some b
      | _ => none
    match e with
    | .Variable x => g.names.contains x
    | .Lambda _ _ => true
    | .Let x v b => hasV fns cs ss n g v &&
        hasV fns cs ss n ((CEnv.cons x (ceval fns cs n g v) .nil).over g) b
    | .Assume p b => hasV fns cs ss n g p && isB p == some true && hasV fns cs ss n g b
    | .IfExpr p a b => hasV fns cs ss n g p && match isB p with
      | some true => hasV fns cs ss n g a
      | some false => hasV fns cs ss n g b
      | none => false
    | .Not a => hasV fns cs ss n g a && (isB a).isSome
    | .Implies a b => hasV fns cs ss n g a && match isB a with
      | some true => hasV fns cs ss n g b && (isB b).isSome
      | some false => true
      | none => false
    | .And [] | .Or [] => true
    | .And (a :: es) => hasV fns cs ss n g a && match isB a with
      | some true => hasV fns cs ss n g (.And es)
      | some false => true
      | none => false
    | .Or (a :: es) => hasV fns cs ss n g a && match isB a with
      | some true => true
      | some false => hasV fns cs ss n g (.Or es)
      | none => false
    | .ADT c _ es => noInvCtor cs ss c && es.all (hasV fns cs ss n g)
    | .ADTSelector a f => hasV fns cs ss n g a && match ceval fns cs n g a with
      | .adt c h => match lookup_ctor cs c with
        | .Ok (.Constructor _ _ fields) => h.names == param_ids fields && h.names.contains f
        | _ => false
      | _ => false
    | .IsConstructor a _ => hasV fns cs ss n g a && match ceval fns cs n g a with
      | .adt _ _ => true
      | _ => false
    | .Tuple es => es.all (hasV fns cs ss n g)
    | .TupleSelect a i => hasV fns cs ss n g a && match ceval fns cs n g a with
      | .tup h => decide (1 ≤ i ∧ i ≤ h.names.length)
      | _ => false
    | .FunctionInvocation f _ es => match lookup_fun fns f with
      | .Ok (.FunDef _ _ params _ _ body) => params.length == es.length && es.all (hasV fns cs ss n g) &&
          hasV fns cs ss n ((argsBy (ceval fns cs n g) params es).over .nil) body
      | _ => false
    | .Application h es => hasV fns cs ss n g h && match ceval fns cs n g h with
      | .clo ps b g' => (param_ids ps).length == es.length && es.all (hasV fns cs ss n g) &&
          hasV fns cs ss n ((argsBy (ceval fns cs n g) (param_ids ps) es).over g') b
      | _ => false
    | e => match binOp e with
      | some (op, a, b) => hasV fns cs ss n g a && hasV fns cs ss n g b &&
        match ceval fns cs n g a, ceval fns cs n g b with
        | .lit v, .lit w =>
          ((litE v).bind fun a' => (litE w).bind fun b' => geval 3 (op a' b')).isSome
        | _, _ => false
      | none => ((msubst g.lits 100 e).bind (geval 100)).isSome

/-- Whether `e` has no value, as found `n` deep, where `g` gives what is known of the values of its
variables. What isn't decided by what is known is read half as deep. -/
def neverV (fns : List FunDef) (cs : List Constructor) : Nat → CEnv → Expr → Bool
  | 0, _, _ => false
  | n + 1, g, e =>
    let isB (e : Expr) : Option Bool := match ceval fns cs n g e with
      | .lit (.BoolV b) => some b
      | _ => none
    match e with
    | .Error => true
    | .Let x v b => neverV fns cs n g v ||
        neverV fns cs n ((CEnv.cons x (ceval fns cs n g v) .nil).over g) b
    | .Assume p b => neverV fns cs n g p || isB p == some false || neverV fns cs n g b
    | .PropAssume _ b => neverV fns cs n g b
    | .IfExpr p a b => neverV fns cs n g p || match isB p with
      | some true => neverV fns cs n g a
      | some false => neverV fns cs n g b
      | none => neverV fns cs (n / 2) g a && neverV fns cs (n / 2) g b
    | .Not a => neverV fns cs n g a
    | .Implies a b => neverV fns cs n g a || isB a == some true && neverV fns cs n g b
    | .And (a :: es) => neverV fns cs n g a || isB a == some true && neverV fns cs n g (.And es)
    | .Or (a :: es) => neverV fns cs n g a || isB a == some false && neverV fns cs n g (.Or es)
    | .ADT _ _ es | .Tuple es => es.any (neverV fns cs n g)
    | .ADTSelector a _ | .IsConstructor a _ | .TupleSelect a _ => neverV fns cs n g a
    | .FunctionInvocation f _ es => es.any (neverV fns cs n g) || match lookup_fun fns f with
      | .Ok (.FunDef _ _ params _ _ body) =>
        let a := argsBy (ceval fns cs n g) params es
        params.length == es.length && neverV fns cs (if a.known then n else n / 2) (a.over .nil) body
      | _ => false
    | .Application h es => neverV fns cs n g h || es.any (neverV fns cs n g) ||
      match ceval fns cs n g h with
      | .clo ps b g' =>
        let a := argsBy (ceval fns cs n g) (param_ids ps) es
        (param_ids ps).length == es.length && neverV fns cs (if a.known then n else n / 2) (a.over g') b
      | _ => false
    | e => match binOp e with
      | some (_, a, b) => neverV fns cs n g a || neverV fns cs n g b
      | none => false
termination_by n => n
decreasing_by all_goals first | omega | (split <;> omega)

/-- The assignment that says nothing of quantifiers and assumed propositions. -/
def noAsm : Asm where
  fa _ _ _ := none
  as _ _ := none

theorem noAsm_le (A : Asm) : noAsm.Le A := by
  constructor <;> intros <;> contradiction

/-- `e` has the value `v` with enough fuel, whatever the truth of propositions. -/
def Runs (O : Oracle) (P : Program) (env : Env) (e : Expr) (v : Value) : Prop :=
  ∃ m, ∀ n, m ≤ n → fevalA noAsm noGraph O P n env e = .Ok v

section
variable {O : Oracle} {P : Program}

theorem runs_of (hO : O.Sound) {env : Env} {e : Expr} {v : Value} {m : Int}
    (h : fevalA noAsm noGraph O P m env e = .Ok v) : Runs O P env e v :=
  ⟨m, fun _ hn => (Inox.FMono.feval_mono_all hO hn e env).ok h⟩

theorem Runs.feval (hO : O.Sound) {env : Env} {e : Expr} {v : Value} (h : Runs O P env e v) (A : Asm) :
    ∃ m, ∀ n, m ≤ n → fevalA A noGraph O P n env e = .Ok v :=
  h.imp fun _ h n hn => (Inox.FMono.feval_mono_allA hO (noAsm_le A) (Int.le_refl n) e env).ok (h n hn)

/-- `ceval` represents the values of `Runs`. -/
theorem Runs.rep (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {tys : List TypeBinding} {vars : List Binding} {e : Expr}
    {v : Value} (h : Runs O P (.Env tys vars) e v) {g : CEnv} (hg : RepE g vars) (n : Nat) :
    Rep (ceval fns cs n g e) v := by
  obtain ⟨m, hm⟩ := h.feval hO (asmC noGraph O P)
  exact ceval_sound hO hP n g e m tys vars v hg (hm m (Int.le_refl m))

theorem repE_names {vars : List Binding} {x : Id} : ∀ {g : CEnv}, RepE g vars → x ∈ g.names →
    ∃ v, lookup_var vars x = .Ok v
  | .nil, _, h => by simp [CEnv.names] at h
  | .cons y c g, hg, h => by
    simp only [RepE] at hg
    simp only [CEnv.names, List.mem_cons] at h
    rcases h with rfl | h
    · exact hg.1.imp fun _ h => h.1
    · exact repE_names hg.2 h

theorem runs_list {env : Env} : ∀ {es : List Expr}, (∀ e ∈ es, ∃ v, Runs O P env e v) →
    ∃ vs, ∃ m, ∀ n, m ≤ n → feval_listA noAsm noGraph O P n env es = .Ok vs
  | [], _ => ⟨[], 0, fun n _ => by rw [feval_listA]⟩
  | e :: es, h => by
    obtain ⟨v, m, hv⟩ := h e List.mem_cons_self
    obtain ⟨vs, k, hvs⟩ := runs_list fun e he => h e (List.mem_cons_of_mem _ he)
    exact ⟨v :: vs, max m k, fun n hn => by rw [feval_listA, hv n (by omega), hvs n (by omega)]⟩

theorem argsBy_runs {f : Expr → CVal} {fuel : Int} {env : Env} {A : Asm}
    (hf : ∀ e v, fevalA A noGraph O P fuel env e = .Ok v → Rep (f e) v) :
    ∀ (xs : List Id) (es : List Expr) {vs : List Value}, xs.length = es.length →
      feval_listA A noGraph O P fuel env es = .Ok vs →
        (argsBy f xs es).names = xs ∧ RepF (argsBy f xs es) vs
  | [], [], vs, _, h => by
    rw [feval_listA] at h; cases h
    simp [argsBy, CEnv.names, RepF]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | x :: xs, e :: es, vs, hl, h => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        cases h
        obtain ⟨hn, hr⟩ := argsBy_runs hf xs es (by simpa using hl) hws
        simp only [argsBy, CEnv.names, RepF, hn]
        exact ⟨trivial, hf e v hv, hr⟩
      · cases h
      · cases h
    · cases h
    · cases h

theorem repF_selects {x : Id} : ∀ {g : CEnv} {vs : List Value} {fields : List Param},
    RepF g vs → g.names = param_ids fields → x ∈ g.names → ∃ v, select_field fields vs x = .Ok v
  | .nil, _, _, _, _, h => by simp [CEnv.names] at h
  | .cons _ _ _, [], _, hg, _, _ => by simp [RepF] at hg
  | .cons _ _ _, _ :: _, [], _, hn, _ => by simp [CEnv.names, param_ids] at hn
  | .cons y d g, w :: vs, .Param f T :: fields, hg, hn, h => by
    simp only [RepF] at hg
    simp only [CEnv.names, param_ids, List.cons.injEq] at hn
    obtain ⟨rfl, hn⟩ := hn
    simp only [select_field]
    by_cases hx : y = x
    · exact ⟨w, by simp [hx]⟩
    · simp only [hx, dite_false]
      refine repF_selects hg.2 hn ?_
      simpa [CEnv.names, Ne.symm hx] using h

theorem repF_nth : ∀ {g : CEnv} {vs : List Value} {i : Int}, RepF g vs → 1 ≤ i → i ≤ g.names.length →
    ∃ v, nth vs i = .Ok v
  | .nil, _, _, _, h, h' => by simp [CEnv.names] at h'; omega
  | .cons _ _ _, [], _, hg, _, _ => by simp [RepF] at hg
  | .cons y d g, w :: vs, i, hg, h, h' => by
    simp only [RepF] at hg
    rw [nth]
    split
    · exact ⟨w, rfl⟩
    · exact repF_nth hg.2 (by omega) (by simp [CEnv.names] at h'; omega)

theorem binOp_runs {e a b : Expr} {op : Expr → Expr → Expr} (h : binOp e = some (op, a, b)) :
    e = op a b ∧ ∀ (A : Asm) (a' b' : Expr) (fuel : Int) (env env' : Env),
      fevalA A noGraph O P fuel env a = fevalA A noGraph O P fuel env' a' →
      fevalA A noGraph O P fuel env b = fevalA A noGraph O P fuel env' b' →
        fevalA A noGraph O P fuel env (op a b) = fevalA A noGraph O P fuel env' (op a' b') := by
  unfold binOp at h
  split at h
  all_goals first
    | cases h; done
    | (cases h; exact ⟨rfl, fun A a' b' fuel env env' h1 h2 => by simp only [fevalA, h1, h2]⟩)

theorem litE_runs {A : Asm} {v : Value} {e : Expr} (h : litE v = some e) (fuel : Int) (env : Env) :
    fevalA A noGraph O P fuel env e = .Ok v := by
  cases v <;> simp only [litE, Option.some.injEq, reduceCtorEq] at h
  case RealV n d => split at h <;> cases h; next h => rw [fevalA]; exact real_lit h
  case FPV n d => split at h <;> cases h; next h => rw [fevalA, h]
  all_goals subst h; simp [fevalA]

theorem construct_runs {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {c : Id} (h : noInvCtor cs ss c = true) {tps : List Ty}
    (fuel : Int) (env : Env) (vs : List Value) : fconstructA noAsm noGraph O P fuel env c tps vs =
      .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) := by
  subst hP
  unfold noInvCtor at h
  split at h
  · next hc =>
    split at h
    · next hs => simp [fconstructA, hc, hs]
    · cases h
  · cases h

theorem msubst_list_runs {A : Asm} {f : Expr → Option Expr} {fuel : Int} {env env' : Env}
    (hf : ∀ e e', f e = some e' →
      fevalA A noGraph O P fuel env' e = fevalA A noGraph O P fuel env e') :
    ∀ (es es' : List Expr), es.mapM f = some es' →
      feval_andA A noGraph O P fuel env' es = feval_andA A noGraph O P fuel env es' ∧
      feval_orA A noGraph O P fuel env' es = feval_orA A noGraph O P fuel env es'
  | [], es', h => by
    simp only [List.mapM_nil] at h; cases h; simp only [feval_andA, feval_orA, and_self]
  | e :: es, es', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have ih := msubst_list_runs hf es as has
    simp only [feval_andA, feval_orA, feval_boolA, hf _ _ ha, ih.1, ih.2, and_self]

/-- `Closures.msubst_eval` with any assignment. -/
theorem msubst_runs {A : Asm} {σ : List (Id × Expr)} {fuel : Int} {env env' : Env}
    (hvar : ∀ y w, σ.lookup y = some w →
      fevalA A noGraph O P fuel env' (.Variable y) = fevalA A noGraph O P fuel env w) :
    ∀ n e e', msubst σ n e = some e' →
      fevalA A noGraph O P fuel env' e = fevalA A noGraph O P fuel env e'
  | 0, _, _, h => by simp [msubst] at h
  | n + 1, e, e', h => by
    have ih := msubst_runs hvar n
    unfold msubst at h
    split at h
    · next y => exact hvar y e' h
    all_goals first
      | (cases h; simp only [fevalA])
      | (obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
         simp only [fevalA, feval_boolA, ih _ _ ha])
      | (split at h
         · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
         · cases h)
      | (split at h
         · next c' a' b' hc ha hb =>
           cases h; simp only [fevalA, feval_boolA, ih _ _ hc, ih _ _ ha, ih _ _ hb]
         · cases h)
      | cases h
      | (obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
         simp only [fevalA]
         first
           | exact (msubst_list_runs ih _ _ hes).1
           | exact (msubst_list_runs ih _ _ hes).2)

/-- A term of `hasV` has a value with enough fuel. -/
theorem hasV_sound (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) (n : Nat) (g : CEnv) (e : Expr) :
    ∀ (tys : List TypeBinding) (vars : List Binding), RepE g vars →
      hasV fns cs ss n g e = true → ∃ v, Runs O P (.Env tys vars) e v := by
  induction n generalizing g e with
  | zero => intro _ _ _ h; simp [hasV] at h
  | succ n ih =>
  intro tys vars hg h
  have ihe : ∀ e, hasV fns cs ss n g e = true → ∃ v, Runs O P (.Env tys vars) e v :=
    fun e => ih g e tys vars hg
  have ihl : ∀ es : List Expr, es.all (hasV fns cs ss n g) = true →
      ∃ vs, ∃ m, ∀ n, m ≤ n → feval_listA noAsm noGraph O P n (.Env tys vars) es = .Ok vs :=
    fun es h => runs_list fun e he => ihe e (List.all_eq_true.mp h e he)
  -- the Boolean operands
  have ihb : ∀ {e b}, hasV fns cs ss n g e = true → ceval fns cs n g e = .lit (.BoolV b) →
      ∃ m, ∀ k, m ≤ k → feval_boolA noAsm noGraph O P k (.Env tys vars) e = .Ok b := by
    intro e b h hc
    obtain ⟨v, hv⟩ := ihe e h
    have hr := hv.rep hO hP hg n
    rw [hc] at hr
    simp only [Rep] at hr
    subst hr
    exact hv.imp fun m hm k hk => by rw [feval_boolA, hm k hk]
  have isB : ∀ {e b}, (match ceval fns cs n g e with
      | .lit (.BoolV b) => some b
      | _ => none) = some b → ceval fns cs n g e = .lit (.BoolV b) := by
    intro e b h
    split at h
    · next hc => rw [hc]; cases h; rfl
    · cases h
  have hra : ∀ k e v, fevalA noAsm noGraph O P k (.Env tys vars) e = .Ok v →
      Rep (ceval fns cs n g e) v := fun k e v h => (runs_of hO h).rep hO hP hg n
  unfold hasV at h
  dsimp only at h
  split at h
  · next x =>
    obtain ⟨v, hv⟩ := repE_names hg (by simpa using h)
    exact ⟨v, 0, fun n _ => by simp only [fevalA, env_vars, hv]⟩
  · exact ⟨_, 0, fun n _ => by rw [fevalA]⟩
  · next x a b =>
    rw [Bool.and_eq_true] at h
    obtain ⟨w, hw⟩ := ihe a h.1
    obtain ⟨bs, hb, hr⟩ := repE_over (a := .cons x (ceval fns cs n g a) .nil) (vs := [w])
      (by simp only [RepF]; exact ⟨hw.rep hO hP hg n, trivial⟩) hg
    simp only [CEnv.names, bind_all, Result.Ok.injEq] at hb
    subst hb
    obtain ⟨v, m, hv⟩ := ih _ b tys _ hr h.2
    obtain ⟨k, hk⟩ := hw
    exact ⟨v, max m k, fun n hn => by
      rw [fevalA, hk n (by omega)]
      simpa only [append_env, env_bind] using hv n (by omega)⟩
  · next p b =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨m, hm⟩ := ihb h.1.1 (isB h.1.2)
    obtain ⟨v, k, hk⟩ := ihe b h.2
    exact ⟨v, max m k, fun n hn => by
      rw [fevalA, hm n (by omega)]; simpa using hk n (by omega)⟩
  · next p a b =>
    rw [Bool.and_eq_true] at h
    obtain ⟨hp, h⟩ := h
    split at h
    · next hb =>
      obtain ⟨m, hm⟩ := ihb hp (isB hb)
      obtain ⟨v, k, hk⟩ := ihe a h
      exact ⟨v, max m k, fun n hn => by
        rw [fevalA, hm n (by omega)]; simpa using hk n (by omega)⟩
    · next hb =>
      obtain ⟨m, hm⟩ := ihb hp (isB hb)
      obtain ⟨v, k, hk⟩ := ihe b h
      exact ⟨v, max m k, fun n hn => by
        rw [fevalA, hm n (by omega)]; simpa using hk n (by omega)⟩
    · cases h
  · next a =>
    rw [Bool.and_eq_true] at h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h.2
    obtain ⟨m, hm⟩ := ihb h.1 (isB hb)
    exact ⟨_, m, fun n hn => by rw [fevalA, hm n hn]⟩
  · next a b =>
    rw [Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    split at h
    · next hb =>
      rw [Bool.and_eq_true] at h
      obtain ⟨m, hm⟩ := ihb ha (isB hb)
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h.2
      obtain ⟨k, hk⟩ := ihb h.1 (isB hc)
      exact ⟨.BoolV c, max m k, fun n hn => by
        rw [fevalA, hm n (by omega)]; simp [hk n (by omega : k ≤ n)]⟩
    · next hb =>
      obtain ⟨m, hm⟩ := ihb ha (isB hb)
      exact ⟨.BoolV true, m, fun n hn => by rw [fevalA, hm n hn]; simp⟩
    · cases h
  · exact ⟨.BoolV true, 0, fun n _ => by rw [fevalA, feval_andA]⟩
  · exact ⟨.BoolV false, 0, fun n _ => by rw [fevalA, feval_orA]⟩
  · next a es =>
    rw [Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    split at h
    · next hb =>
      obtain ⟨m, hm⟩ := ihb ha (isB hb)
      obtain ⟨v, k, hk⟩ := ihe _ h
      exact ⟨v, max m k, fun n hn => by
        have := hk n (by omega)
        rw [fevalA] at this
        rw [fevalA, feval_andA, hm n (by omega)]; simpa using this⟩
    · next hb =>
      obtain ⟨m, hm⟩ := ihb ha (isB hb)
      exact ⟨.BoolV false, m, fun n hn => by rw [fevalA, feval_andA, hm n hn]; simp⟩
    · cases h
  · next a es =>
    rw [Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    split at h
    · next hb =>
      obtain ⟨m, hm⟩ := ihb ha (isB hb)
      exact ⟨.BoolV true, m, fun n hn => by rw [fevalA, feval_orA, hm n hn]; simp⟩
    · next hb =>
      obtain ⟨m, hm⟩ := ihb ha (isB hb)
      obtain ⟨v, k, hk⟩ := ihe _ h
      exact ⟨v, max m k, fun n hn => by
        have := hk n (by omega)
        rw [fevalA] at this
        rw [fevalA, feval_orA, hm n (by omega)]; simpa using this⟩
    · cases h
  · next c tps es =>
    rw [Bool.and_eq_true] at h
    obtain ⟨vs, m, hm⟩ := ihl es h.2
    exact ⟨_, m, fun n hn => by
      rw [fevalA, hm n hn]; exact construct_runs hP h.1 n _ vs⟩
  · next a f =>
    rw [Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    obtain ⟨w, hw⟩ := ihe a ha
    have hr := hw.rep hO hP hg n
    split at h
    · next c h' hc =>
      split at h
      · next fields hk =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        rw [hc] at hr
        simp only [Rep] at hr
        obtain ⟨tps, vs, rfl, hr⟩ := hr
        obtain ⟨v, hv⟩ := repF_selects hr h.1 h.2
        obtain ⟨m, hm⟩ := hw
        exact ⟨v, m, fun n hn => by
          rw [fevalA, hm n hn, hP]; simp only [hk, hv]⟩
      · cases h
    · cases h
  · next a c =>
    rw [Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    obtain ⟨w, hw⟩ := ihe a ha
    have hr := hw.rep hO hP hg n
    split at h
    · next c h' hc =>
      rw [hc] at hr
      simp only [Rep] at hr
      obtain ⟨tps, vs, rfl, hr⟩ := hr
      exact ⟨_, hw.imp fun m hm n hn => by rw [fevalA, hm n hn]⟩
    · cases h
  · next es =>
    obtain ⟨vs, m, hm⟩ := ihl es h
    exact ⟨_, m, fun n hn => by rw [fevalA, hm n hn]⟩
  · next a i =>
    rw [Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    obtain ⟨w, hw⟩ := ihe a ha
    have hr := hw.rep hO hP hg n
    split at h
    · next h' hc =>
      rw [hc] at hr
      simp only [Rep] at hr
      obtain ⟨vs, rfl, hr⟩ := hr
      have h := of_decide_eq_true h
      obtain ⟨v, hv⟩ := repF_nth hr h.1 h.2
      exact ⟨v, hw.imp fun m hm n hn => by rw [fevalA, hm n hn]; exact hv⟩
    · cases h
  · next f tps es =>
    split at h
    · next params _ _ body hf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hl, he⟩, hb⟩ := h
      obtain ⟨vs, m, hm⟩ := ihl es he
      obtain ⟨hn, hr⟩ := argsBy_runs (hra m) params es hl (hm m (Int.le_refl m))
      obtain ⟨bs, hbs, hr⟩ := repE_over (g := .nil) (vars := []) hr (by simp [RepE])
      rw [hn] at hbs
      obtain ⟨v, k, hk⟩ := ih _ body (bind_types _ tps tys) _ hr hb
      refine ⟨v, max m (max k 0 + 1), fun n hn => ?_⟩
      have := hk (n - 1) (by omega)
      rw [append_env_empty] at this
      rw [fevalA, hm n (by omega)]
      dsimp only
      rw [fcallA, dite_eq_right (by omega)]
      rw [hP]
      simp only [hf, hbs]
      rw [← hP]
      exact this
    · cases h
  · next f es =>
    rw [Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    obtain ⟨w, hw⟩ := ihe f ha
    have hr0 := hw.rep hO hP hg n
    split at h
    · next ps b g' hf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hl, he⟩, hb⟩ := h
      rw [hf] at hr0
      simp only [Rep] at hr0
      obtain ⟨tys', vars', rfl, hr0⟩ := hr0
      obtain ⟨vs, m, hm⟩ := ihl es he
      obtain ⟨hn, hr⟩ := argsBy_runs (hra m) _ es hl (hm m (Int.le_refl m))
      obtain ⟨bs, hbs, hr⟩ := repE_over hr hr0
      rw [hn] at hbs
      obtain ⟨v, k, hk⟩ := ih _ b tys' _ hr hb
      obtain ⟨j, hj⟩ := hw
      refine ⟨v, max j (max m (max k 0 + 1)), fun n hn => ?_⟩
      rw [fevalA, hj n (by omega)]
      simp only [hm n (by omega : m ≤ n)]
      rw [fapplyA_closure, dite_eq_right (by omega)]
      simp only [hbs]
      exact hk (n - 1) (by omega)
    · cases h
  · split at h
    · next op a b hop =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨ha, hb⟩, h⟩ := h
      split at h
      · next x y hx hy =>
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨a', ha', hu⟩ := Option.bind_eq_some_iff.mp hu
        obtain ⟨b', hb', hw⟩ := Option.bind_eq_some_iff.mp hu
        obtain ⟨va, hva⟩ := ihe a ha
        obtain ⟨vb, hvb⟩ := ihe b hb
        have h1 := hva.rep hO hP hg n
        have h2 := hvb.rep hO hP hg n
        rw [hx] at h1
        rw [hy] at h2
        simp only [Rep] at h1 h2
        subst h1 h2
        obtain ⟨m, hm⟩ := hva
        obtain ⟨k, hk⟩ := hvb
        obtain ⟨rfl, hev⟩ := binOp_runs (O := O) (P := P) hop
        exact ⟨u, max m k, fun n hn => by
          rw [hev noAsm a' b' n _ (.Env [] []) ((hm n (by omega)).trans (litE_runs ha' _ _).symm)
            ((hk n (by omega)).trans (litE_runs hb' _ _).symm)]
          exact geval_eval hO 3 _ hw⟩
      · cases h
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨e', he', hu⟩ := Option.bind_eq_some_iff.mp hu
      refine ⟨u, 0, fun k _ => ?_⟩
      rw [msubst_runs (env := .Env tys vars) (fun y w hy => ?_) 100 _ e' he']
      · exact geval_eval hO _ _ hu
      · obtain ⟨z, hz, hl⟩ := lits_lookup hg hy
        rw [litE_runs hl]
        simp [fevalA, env_vars, hz]

theorem list_none {fuel : Int} {env : Env} : ∀ {es : List Expr} {vs : List Value},
    feval_list noGraph O P fuel env es = .Ok vs → ∀ e ∈ es, ∃ v, feval noGraph O P fuel env e = .Ok v
  | [], _, _, _, h => by cases h
  | a :: es, vs, h, e, he => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨v, hv⟩
        · exact list_none hws e he
      · cases h
      · cases h
    · cases h
    · cases h

/-- A term of `neverV` has no value with any fuel. -/
theorem neverV_sound (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) (n : Nat) (g : CEnv) (e : Expr) :
    ∀ (fuel : Int) (tys : List TypeBinding) (vars : List Binding) (v : Value), RepE g vars →
      neverV fns cs n g e = true → feval noGraph O P fuel (.Env tys vars) e ≠ .Ok v := by
  induction n using Nat.strongRecOn generalizing g e with
  | _ n ih =>
  intro fuel tys vars v hg h hv
  cases n with
  | zero => simp [neverV] at h
  | succ n =>
  have ihe : ∀ {k e v}, k ≤ n → neverV fns cs k g e = true →
      feval noGraph O P fuel (.Env tys vars) e = .Ok v → False :=
    fun {k e v} hk h hv => ih k (by omega) g e fuel tys vars v hg h hv
  have ihb : ∀ {e b}, neverV fns cs n g e = true →
      feval_bool noGraph O P fuel (.Env tys vars) e = .Ok b → False := by
    intro e b h hb
    rw [feval_boolA] at hb
    split at hb
    · next hv => exact ihe (Nat.le_refl n) h hv
    · cases hb
    · cases hb
  have ihl : ∀ {es vs}, es.any (neverV fns cs n g) = true →
      feval_list noGraph O P fuel (.Env tys vars) es = .Ok vs → False := by
    intro es vs h hvs
    obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
    obtain ⟨v, hv⟩ := list_none hvs e he
    exact ihe (Nat.le_refl n) h hv
  have hrep : ∀ e v, feval noGraph O P fuel (.Env tys vars) e = .Ok v → Rep (ceval fns cs n g e) v :=
    fun e v => ceval_sound hO hP n g e fuel tys vars v hg
  have isB : ∀ {e b c}, (match ceval fns cs n g e with
      | .lit (.BoolV b) => some b
      | _ => none) = some b → feval_bool noGraph O P fuel (.Env tys vars) e = .Ok c → c = b := by
    intro e b c h hb
    split at h
    · next hc =>
      cases h
      have := bool_rep hb (hrep e)
      rw [hc] at this
      simpa [Rep] using this
    · cases h
  unfold neverV at h
  dsimp only at h
  split at h
  · rw [fevalA] at hv; cases hv
  · next x a b =>
    rw [fevalA] at hv
    split at hv
    · next w hw =>
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact ihe (Nat.le_refl n) h hw
      · obtain ⟨bs, hb, hr⟩ := repE_over (a := .cons x (ceval fns cs n g a) .nil) (vs := [w])
          (by simp only [RepF]; exact ⟨hrep _ _ hw, trivial⟩) hg
        simp only [CEnv.names, bind_all, Result.Ok.injEq] at hb
        subst hb
        exact ih n (by omega) _ b fuel tys _ v hr h (by simpa only [append_env, env_bind] using hv)
    · cases hv
    · cases hv
  · next p b =>
    rw [fevalA] at hv
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    split at hv
    · next c hc =>
      split at hv
      · next ht =>
        rcases h with (h | h) | h
        · exact ihb h hc
        · have := isB h hc; rw [ht] at this; cases this
        · exact ihe (Nat.le_refl n) h hv
      · cases hv
    · cases hv
    · cases hv
  · next p b => exact ihe (Nat.le_refl n) h (Inox.FMono.feval_propAssume_body hv)
  · next p a b =>
    rw [fevalA] at hv
    split at hv
    · next c hc =>
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact ihb h hc
      split at h
      · next hb => cases isB hb hc; exact ihe (Nat.le_refl n) h (by simpa using hv)
      · next hb => cases isB hb hc; exact ihe (Nat.le_refl n) h (by simpa using hv)
      · rw [Bool.and_eq_true] at h
        split at hv
        · exact ihe (Nat.div_le_self _ _) h.1 hv
        · exact ihe (Nat.div_le_self _ _) h.2 hv
    · cases hv
    · cases hv
  · next a =>
    rw [fevalA] at hv
    split at hv
    · next c hc => exact ihb h hc
    · cases hv
    · cases hv
  · next a b =>
    rw [fevalA] at hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    split at hv
    · next c hc =>
      rcases h with h | ⟨hb, h⟩
      · exact ihb h hc
      cases isB hb hc
      simp only [dite_true] at hv
      split at hv
      · next hd => exact ihb h hd
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · next a es =>
    rw [fevalA, feval_andA] at hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    split at hv
    · next c hc =>
      rcases h with h | ⟨hb, h⟩
      · exact ihb h hc
      cases isB hb hc
      simp only [dite_true] at hv
      exact ihe (Nat.le_refl n) (v := v) h (by rw [fevalA]; exact hv)
    · cases hv
    · cases hv
  · next a es =>
    rw [fevalA, feval_orA] at hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    split at hv
    · next c hc =>
      rcases h with h | ⟨hb, h⟩
      · exact ihb h hc
      cases isB hb hc
      simp only [Bool.false_eq_true, dite_false] at hv
      exact ihe (Nat.le_refl n) (v := v) h (by rw [fevalA]; exact hv)
    · cases hv
    · cases hv
  · next c tps es =>
    rw [fevalA] at hv
    split at hv
    · next vs hvs => exact ihl h hvs
    · cases hv
    · cases hv
  · next es =>
    rw [fevalA] at hv
    split at hv
    · next vs hvs => exact ihl h hvs
    · cases hv
    · cases hv
  · rw [fevalA] at hv
    split at hv
    · next w hw => exact ihe (Nat.le_refl n) h hw
    · cases hv
    · cases hv
  · rw [fevalA] at hv
    split at hv
    · next w hw => exact ihe (Nat.le_refl n) h hw
    · cases hv
    · cases hv
  · rw [fevalA] at hv
    split at hv
    · next w hw => exact ihe (Nat.le_refl n) h hw
    · cases hv
    · cases hv
  · next f tps es =>
    rw [fevalA] at hv
    split at hv
    · next vs hvs =>
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact ihl h hvs
      split at h
      · next params _ _ body hf =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [fcallA] at hv
        split at hv
        · cases hv
        · rw [hP] at hv
          simp only [hf] at hv
          rw [← hP] at hv
          split at hv
          · next bs hb =>
            obtain ⟨hn, hr⟩ := argsBy_sound hrep params es h.1 hvs
            obtain ⟨bs', hb', hr⟩ := repE_over (g := .nil) (vars := []) hr (by simp [RepE])
            rw [hn, hb] at hb'
            cases hb'
            exact ih _ (by split <;> omega) _ body _ _ bs v
              (by simpa only [append_env_empty] using hr) h.2 hv
          · cases hv
          · cases hv
      · cases h
    · cases hv
    · cases hv
  · next f es =>
    rw [fevalA] at hv
    split at hv
    · next w hw =>
      split at hv
      · next vs hvs =>
        rcases Bool.or_eq_true _ _ ▸ h with h | h
        · rcases Bool.or_eq_true _ _ ▸ h with h | h
          · exact ihe (Nat.le_refl n) h hw
          · exact ihl h hvs
        split at h
        · next ps b g' hf =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          have hr0 := hrep _ _ hw
          rw [hf] at hr0
          simp only [Rep] at hr0
          obtain ⟨tys', vars', rfl, hr0⟩ := hr0
          rw [fapplyA_closure] at hv
          split at hv
          · cases hv
          · split at hv
            · next bs hb =>
              obtain ⟨hn, hr⟩ := argsBy_sound hrep _ es h.1 hvs
              obtain ⟨bs', hb', hr⟩ := repE_over hr hr0
              rw [hn, hb] at hb'
              cases hb'
              exact ih _ (by split <;> omega) _ b _ tys' _ v hr h.2 hv
            · cases hv
            · cases hv
        · cases h
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · split at h
    · next op a b hop =>
      obtain ⟨⟨va, ha⟩, vb, hb⟩ := binOp_strict hop hv
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact ihe (Nat.le_refl n) h ha
      · exact ihe (Nat.le_refl n) h hb
    · cases h

end

end Inox.ClosedEval
