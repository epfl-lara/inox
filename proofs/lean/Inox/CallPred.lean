/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Typing

/-!
# Predicates that call functions defined alike in two programs

The predicate of a refinement may call functions of the program, as in `{ x: BigInt | pre(x) }`.
Its truth then depends on the program. `CallExpr F X p` says that `p` reads only the variables
`X`, asks no question as it evaluates, and calls only the functions of `F`, without type
arguments. Where two programs define each function of `F` with the same parameters and body
(`Same F Ps P`), such a predicate evaluates alike in both, at each fuel, values, failures and
running out of fuel alike (`eval_same`). It asks no question in either (`eval_with_call`), so
its truth is well-founded (`holds_call_wf`), and the same in both (`holds_same`).
-/

namespace Inox.CallPred

open Inox.Semantics Inox.Typing

/-- The functions that predicates may call: their parameters and their bodies. -/
abbrev Calls := Id → Option (List Id × Expr)

/-- The expressions on the variables `X` that evaluate without asking questions and that call
only the functions of `F`, which have no type parameters. An equality has a side of
`scalarOut`, so that it compares no values that the equalities of programs may define. -/
inductive CallExpr (F : Calls) (X : List Id) : Expr → Prop where
  | var {x : Id} (h : x ∈ X) : CallExpr F X (.Variable x)
  | int (n : Int) : CallExpr F X (.IntegerLiteral n)
  | bool (b : Bool) : CallExpr F X (.BooleanLiteral b)
  | plus {a b : Expr} : CallExpr F X a → CallExpr F X b → CallExpr F X (.Plus a b)
  | minus {a b : Expr} : CallExpr F X a → CallExpr F X b → CallExpr F X (.Minus a b)
  | times {a b : Expr} : CallExpr F X a → CallExpr F X b → CallExpr F X (.Times a b)
  | uminus {a : Expr} : CallExpr F X a → CallExpr F X (.UMinus a)
  | lt {a b : Expr} : CallExpr F X a → CallExpr F X b → CallExpr F X (.LessThan a b)
  | gt {a b : Expr} : CallExpr F X a → CallExpr F X b → CallExpr F X (.GreaterThan a b)
  | le {a b : Expr} : CallExpr F X a → CallExpr F X b → CallExpr F X (.LessEquals a b)
  | ge {a b : Expr} : CallExpr F X a → CallExpr F X b → CallExpr F X (.GreaterEquals a b)
  | not {a : Expr} : CallExpr F X a → CallExpr F X (.Not a)
  | implies {a b : Expr} : CallExpr F X a → CallExpr F X b → CallExpr F X (.Implies a b)
  | eq {a b : Expr} : CallExpr F X a → CallExpr F X b →
      scalarOut a = true ∨ scalarOut b = true → CallExpr F X (.Equals a b)
  | assume {a b : Expr} : CallExpr F X a → CallExpr F X b → CallExpr F X (.Assume a b)
  | ite {c a b : Expr} : CallExpr F X c → CallExpr F X a → CallExpr F X b →
      CallExpr F X (.IfExpr c a b)
  | call {f : Id} {ps : List Id} {body : Expr} {es : List Expr} (hf : F f = some (ps, body))
      (ha : ∀ e ∈ es, CallExpr F X e) : CallExpr F X (.FunctionInvocation f [] es)
  | and {es : List Expr} (ha : ∀ e ∈ es, CallExpr F X e) : CallExpr F X (.And es)
  | or {es : List Expr} (ha : ∀ e ∈ es, CallExpr F X e) : CallExpr F X (.Or es)
  | isCtor {a : Expr} {c : Id} : CallExpr F X a → CallExpr F X (.IsConstructor a c)
  | select {a : Expr} {sel : Id} : CallExpr F X a → CallExpr F X (.ADTSelector a sel)

/-- The program defines `f`, without type parameters, with the parameters `ps` and the body
`body`. -/
def DefIn (f : Id) (ps : List Id) (body : Expr) : Program → Prop
  | .Program fs _ _ _ _ _ => ∃ pts r, lookup_fun fs f = .Ok (.FunDef f [] ps pts r body)

/-- The program defines the functions of `F` as `F` gives them, with bodies of `CallExpr` on
their parameters. -/
def Defines (F : Calls) (Q : Program) : Prop :=
  ∀ f ps body, F f = some (ps, body) → CallExpr F ps body ∧ DefIn f ps body Q

/-- Both programs define the functions of `F` as `F` gives them. -/
def Same (F : Calls) (Ps P : Program) : Prop := Defines F Ps ∧ Defines F P

variable {O : Oracle} {I : Id → Option Id}

/-- The variables of `X` have the same values in both lists of bindings. -/
def AgreeOn (X : List Id) (vs vs' : List Binding) : Prop :=
  ∀ x ∈ X, lookup_var vs x = lookup_var vs' x

/-- The programs define the constructor `c` alike. -/
def CtorsAgree (Ps P : Program) (c : Id) : Prop :=
  match Ps, P with
  | .Program _ cs _ _ _ _, .Program _ cs' _ _ _ _ => lookup_ctor cs c = lookup_ctor cs' c

theorem agreeOn_bind {ps : List Id} {vs : List Value} {bs : List Binding}
    (_ : bind_all ps vs = .Ok bs) : AgreeOn ps bs bs := fun _ _ => rfl

/-- A call of a function of `F` with the same values evaluates alike in two programs that define
it alike, given that the bodies do at the fuel below. -/
theorem call_same {F : Calls} {Ps P : Program} (hF : Same F Ps P) {f : Id} {ps : List Id}
    {body : Expr} (hf : F f = some (ps, body)) {fuel : Int} (t t' : List TypeBinding)
    (vs : List Value) {tps : List Ty}
    (ih : 0 < fuel → ∀ (t t' : List TypeBinding) (bs : List Binding), bind_all ps vs = .Ok bs →
      eval O Ps true (fuel - 1) (.Env t bs) body = eval O P true (fuel - 1) (.Env t' bs) body) :
    call O Ps true fuel f tps t vs = call O P true fuel f tps t' vs := by
  obtain ⟨-, hs⟩ := hF.1 f ps body hf
  obtain ⟨-, hp⟩ := hF.2 f ps body hf
  cases Ps with
  | Program fs _ _ _ _ _ =>
  cases P with
  | Program fs' _ _ _ _ _ =>
  obtain ⟨pts, r, hl⟩ := hs
  obtain ⟨pts', r', hl'⟩ := hp
  rw [call, call]
  split
  · rfl
  · next hn =>
    simp only [hl, hl']
    cases hb : bind_all ps vs with
    | Ok bs => exact ih (by omega) _ _ bs hb
    | Stuck => rfl
    | OutOfFuel => rfl

/-- The variables that `bind_all` binds hold the values that it binds them to. -/
theorem bind_np : ∀ {ps : List Id} {vs : List Value} {bs : List Binding},
    bind_all ps vs = .Ok bs → (∀ u ∈ vs, ∀ t e, u ≠ .PropV t e) →
      ∀ x u, lookup_var bs x = .Ok u → ∀ t e, u ≠ .PropV t e
  | [], [], bs, h, _, x, u, hu => by
    simp only [bind_all] at h; cases h; simp [lookup_var] at hu
  | [], _ :: _, _, h, _, _, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _, _, _ => by simp [bind_all] at h
  | y :: ps, v :: vs, bs, h, hv, x, u, hu => by
    simp only [bind_all] at h
    split at h
    · next bs' hbs =>
      cases h
      simp only [lookup_var] at hu
      split at hu
      · cases hu; exact hv v (by simp)
      · exact bind_np hbs (fun u hu => hv u (by simp [hu])) x u hu
    · cases h
    · cases h

set_option maxHeartbeats 4000000 in
/-- A predicate of `CallExpr` asks no question as it evaluates, in a program that defines the
functions of `F` as `F` gives them. -/
theorem eval_with_call {F : Calls} {Q : Program} (hQ : Defines F Q) (qa : Question → Bool) :
    ∀ (n : Nat) (fuel : Int), fuel ≤ n → ∀ {X : List Id} {e : Expr}, CallExpr F X e →
      ∀ (env : Env), eval_with O qa Q true fuel env e = eval O Q true fuel env e := by
  intro n
  induction n with
  | zero =>
    intro fuel hfuel X e he
    induction he with
    | @and es ha iha =>
      intro env
      simp only [eval_with, eval]
      induction es with
      | nil => simp [eval_and, eval_and_with]
      | cons e rest ih =>
        rw [eval_and, eval_and_with]
        simp only [eval_bool, eval_bool_with, iha e (by simp) env,
          ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h]))]
    | @or es ha iha =>
      intro env
      simp only [eval_with, eval]
      induction es with
      | nil => simp [eval_or, eval_or_with]
      | cons e rest ih =>
        rw [eval_or, eval_or_with]
        simp only [eval_bool, eval_bool_with, iha e (by simp) env,
          ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h]))]
    | @call f ps body es hf ha iha =>
      intro env
      have hl : eval_list_with O qa Q true fuel env es = eval_list O Q true fuel env es := by
        clear hf
        induction es with
        | nil => simp [eval_list, eval_list_with]
        | cons e rest ih =>
          rw [eval_list, eval_list_with, iha e (by simp) env,
            ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h]))]
      simp only [eval_with, eval, hl]
      cases eval_list O Q true fuel env es with
      | Ok ws =>
        simp only
        rw [call_with, call]
        split
        · rfl
        · omega
      | Stuck => rfl
      | OutOfFuel => rfl
    | _ =>
      intro env
      simp only [eval_with, eval, eval_bool_with, eval_bool, *]
  | succ n ihn =>
    intro fuel hfuel X e he
    induction he with
    | @and es ha iha =>
      intro env
      simp only [eval_with, eval]
      induction es with
      | nil => simp [eval_and, eval_and_with]
      | cons e rest ih =>
        rw [eval_and, eval_and_with]
        simp only [eval_bool, eval_bool_with, iha e (by simp) env,
          ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h]))]
    | @or es ha iha =>
      intro env
      simp only [eval_with, eval]
      induction es with
      | nil => simp [eval_or, eval_or_with]
      | cons e rest ih =>
        rw [eval_or, eval_or_with]
        simp only [eval_bool, eval_bool_with, iha e (by simp) env,
          ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h]))]
    | @call f ps body es hf ha iha =>
      intro env
      have hl : eval_list_with O qa Q true fuel env es = eval_list O Q true fuel env es := by
        clear hf
        induction es with
        | nil => simp [eval_list, eval_list_with]
        | cons e rest ih =>
          rw [eval_list, eval_list_with, iha e (by simp) env,
            ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h]))]
      simp only [eval_with, eval, hl]
      cases eval_list O Q true fuel env es with
      | Ok ws =>
        simp only
        obtain ⟨hb, hd⟩ := hQ f ps body hf
        cases Q with
        | Program fs _ _ _ _ _ =>
        obtain ⟨pts, r, hl⟩ := hd
        rw [call_with, call]
        split
        · rfl
        · simp only [hl]
          cases bind_all ps ws with
          | Ok bs => exact ihn (fuel - 1) (by omega) hb _
          | Stuck => rfl
          | OutOfFuel => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | _ =>
      intro env
      simp only [eval_with, eval, eval_bool_with, eval_bool, *]

theorem and_np {Q : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {w : Value}, eval_and O Q true fuel env es = .Ok w →
      ∀ t e, w ≠ .PropV t e
  | [], w, hw, _, _ => by simp only [eval_and] at hw; cases hw; intro h; cases h
  | e :: es, w, hw, t, x => by
    rw [eval_and] at hw
    split at hw
    · split at hw
      · exact and_np hw t x
      · cases hw; intro h; cases h
    · cases hw
    · cases hw

theorem or_np {Q : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {w : Value}, eval_or O Q true fuel env es = .Ok w →
      ∀ t e, w ≠ .PropV t e
  | [], w, hw, _, _ => by simp only [eval_or] at hw; cases hw; intro h; cases h
  | e :: es, w, hw, t, x => by
    rw [eval_or] at hw
    split at hw
    · split at hw
      · cases hw; intro h; cases h
      · exact or_np hw t x
    · cases hw
    · cases hw

theorem good_bool {A : Id → Prop} (b : Bool) : Good A (.BoolV b) :=
  .other (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)

theorem and_good {A : Id → Prop} {Q : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {w : Value}, eval_and O Q true fuel env es = .Ok w → Good A w
  | [], w, hw => by simp only [eval_and] at hw; cases hw; exact good_bool _
  | e :: es, w, hw => by
    rw [eval_and] at hw
    split at hw
    · split at hw
      · exact and_good hw
      · cases hw; exact good_bool _
    · cases hw
    · cases hw

theorem or_good {A : Id → Prop} {Q : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {w : Value}, eval_or O Q true fuel env es = .Ok w → Good A w
  | [], w, hw => by simp only [eval_or] at hw; cases hw; exact good_bool _
  | e :: es, w, hw => by
    rw [eval_or] at hw
    split at hw
    · split at hw
      · cases hw; exact good_bool _
      · exact or_good hw
    · cases hw
    · cases hw

theorem select_field_mem : ∀ {fields : List Param} {vs : List Value} {sel : Id} {w : Value},
    select_field fields vs sel = .Ok w → w ∈ vs
  | [], _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, v :: vs, sel, w, h => by
    simp only [select_field] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (select_field_mem h)

/-- A field of a value of `Good A` is of `Good A`. -/
theorem select_good {A : Id → Prop} {Q : Program} {fuel : Int} {env : Env} {a : Expr} {sel : Id}
    {w : Value} (ih : ∀ v, eval O Q true fuel env a = .Ok v → Good A v)
    (hw : eval O Q true fuel env (.ADTSelector a sel) = .Ok w) : Good A w := by
  simp only [eval] at hw
  cases ha : eval O Q true fuel env a with
  | Ok v =>
    rw [ha] at hw
    cases hg : ih v ha with
    | adt _ h =>
      cases Q with
      | Program _ cs _ _ _ _ =>
      simp only at hw
      split at hw
      · next k _ =>
        cases k with
        | Constructor _ _ fields => exact h w (select_field_mem hw)
      · cases hw
      · cases hw
    | other hn _ =>
      cases v <;> first | (simp at hw; done) | exact absurd rfl (hn _ _ _)
  | Stuck => rw [ha] at hw; cases hw
  | OutOfFuel => rw [ha] at hw; cases hw

theorem bind_good {A : Id → Prop} : ∀ {ps : List Id} {vs : List Value} {bs : List Binding},
    bind_all ps vs = .Ok bs → (∀ u ∈ vs, Good A u) →
      ∀ x u, lookup_var bs x = .Ok u → Good A u
  | [], [], bs, h, _, x, u, hu => by
    simp only [bind_all] at h; cases h; simp [lookup_var] at hu
  | [], _ :: _, _, h, _, _, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _, _, _ => by simp [bind_all] at h
  | y :: ps, v :: vs, bs, h, hv, x, u, hu => by
    simp only [bind_all] at h
    split at h
    · next bs' hbs =>
      cases h
      simp only [lookup_var] at hu
      split at hu
      · cases hu; exact hv v (by simp)
      · exact bind_good hbs (fun u hu => hv u (by simp [hu])) x u hu
    · cases h
    · cases h

theorem eval_list_good {A : Id → Prop} {Q : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {ws : List Value},
      (∀ e ∈ es, ∀ w, eval O Q true fuel env e = .Ok w → Good A w) →
        eval_list O Q true fuel env es = .Ok ws → ∀ u ∈ ws, Good A u
  | [], ws, _, h => by simp only [eval_list] at h; cases h; simp
  | e :: es, ws, he, h => by
    simp only [eval_list] at h
    split at h
    · next u hu =>
      split at h
      · next us hus =>
        cases h
        intro u' hu'
        rcases List.mem_cons.1 hu' with rfl | hu'
        · exact he e (by simp) u' hu
        · exact eval_list_good (fun e h => he e (by simp [h])) hus u' hu'
      · cases h
      · cases h
    · cases h
    · cases h

set_option maxHeartbeats 4000000 in
/-- A predicate of `CallExpr` whose variables hold values of `Good A` evaluates to one. -/
theorem eval_call_good {A : Id → Prop} {F : Calls} {Q : Program} (hQ : Defines F Q) :
    ∀ (n : Nat) (fuel : Int), fuel ≤ n → ∀ {X : List Id} {e : Expr}, CallExpr F X e →
      ∀ (env : Env), (∀ x ∈ X, ∀ w, lookup_var (env_vars env) x = .Ok w → Good A w) →
        ∀ w, eval O Q true fuel env e = .Ok w → Good A w := by
  intro n
  induction n with
  | zero =>
    intro fuel hfuel X e he
    induction he with
    | var h => intro env hv w hw; simp only [eval] at hw; exact hv _ h w hw
    | @call f ps body es hf ha iha =>
      intro env hv w hw
      simp only [eval] at hw
      split at hw
      · rw [call] at hw
        split at hw
        · cases hw
        · omega
      · cases hw
      · cases hw
    | @and es _ _ =>
      intro env _ w hw
      simp only [eval] at hw
      exact and_good hw
    | @or es _ _ =>
      intro env _ w hw
      simp only [eval] at hw
      exact or_good hw
    | assume _ _ _ ihb =>
      intro env hv w hw
      simp only [eval, eval_bool] at hw
      repeat' split at hw
      all_goals (try cases hw)
      exact ihb env hv w hw
    | ite _ _ _ _ iha ihb =>
      intro env hv w hw
      simp only [eval, eval_bool] at hw
      repeat' split at hw
      all_goals (try cases hw)
      · exact iha env hv w hw
      · exact ihb env hv w hw
    | select _ iha =>
      intro env hv w hw
      exact select_good (fun v h => iha env hv v h) hw
    | _ =>
      intro env hv w hw
      simp only [eval, eval_bool, arith_plus, arith_minus, arith_times, arith_neg] at hw
      repeat' split at hw
      all_goals (try cases hw)
      all_goals (try (simp only [real] at hw; repeat' split at hw) <;> try cases hw)
      all_goals exact .other (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  | succ n ihn =>
    intro fuel hfuel X e he
    induction he with
    | var h => intro env hv w hw; simp only [eval] at hw; exact hv _ h w hw
    | @call f ps body es hf ha iha =>
      intro env hv w hw
      simp only [eval] at hw
      split at hw
      · next ws hws =>
        have hws' : ∀ u ∈ ws, Good A u := by
          clear hf hw
          induction es generalizing ws with
          | nil => simp only [eval_list] at hws; cases hws; simp
          | cons e rest ih =>
            simp only [eval_list] at hws
            split at hws
            · next u hu =>
              split at hws
              · next us hus =>
                cases hws
                intro u' hu'
                rcases List.mem_cons.1 hu' with rfl | hu'
                · exact iha e (by simp) env hv u' hu
                · exact ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h])) us hus
                    u' hu'
              · cases hws
              · cases hws
            · cases hws
            · cases hws
        obtain ⟨hb, hd⟩ := hQ f ps body hf
        cases Q with
        | Program fs _ _ _ _ _ =>
        obtain ⟨pts, r, hl⟩ := hd
        rw [call] at hw
        split at hw
        · cases hw
        · simp only [hl] at hw
          split at hw
          · next bs hbs =>
            refine ihn (fuel - 1) (by omega) hb _ (fun x _ u hu => ?_) w hw
            exact bind_good hbs hws' x u hu
          · cases hw
          · cases hw
      · cases hw
      · cases hw
    | @and es _ _ =>
      intro env _ w hw
      simp only [eval] at hw
      exact and_good hw
    | @or es _ _ =>
      intro env _ w hw
      simp only [eval] at hw
      exact or_good hw
    | assume _ _ _ ihb =>
      intro env hv w hw
      simp only [eval, eval_bool] at hw
      repeat' split at hw
      all_goals (try cases hw)
      exact ihb env hv w hw
    | ite _ _ _ _ iha ihb =>
      intro env hv w hw
      simp only [eval, eval_bool] at hw
      repeat' split at hw
      all_goals (try cases hw)
      · exact iha env hv w hw
      · exact ihb env hv w hw
    | select _ iha =>
      intro env hv w hw
      exact select_good (fun v h => iha env hv v h) hw
    | _ =>
      intro env hv w hw
      simp only [eval, eval_bool, arith_plus, arith_minus, arith_times, arith_neg] at hw
      repeat' split at hw
      all_goals (try cases hw)
      all_goals (try (simp only [real] at hw; repeat' split at hw) <;> try cases hw)
      all_goals exact .other (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)

set_option maxHeartbeats 4000000 in
/-- A predicate of `CallExpr` evaluates alike in two programs that define the functions of `F`
alike, in environments that give its variables the same values, whatever their types. -/
theorem eval_same (hO : O.Sound) {A : Id → Prop} {F : Calls} {Ps P : Program} (hF : Same F Ps P)
    (hA : ∀ c, A c → CtorsAgree Ps P c) :
    ∀ (n : Nat) (fuel : Int), fuel ≤ n → ∀ {X : List Id} {e : Expr}, CallExpr F X e →
      ∀ (t t' : List TypeBinding) (vs vs' : List Binding), AgreeOn X vs vs' →
        (∀ x ∈ X, ∀ w, lookup_var vs x = .Ok w → Good A w) →
        eval O Ps true fuel (.Env t vs) e = eval O P true fuel (.Env t' vs') e := by
  intro n
  induction n with
  | zero =>
    intro fuel hfuel X e he
    induction he with
    | var h => intro t t' vs vs' hv hg; simp only [eval, env_vars]; exact hv _ h
    | int n => intro _ _ _ _ _ _; simp [eval]
    | isCtor _ iha => intro t t' vs vs' hv hg; simp only [eval, iha t t' vs vs' hv hg]
    | @select a sel ha0 iha =>
      intro t t' vs vs' hv hg
      have e1 := iha t t' vs vs' hv hg
      simp only [eval]
      rw [← e1]
      cases hav : eval O Ps true fuel (.Env t vs) a with
      | Ok v =>
        simp only []
        have hgv : Good A v := eval_call_good hF.1 _ fuel hfuel ha0 (.Env t vs) hg v hav
        cases hgv with
        | adt hc _ =>
          have hca := hA _ hc
          cases Ps with
          | Program _ cs _ _ _ _ =>
          cases P with
          | Program _ cs' _ _ _ _ =>
          simp only [CtorsAgree] at hca
          simp only [hca]
        | other hn _ => cases v <;> first | rfl | exact absurd rfl (hn _ _ _)
      | Stuck => rfl
      | OutOfFuel => rfl
    | bool b => intro _ _ _ _ _ _; simp [eval]
    | plus _ _ iha ihb | minus _ _ iha ihb | times _ _ iha ihb | lt _ _ iha ihb
    | gt _ _ iha ihb | le _ _ iha ihb | ge _ _ iha ihb =>
      intro t t' vs vs' hv hg; simp only [eval, iha t t' vs vs' hv hg, ihb t t' vs vs' hv hg]
    | not _ iha => intro t t' vs vs' hv hg; simp only [eval, eval_bool, iha t t' vs vs' hv hg]
    | uminus _ iha => intro t t' vs vs' hv hg; simp only [eval, iha t t' vs vs' hv hg]
    | implies _ _ iha ihb | assume _ _ iha ihb =>
      intro t t' vs vs' hv hg; simp only [eval, eval_bool, iha t t' vs vs' hv hg, ihb t t' vs vs' hv hg]
    | ite _ _ _ ihc iha ihb =>
      intro t t' vs vs' hv hg
      simp only [eval, eval_bool, ihc t t' vs vs' hv hg, iha t t' vs vs' hv hg, ihb t t' vs vs' hv hg]
    | @eq a b _ _ hs iha ihb =>
      intro t t' vs vs' hv hg
      simp only [eval, ← iha t t' vs vs' hv hg, ← ihb t t' vs vs' hv hg]
      cases ha : eval O Ps true fuel (.Env t vs) a with
      | Ok wa =>
        cases hb : eval O Ps true fuel (.Env t vs) b with
        | Ok wb =>
          simp only
          rw [value_eq_scalar hO (P' := P) (by
            rcases hs with hs | hs
            · exact .inl (eval_scalarOut hs ha)
            · exact .inr (eval_scalarOut hs hb))]
        | _ => rfl
      | _ => rfl
    | @and es ha iha =>
      intro t t' vs vs' hv hg
      simp only [eval]
      induction es with
      | nil => simp [eval_and]
      | cons e rest ih =>
        rw [eval_and, eval_and]
        simp only [eval_bool, iha e (by simp) t t' vs vs' hv hg,
          ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h]))]
    | @or es ha iha =>
      intro t t' vs vs' hv hg
      simp only [eval]
      induction es with
      | nil => simp [eval_or]
      | cons e rest ih =>
        rw [eval_or, eval_or]
        simp only [eval_bool, iha e (by simp) t t' vs vs' hv hg,
          ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h]))]
    | @call f ps body es hf ha iha =>
      intro t t' vs vs' hv hg
      have hl : eval_list O Ps true fuel (.Env t vs) es = eval_list O P true fuel (.Env t' vs') es := by
        clear hf
        induction es with
        | nil => simp [eval_list]
        | cons e rest ih =>
          rw [eval_list, eval_list, iha e (by simp) t t' vs vs' hv hg,
            ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h]))]
      simp only [eval, hl, env_types]
      cases eval_list O P true fuel (.Env t' vs') es with
      | Ok ws => exact call_same hF hf t t' ws fun h => absurd h (by omega)
      | Stuck => rfl
      | OutOfFuel => rfl
  | succ n ihn =>
    intro fuel hfuel X e he
    induction he with
    | var h => intro t t' vs vs' hv hg; simp only [eval, env_vars]; exact hv _ h
    | int n => intro _ _ _ _ _ _; simp [eval]
    | isCtor _ iha => intro t t' vs vs' hv hg; simp only [eval, iha t t' vs vs' hv hg]
    | @select a sel ha0 iha =>
      intro t t' vs vs' hv hg
      have e1 := iha t t' vs vs' hv hg
      simp only [eval]
      rw [← e1]
      cases hav : eval O Ps true fuel (.Env t vs) a with
      | Ok v =>
        simp only []
        have hgv : Good A v := eval_call_good hF.1 _ fuel hfuel ha0 (.Env t vs) hg v hav
        cases hgv with
        | adt hc _ =>
          have hca := hA _ hc
          cases Ps with
          | Program _ cs _ _ _ _ =>
          cases P with
          | Program _ cs' _ _ _ _ =>
          simp only [CtorsAgree] at hca
          simp only [hca]
        | other hn _ => cases v <;> first | rfl | exact absurd rfl (hn _ _ _)
      | Stuck => rfl
      | OutOfFuel => rfl
    | bool b => intro _ _ _ _ _ _; simp [eval]
    | plus _ _ iha ihb | minus _ _ iha ihb | times _ _ iha ihb | lt _ _ iha ihb
    | gt _ _ iha ihb | le _ _ iha ihb | ge _ _ iha ihb =>
      intro t t' vs vs' hv hg; simp only [eval, iha t t' vs vs' hv hg, ihb t t' vs vs' hv hg]
    | not _ iha => intro t t' vs vs' hv hg; simp only [eval, eval_bool, iha t t' vs vs' hv hg]
    | uminus _ iha => intro t t' vs vs' hv hg; simp only [eval, iha t t' vs vs' hv hg]
    | implies _ _ iha ihb | assume _ _ iha ihb =>
      intro t t' vs vs' hv hg; simp only [eval, eval_bool, iha t t' vs vs' hv hg, ihb t t' vs vs' hv hg]
    | ite _ _ _ ihc iha ihb =>
      intro t t' vs vs' hv hg
      simp only [eval, eval_bool, ihc t t' vs vs' hv hg, iha t t' vs vs' hv hg, ihb t t' vs vs' hv hg]
    | @eq a b _ _ hs iha ihb =>
      intro t t' vs vs' hv hg
      simp only [eval, ← iha t t' vs vs' hv hg, ← ihb t t' vs vs' hv hg]
      cases ha : eval O Ps true fuel (.Env t vs) a with
      | Ok wa =>
        cases hb : eval O Ps true fuel (.Env t vs) b with
        | Ok wb =>
          simp only
          rw [value_eq_scalar hO (P' := P) (by
            rcases hs with hs | hs
            · exact .inl (eval_scalarOut hs ha)
            · exact .inr (eval_scalarOut hs hb))]
        | _ => rfl
      | _ => rfl
    | @and es ha iha =>
      intro t t' vs vs' hv hg
      simp only [eval]
      induction es with
      | nil => simp [eval_and]
      | cons e rest ih =>
        rw [eval_and, eval_and]
        simp only [eval_bool, iha e (by simp) t t' vs vs' hv hg,
          ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h]))]
    | @or es ha iha =>
      intro t t' vs vs' hv hg
      simp only [eval]
      induction es with
      | nil => simp [eval_or]
      | cons e rest ih =>
        rw [eval_or, eval_or]
        simp only [eval_bool, iha e (by simp) t t' vs vs' hv hg,
          ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h]))]
    | @call f ps body es hf ha iha =>
      intro t t' vs vs' hv hg
      have hl : eval_list O Ps true fuel (.Env t vs) es = eval_list O P true fuel (.Env t' vs') es := by
        clear hf
        induction es with
        | nil => simp [eval_list]
        | cons e rest ih =>
          rw [eval_list, eval_list, iha e (by simp) t t' vs vs' hv hg,
            ih (fun e h => ha e (by simp [h])) (fun e h => iha e (by simp [h]))]
      simp only [eval, hl, env_types]
      cases hws : eval_list O P true fuel (.Env t' vs') es with
      | Ok ws =>
        have hgP : ∀ x ∈ X, ∀ w, lookup_var vs' x = .Ok w → Good A w :=
          fun y hy w hw => hg y hy w ((hv y hy).trans hw)
        have hws' : ∀ u ∈ ws, Good A u := eval_list_good
          (fun e he w h => eval_call_good hF.2 _ fuel hfuel (ha e he) (.Env t' vs') hgP w h) hws
        exact call_same hF hf t t' ws fun _ u u' bs hbs =>
          ihn (fuel - 1) (by omega) ((hF.1 f ps body hf).1) u u' bs bs (fun _ _ => rfl)
            (fun x _ w hw => bind_good hbs hws' x w hw)
      | Stuck => rfl
      | OutOfFuel => rfl

/-- The variables of `X` hold values of `Good A` in the bindings `vs`. -/
def NPOn (A : Id → Prop) (X : List Id) (vs : List Binding) : Prop :=
  ∀ y ∈ X, ∀ w, lookup_var vs y = .Ok w → Good A w

theorem lookup_append_of_mem {y : Id} :
    ∀ (pre vs : List Binding), y ∈ bindIds pre → lookup_var (pre ++ vs) y = lookup_var pre y
  | [], _, h => by simp [bindIds] at h
  | .Binding z w :: pre, vs, h => by
    simp only [List.cons_append, lookup_var]
    split
    · rfl
    · simp only [bindIds, List.mem_cons] at h
      exact lookup_append_of_mem pre vs (h.resolve_left (by intro e; subst e; simp_all))

theorem lookup_npl {A : Id → Prop} {y : Id} : ∀ (pre : List Binding), NPL A pre →
    ∀ w, lookup_var pre y = .Ok w → Good A w
  | [], _, w, h => by simp [lookup_var] at h
  | .Binding z v :: pre, hn, w, h => by
    simp only [lookup_var] at h
    split at h
    · cases h; exact hn z v (by simp)
    · exact lookup_npl pre (fun a b hb => hn a b (List.mem_cons_of_mem _ hb)) w h

/-- The variables of a predicate on `x` in scope of `pre` have the same values, which are no
suspended propositions, in two environments that bind `x` to `v` before `pre`. -/
theorem scope_on {A : Id → Prop} {x : Id} {v : Value} (hv : Good A v) {pre : List Binding}
    {X : List Id} (hX : ∀ z ∈ X, z = x ∨ z ∈ bindIds pre) (hn : NPL A pre) (vs vs' : List Binding) :
    AgreeOn X (.Binding x v :: (pre ++ vs)) (.Binding x v :: (pre ++ vs')) ∧
      NPOn A X (.Binding x v :: (pre ++ vs)) := by
  constructor
  · intro y hy
    simp only [lookup_var]
    split
    · rfl
    · have hy' : y ∈ bindIds pre := (hX y hy).resolve_left (by intro e; subst e; simp_all)
      rw [lookup_append_of_mem pre vs hy', lookup_append_of_mem pre vs' hy']
  · intro y hy w hw
    simp only [lookup_var] at hw
    split at hw
    · cases hw; exact hv
    · have hy' : y ∈ bindIds pre := (hX y hy).resolve_left (by intro e; subst e; simp_all)
      rw [lookup_append_of_mem pre vs hy'] at hw
      exact lookup_npl pre hn w hw

open Classical in
/-- The truth of a predicate of `CallExpr` on `X`, whose variables hold no suspended
propositions, is well-founded. -/
theorem holds_call_wf {A : Id → Prop} {F : Calls} {Q : Program} (hQ : Defines F Q) {X : List Id}
    {p : Expr} (hp : CallExpr F X p) (t : List TypeBinding) (vs : List Binding)
    (hn : NPOn A X vs) : O.WF (.holds Q (.Env t vs) p) :=
  Oracle.WF.intro fun qa _ => by
    have key : ∀ (qa' : Question → Bool) (fuel : Int) (w : Value),
        (decide (eval O Q true fuel (.Env t vs) p = .Ok w) &&
          value_holds_with O qa' Q w) =
        (decide (eval O Q true fuel (.Env t vs) p = .Ok w) &&
          value_holds O Q w) := by
      intro qa' fuel w
      by_cases he : eval O Q true fuel (.Env t vs) p = .Ok w
      · have hnw := (eval_call_good hQ fuel.toNat fuel (Int.self_le_toNat fuel) hp (.Env t vs) hn w
          he).np
        cases w <;> first | rfl | exact absurd rfl (hnw _ _)
      · simp [he]
    have hw : ∀ (qa' : Question → Bool) (fuel : Int),
        eval_with O qa' Q true fuel (.Env t vs) p = eval O Q true fuel (.Env t vs) p :=
      fun qa' fuel => eval_with_call hQ qa' fuel.toNat fuel (Int.self_le_toNat fuel) hp _
    simp only [Oracle.rhsWith, hw, key]

/-- A predicate of `CallExpr` on `X` holds in one program where it does in the other, which
defines the functions of `F` alike, in environments that agree on `X` and hold no suspended
propositions there. -/
theorem holds_same (hO : O.Sound) {A : Id → Prop} {F : Calls} {Ps P : Program} (hF : Same F Ps P)
    (hA : ∀ c, A c → CtorsAgree Ps P c)
    {X : List Id} {p : Expr} (hp : CallExpr F X p) (t t' : List TypeBinding)
    (vs vs' : List Binding) (ha : AgreeOn X vs vs') (hn : NPOn A X vs) :
    O.holds Ps (.Env t vs) p = O.holds P (.Env t' vs') p := by
  have hn' : NPOn A X vs' := fun y hy w hw => hn y hy w ((ha y hy).trans hw)
  have e := fun fuel : Int => eval_same hO hF hA fuel.toNat fuel (Int.self_le_toNat fuel) hp t t'
    _ _ ha hn
  rw [Bool.eq_iff_iff, hO.holds _ _ _ (holds_call_wf hF.1 hp t vs hn),
    hO.holds _ _ _ (holds_call_wf hF.2 hp t' vs' hn')]
  simp only [decide_eq_true_eq]
  refine exists_congr fun fuel => exists_congr fun w => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [e fuel]
  refine and_congr_right fun hw => ?_
  have := (eval_call_good hF.2 fuel.toNat fuel (Int.self_le_toNat fuel) hp (.Env t' vs') hn' w
    hw).np
  cases w <;> simp_all [value_holds]

/-- A call of a function of `F` asks no question. -/
theorem call_with_call {F : Calls} {Q : Program} (hQ : Defines F Q) {f : Id} {ps : List Id}
    {body : Expr} (hf : F f = some (ps, body)) (qa : Question → Bool) (fuel : Int)
    (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call_with O qa Q true fuel f tps tenv vs = call O Q true fuel f tps tenv vs := by
  obtain ⟨hb, hd⟩ := hQ f ps body hf
  cases Q with
  | Program fs _ _ _ _ _ =>
  obtain ⟨pts, r, hl⟩ := hd
  rw [call_with, call]
  split
  · rfl
  · simp only [hl]
    cases bind_all ps vs with
    | Ok bs =>
      exact eval_with_call hQ qa (fuel - 1).toNat (fuel - 1) (Int.self_le_toNat _) hb _
    | Stuck => rfl
    | OutOfFuel => rfl

/-- A call of a function of `F` on values of `Good A` gives one. -/
theorem call_good {A : Id → Prop} {F : Calls} {Q : Program} (hQ : Defines F Q) {f : Id}
    {ps : List Id} {body : Expr} (hf : F f = some (ps, body)) {fuel : Int} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} (hvs : ∀ u ∈ vs, Good A u) {r : Value}
    (h : call O Q true fuel f tps tenv vs = .Ok r) : Good A r := by
  obtain ⟨hb, hd⟩ := hQ f ps body hf
  cases Q with
  | Program fs _ _ _ _ _ =>
  obtain ⟨pts, r', hl⟩ := hd
  rw [call] at h
  split at h
  · cases h
  · simp only [hl] at h
    split at h
    · next bs hbs =>
      exact eval_call_good (Q := .Program fs _ _ _ _ _) hQ (fuel - 1).toNat (fuel - 1)
        (Int.self_le_toNat _) hb (.Env _ bs) (fun x _ u hu => bind_good hbs hvs x u hu) r h
    · cases h
    · cases h

open Classical in
/-- The truth of an invariant of `F`, of a value of `Good A`, is well-founded. -/
theorem inv_wf {A : Id → Prop} {F : Calls} {Q : Program} (hQ : Defines F Q) {f : Id}
    {ps : List Id} {body : Expr} (hf : F f = some (ps, body)) (tps : List Ty)
    (tenv : List TypeBinding) {v : Value} (hv : Good A v) :
    O.WF (.invariant_holds Q f tps tenv v) :=
  Oracle.WF.intro fun qa _ => by
    have key : ∀ (qa' : Question → Bool) (fuel : Int) (r : Value),
        (decide (call O Q true fuel f tps tenv [v] = .Ok r) && value_holds_with O qa' Q r) =
        (decide (call O Q true fuel f tps tenv [v] = .Ok r) && value_holds O Q r) := by
      intro qa' fuel r
      by_cases he : call O Q true fuel f tps tenv [v] = .Ok r
      · have hnw := (call_good hQ hf (by simpa using hv) he).np
        cases r <;> first | rfl | exact absurd rfl (hnw _ _)
      · simp [he]
    simp only [Oracle.rhsWith, call_with_call hQ hf, key]

/-- An invariant of `F` holds of a value of `Good A` in one program where it does in the other,
which defines the functions of `F` alike. -/
theorem inv_same (hO : O.Sound) {A : Id → Prop} {F : Calls} {Ps P : Program} (hF : Same F Ps P)
    (hA : ∀ c, A c → CtorsAgree Ps P c) {f : Id} {ps : List Id} {body : Expr}
    (hf : F f = some (ps, body)) (tps : List Ty) (t t' : List TypeBinding) {v : Value}
    (hv : Good A v) :
    O.invariant_holds Ps f tps t v = O.invariant_holds P f tps t' v := by
  have hvs : ∀ u ∈ [v], Good A u := by simpa using hv
  have e : ∀ fuel : Int, call O Ps true fuel f tps t [v] = call O P true fuel f tps t' [v] :=
    fun fuel => call_same hF hf t t' [v] fun _ u u' bs hbs =>
      eval_same hO hF hA (fuel - 1).toNat (fuel - 1) (Int.self_le_toNat _)
        (hF.1 f ps body hf).1 u u' bs bs (fun _ _ => rfl) (fun x _ w hw => bind_good hbs hvs x w hw)
  rw [Bool.eq_iff_iff, hO.invariant_holds _ _ _ _ _ (inv_wf hF.1 hf tps t hv),
    hO.invariant_holds _ _ _ _ _ (inv_wf hF.2 hf tps t' hv)]
  simp only [decide_eq_true_eq]
  refine exists_congr fun fuel => exists_congr fun r => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [e fuel]
  refine and_congr_right fun hr => ?_
  have := (call_good hF.2 hf hvs hr).np
  cases r <;> simp_all [value_holds]

/-- The predicates on `x` that call only the functions of `F`, whose other variables are those
of `predVars`. -/
def Pred (F : Calls) (x : Id) (p : Expr) : Prop := CallExpr F (x :: predVars p) p

/-- The invariants of the sorts of `D` in `Q` are functions of `F`. -/
def InvCalls (D : Sorts) (F : Calls) (Q : Program) : Prop :=
  ∀ s tps ctors, D s = some (tps, ctors) → ∀ f, sortInv Q s = some f →
    ∃ ps body, F f = some (ps, body)

theorem pred_wf {D : Sorts} {F : Calls} {Q : Program} (hQ : Defines F Q) (hI : InvCalls D F Q) :
    PredWF O D (Pred F) Q :=
  ⟨fun x _ hp _ hv _ hs hn t vs =>
    holds_call_wf hQ hp t _ (scope_on hv (pre := _) (X := x :: _)
      (by intro z hz; simp only [List.mem_cons] at hz; rcases hz with h | h
          · exact .inl h
          · exact hs z h) hn vs vs).2,
   fun s tps ctors hs f hf args tenv v hv => by
    obtain ⟨ps, body, hfb⟩ := hI s tps ctors hs f hf
    exact inv_wf hQ hfb args tenv hv⟩

/-- Two programs that define the sorts of `D` define their constructors alike. -/
theorem dctor_agree {D : Sorts} {Ps P : Program} (hS : SortsIn D I Ps) (hP : SortsIn D I P) :
    ∀ c, DCtor D c → CtorsAgree Ps P c := by
  intro c ⟨s, tps, ctors, fs, hs, hm⟩
  cases Ps with
  | Program _ cs _ _ _ _ =>
  cases P with
  | Program _ cs' _ _ _ _ =>
  simp only [CtorsAgree]
  rw [(hS s tps ctors hs).2.1 c fs hm, (hP s tps ctors hs).2.1 c fs hm]

theorem pred_same (hO : O.Sound) {D : Sorts} {F : Calls} {Ps P : Program} (hF : Same F Ps P)
    (hS : SortsIn D I Ps) (hP : SortsIn D I P) (hI : InvCalls D F Ps) :
    PredSame O D (Pred F) Ps P :=
  ⟨fun x _ hp _ hv _ hs hn t t' vs vs' =>
    have h := scope_on hv (X := x :: _)
      (by intro z hz; simp only [List.mem_cons] at hz; rcases hz with h | h
          · exact .inl h
          · exact hs z h) hn vs vs'
    holds_same hO hF (dctor_agree hS hP) hp t t' _ _ h.1 h.2,
   fun s tps ctors hs f hf _ args t t' v hv => by
    obtain ⟨ps, body, hfb⟩ := hI s tps ctors hs f hf
    exact inv_same hO hF (dctor_agree hS hP) hfb args t t' hv⟩

mutual
/-- Whether `e'` is `e` and `e` is of `CallExpr F X`. -/
def callCheck (F : Calls) (X : List Id) : Expr → Expr → Bool
  | .Variable x, .Variable y => x == y && X.contains x
  | .IntegerLiteral n, .IntegerLiteral m => n == m
  | .BooleanLiteral a, .BooleanLiteral b => a == b
  | .Plus a b, .Plus a' b' => callCheck F X a a' && callCheck F X b b'
  | .Minus a b, .Minus a' b' => callCheck F X a a' && callCheck F X b b'
  | .Times a b, .Times a' b' => callCheck F X a a' && callCheck F X b b'
  | .LessThan a b, .LessThan a' b' => callCheck F X a a' && callCheck F X b b'
  | .GreaterThan a b, .GreaterThan a' b' => callCheck F X a a' && callCheck F X b b'
  | .LessEquals a b, .LessEquals a' b' => callCheck F X a a' && callCheck F X b b'
  | .GreaterEquals a b, .GreaterEquals a' b' => callCheck F X a a' && callCheck F X b b'
  | .Implies a b, .Implies a' b' => callCheck F X a a' && callCheck F X b b'
  | .Assume a b, .Assume a' b' => callCheck F X a a' && callCheck F X b b'
  | .Not a, .Not a' => callCheck F X a a'
  | .UMinus a, .UMinus a' => callCheck F X a a'
  | .Equals a b, .Equals a' b' =>
    callCheck F X a a' && callCheck F X b b' && (scalarOut a || scalarOut b)
  | .IfExpr c a b, .IfExpr c' a' b' =>
    callCheck F X c c' && callCheck F X a a' && callCheck F X b b'
  | .FunctionInvocation f tps es, .FunctionInvocation f' tps' es' =>
    f == f' && tps.isEmpty && tps'.isEmpty && (F f).isSome && callChecks F X es es'
  | .And es, .And es' => callChecks F X es es'
  | .Or es, .Or es' => callChecks F X es es'
  | .IsConstructor a c, .IsConstructor a' c' => c == c' && callCheck F X a a'
  | .ADTSelector a f, .ADTSelector a' f' => f == f' && callCheck F X a a'
  | _, _ => false
def callChecks (F : Calls) (X : List Id) : List Expr → List Expr → Bool
  | [], [] => true
  | e :: es, e' :: es' => callCheck F X e e' && callChecks F X es es'
  | _, _ => false
end

theorem callCheck_sound {F : Calls} {X : List Id} {e e' : Expr} :
    callCheck F X e e' = true → e' = e ∧ CallExpr F X e := by
  induction e, e' using callCheck.induct (motive_2 := fun es es' => callChecks F X es es' = true →
      es' = es ∧ ∀ e ∈ es, CallExpr F X e) with
  | case1 x y =>
    intro h; simp only [callCheck, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    exact ⟨h.1 ▸ rfl, .var h.2⟩
  | case2 n m => intro h; simp only [callCheck, beq_iff_eq] at h; exact ⟨h ▸ rfl, .int n⟩
  | case3 a b => intro h; simp only [callCheck, beq_iff_eq] at h; exact ⟨h ▸ rfl, .bool a⟩
  | case4 a b a' b' iha ihb | case5 a b a' b' iha ihb | case6 a b a' b' iha ihb
  | case7 a b a' b' iha ihb | case8 a b a' b' iha ihb | case9 a b a' b' iha ihb
  | case10 a b a' b' iha ihb | case11 a b a' b' iha ihb | case12 a b a' b' iha ihb =>
    intro h
    simp only [callCheck, Bool.and_eq_true] at h
    obtain ⟨rfl, ha⟩ := iha h.1
    obtain ⟨rfl, hb⟩ := ihb h.2
    first
      | exact ⟨rfl, .plus ha hb⟩ | exact ⟨rfl, .minus ha hb⟩ | exact ⟨rfl, .times ha hb⟩
      | exact ⟨rfl, .lt ha hb⟩ | exact ⟨rfl, .gt ha hb⟩ | exact ⟨rfl, .le ha hb⟩
      | exact ⟨rfl, .ge ha hb⟩ | exact ⟨rfl, .implies ha hb⟩ | exact ⟨rfl, .assume ha hb⟩
  | case13 a a' iha =>
    intro h
    simp only [callCheck] at h
    obtain ⟨rfl, ha⟩ := iha h
    exact ⟨rfl, .not ha⟩
  | case14 a a' iha =>
    intro h
    simp only [callCheck] at h
    obtain ⟨rfl, ha⟩ := iha h
    exact ⟨rfl, .uminus ha⟩
  | case15 a b a' b' iha ihb =>
    intro h
    simp only [callCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨rfl, ha⟩ := iha h.1.1
    obtain ⟨rfl, hb⟩ := ihb h.1.2
    exact ⟨rfl, .eq ha hb h.2⟩
  | case16 c a b c' a' b' ihc iha ihb =>
    intro h
    simp only [callCheck, Bool.and_eq_true] at h
    obtain ⟨rfl, hc⟩ := ihc h.1.1
    obtain ⟨rfl, ha⟩ := iha h.1.2
    obtain ⟨rfl, hb⟩ := ihb h.2
    exact ⟨rfl, .ite hc ha hb⟩
  | case17 f tps es f' tps' es' ih =>
    intro h
    simp only [callCheck, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
      Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨⟨ps, body⟩, hf⟩⟩, hl⟩ := h
    obtain ⟨rfl, ha⟩ := ih hl
    exact ⟨rfl, .call hf ha⟩
  | case18 es es' ih =>
    intro h
    simp only [callCheck] at h
    obtain ⟨rfl, ha⟩ := ih h
    exact ⟨rfl, .and ha⟩
  | case19 es es' ih =>
    intro h
    simp only [callCheck] at h
    obtain ⟨rfl, ha⟩ := ih h
    exact ⟨rfl, .or ha⟩
  | case20 a c a' c' iha =>
    intro h
    simp only [callCheck, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, ha⟩ := iha h.2
    exact ⟨h.1 ▸ rfl, .isCtor ha⟩
  | case21 a f a' f' iha =>
    intro h
    simp only [callCheck, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, ha⟩ := iha h.2
    exact ⟨h.1 ▸ rfl, .select ha⟩
  | case22 =>
    intro h
    unfold callCheck at h
    split at h <;> first | (simp at h; done) | (exfalso; solve_by_elim)
  | case23 => exact ⟨rfl, by simp⟩
  | case24 e es e' es' ih ihs =>
    rename_i h
    simp only [callChecks, Bool.and_eq_true] at h
    obtain ⟨rfl, he⟩ := ih h.1
    obtain ⟨rfl, hes⟩ := ihs h.2
    refine ⟨rfl, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact he
    · exact hes x hx
  | case25 =>
    rename_i h
    unfold callChecks at h
    split at h <;> first | (simp at h; done) | (exfalso; solve_by_elim)

end Inox.CallPred
