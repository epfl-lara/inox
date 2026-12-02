/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined

/-!
# Inputs that two lambdas differ

An input whose only constraint is that two lambdas of one integer parameter differ,
`(not (= (lambda ((x Int)) b1) (lambda ((y Int)) b2)))`, is lowered to a query of two integer
constants that stand for the lambdas, a dispatch function whose equations are the bodies of the
lambdas, and a point where the applications of the lambdas differ:
`(not (= l1 l2))` and `(= d (not (= (f la w) (f lb w))))`. Where the bodies are linear in their
parameters (`lin`), and those of the equations of the dispatch function are too, the same
functions, a solution of the input gives a point where the lambdas differ, so a solution of the
query in the graph that answers the calls of the dispatch function with the bodies of the
lambdas: the theorem of `no_solution_of_reachedA` then says that the input has no solution
(`no_input_solution_lamNe`).
-/

namespace Inox.LamInput
open Inox.Semantics Inox.Bridge Inox.Joined Logos

/-! ## Linear bodies -/

/-- The coefficients `(p, q)` of the linear function `p * x + q` that `e` is of `x`. -/
def lin (x : Id) : Expr → Option (Int × Int)
  | .Variable y => if y = x then some (1, 0) else none
  | .IntegerLiteral k => some (0, k)
  | .Plus a b => match lin x a, lin x b with
    | some (p, q), some (p', q') => some (p + p', q + q')
    | _, _ => none
  | .Minus a b => match lin x a, lin x b with
    | some (p, q), some (p', q') => some (p - p', q - q')
    | _, _ => none
  | _ => none

/-- The value of the linear function `L` at `i`. -/
def at_ (L : Int × Int) (i : Int) : Int := L.1 * i + L.2

theorem eval_lin {O : Oracle} {P : Program} {fuel : Int} {env : Env} {x : Id} {i : Int}
    (hx : lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ (e : Expr) (L : Int × Int), lin x e = some L → eval O P fuel env e = .Ok (.IntV (at_ L i))
  | .Variable y, L, h => by
    simp only [lin] at h
    split at h
    · cases h
      subst_vars
      simp only [eval, hx, at_, one_mul, add_zero]
    · cases h
  | .IntegerLiteral k, L, h => by
    simp only [lin, Option.some.injEq] at h
    subst h
    simp only [eval, at_, zero_mul, zero_add]
  | .Plus a b, L, h => by
    cases ha : lin x a with
    | none => simp only [lin, ha] at h; cases h
    | some La =>
      cases hb : lin x b with
      | none => simp only [lin, ha, hb] at h; cases h
      | some Lb =>
        simp only [lin, ha, hb, Option.some.injEq] at h
        subst h
        simp only [eval, eval_lin hx a La ha, eval_lin hx b Lb hb, arith_plus, at_]
        congr 2
        ring
  | .Minus a b, L, h => by
    cases ha : lin x a with
    | none => simp only [lin, ha] at h; cases h
    | some La =>
      cases hb : lin x b with
      | none => simp only [lin, ha, hb] at h; cases h
      | some Lb =>
        simp only [lin, ha, hb, Option.some.injEq] at h
        subst h
        simp only [eval, eval_lin hx a La ha, eval_lin hx b Lb hb, arith_minus, at_]
        congr 2
        ring

theorem feval_lin {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} {x : Id}
    {i : Int} (hx : lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ (e : Expr) (L : Int × Int), lin x e = some L →
      feval G O P fuel env e = .Ok (.IntV (at_ L i))
  | .Variable y, L, h => by
    simp only [lin] at h
    split at h
    · cases h
      subst_vars
      simp only [feval, hx, at_, one_mul, add_zero]
    · cases h
  | .IntegerLiteral k, L, h => by
    simp only [lin, Option.some.injEq] at h
    subst h
    simp only [feval, at_, zero_mul, zero_add]
  | .Plus a b, L, h => by
    cases ha : lin x a with
    | none => simp only [lin, ha] at h; cases h
    | some La =>
      cases hb : lin x b with
      | none => simp only [lin, ha, hb] at h; cases h
      | some Lb =>
        simp only [lin, ha, hb, Option.some.injEq] at h
        subst h
        simp only [feval, feval_lin hx a La ha, feval_lin hx b Lb hb, arith_plus, at_]
        congr 2
        ring
  | .Minus a b, L, h => by
    cases ha : lin x a with
    | none => simp only [lin, ha] at h; cases h
    | some La =>
      cases hb : lin x b with
      | none => simp only [lin, ha, hb] at h; cases h
      | some Lb =>
        simp only [lin, ha, hb, Option.some.injEq] at h
        subst h
        simp only [feval, feval_lin hx a La ha, feval_lin hx b Lb hb, arith_minus, at_]
        congr 2
        ring

/-! ## The input -/

/-- The parameters and the bodies of the two lambdas of an input whose only constraint is that
they differ, where they have one integer parameter each. -/
def inputLams : List Expr → Option (Id × Expr × Id × Expr)
  | [.Not (.Equals (.Lambda [.Param x1 .IntegerType] b1)
      (.Lambda [.Param x2 .IntegerType] b2))] => some (x1, b1, x2, b2)
  | _ => none

theorem inputLams_spec {qs : List Expr} {x1 x2 : Id} {b1 b2 : Expr}
    (h : inputLams qs = some (x1, b1, x2, b2)) :
    qs = [.Not (.Equals (.Lambda [.Param x1 .IntegerType] b1)
      (.Lambda [.Param x2 .IntegerType] b2))] := by
  unfold inputLams at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  · cases h

theorem pht_int {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {vs : List Value} {x : Id}
    (h : O.params_have_types P env vs [.Param x .IntegerType] = true) : ∃ i, vs = [.IntV i] := by
  rw [hO.params_have_types] at h
  match vs, h with
  | [], h => simp at h
  | [v], h =>
    simp only [Bool.and_eq_true] at h
    have h1 := h.1
    rw [hO.has_type] at h1
    cases v <;> simp at h1
    exact ⟨_, rfl⟩
  | _ :: _ :: _, h =>
    simp only [Bool.and_eq_true] at h
    have h2 := h.2
    rw [hO.params_have_types] at h2
    simp at h2

/-- A solution of an input whose only constraint is that two lambdas of linear bodies differ
gives a point where their bodies differ. -/
theorem input_differ {O : Oracle} (hO : O.Sound) {R : InputRead} {x1 x2 : Id} {b1 b2 : Expr}
    (hq : R.query = [.Not (.Equals (.Lambda [.Param x1 .IntegerType] b1)
      (.Lambda [.Param x2 .IntegerType] b2))]) {L1 L2 : Int × Int}
    (h1 : lin x1 b1 = some L1) (h2 : lin x2 b2 = some L2) (vs : List Value)
    (hsol : InputSolution O R vs) : ∃ i, at_ L1 i ≠ at_ L2 i := by
  obtain ⟨_, _, bs, _, hs⟩ := hsol
  obtain ⟨n, hn⟩ := hs _ (by rw [hq]; exact List.mem_singleton_self _)
  simp only [eval, eval_bool, hO.value_eq, InputRead.program] at hn
  cases hE : R.extEq <;> simp only [hE, Bool.false_eq_true, ite_false, ite_true] at hn
  · cases hn
  cases hc : O.closures_equal (.Program R.funs R.ctors R.sorts R.interps .ExtensionalEquality)
      (.ClosureV [.Param x1 .IntegerType] b1 (.Env [] bs))
      (.ClosureV [.Param x2 .IntegerType] b2 (.Env [] bs)) with
  | Stuck => simp only [hc] at hn; cases hn
  | OutOfFuel => simp only [hc] at hn; cases hn
  | Ok same =>
    simp only [hc, Result.Ok.injEq, Value.BoolV.injEq, Bool.not_eq_eq_eq_not, Bool.not_true]
      at hn
    subst hn
    rw [hO.closures_equal] at hc
    simp only at hc
    split at hc
    · cases hc
    simp only [Result.Ok.injEq, decide_eq_false_iff_not, not_forall] at hc
    obtain ⟨vs', hvs'⟩ := hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
      Bool.not_eq_false] at hvs'
    obtain ⟨hpt, _, hne⟩ := hvs'
    obtain ⟨i, rfl⟩ := pht_int hO hpt
    refine ⟨i, fun heq => hne ⟨1, .IntV (at_ L1 i), .IntV (at_ L2 i), ?_⟩⟩
    have hb1 := eval_lin (O := O)
      (P := .Program R.funs R.ctors R.sorts R.interps .ExtensionalEquality) (fuel := 0)
      (env := .Env [] (append_env [.Binding x1 (.IntV i)] bs)) (x := x1) (i := i)
      (by simp [env_vars, append_env, lookup_var]) b1 L1 h1
    have hb2 := eval_lin (O := O)
      (P := .Program R.funs R.ctors R.sorts R.interps .ExtensionalEquality) (fuel := 0)
      (env := .Env [] (append_env [.Binding x2 (.IntV i)] bs)) (x := x2) (i := i)
      (by simp [env_vars, append_env, lookup_var]) b2 L2 h2
    simp only [apply, param_ids, bind_all, show ¬ (1 : Int) ≤ 0 by decide, dite_false,
      sub_self, hb1, hb2, hO.value_eq, heq, decide_true, Bool.and_true]

/-! ## The query -/

/-- The names of the query of an input whose two lambdas differ: the constants `y1` and `y2` of
the lambdas, the variable `d` of whether their applications differ at `w`, the dispatch
function `f`, and the lambdas `ya` and `yb` of its applications. -/
structure Shape where
  y1 : Id
  y2 : Id
  d : Id
  f : Id
  ya : Id
  yb : Id
  w : Id

def queryShape : List Expr → Option Shape
  | [.Not (.Equals (.Variable y1) (.Variable y2)),
      .Equals (.Variable d) (.Not (.Equals (.FunctionInvocation f _ [.Variable ya, .Variable w])
        (.FunctionInvocation f' _ [.Variable yb, .Variable w'])))] =>
    if f' = f ∧ w' = w then some ⟨y1, y2, d, f, ya, yb, w⟩ else none
  | _ => none

theorem queryShape_spec {qs : List Expr} {s : Shape} (h : queryShape qs = some s) :
    ∃ ta tb, qs = [.Not (.Equals (.Variable s.y1) (.Variable s.y2)),
      .Equals (.Variable s.d) (.Not (.Equals (.FunctionInvocation s.f ta [.Variable s.ya,
        .Variable s.w]) (.FunctionInvocation s.f tb [.Variable s.yb, .Variable s.w])))] := by
  unfold queryShape at h
  split at h
  · split at h
    · rename_i hfw
      obtain ⟨rfl, rfl⟩ := hfw
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl⟩
    · cases h
  · cases h

/-- The variables of the query are the constants of the lambdas, the variable of whether their
applications differ and the point. -/
def varsShape (s : Shape) : List (Id × Ty) → Bool
  | [(a, .IntegerType), (b, .IntegerType), (c, .BooleanType), (e, .IntegerType)] =>
    decide (a = s.y1 ∧ b = s.y2 ∧ c = s.d ∧ e = s.w)
  | _ => false

theorem varsShape_spec {s : Shape} {Γ : List (Id × Ty)} (h : varsShape s Γ = true) :
    Γ = [(s.y1, .IntegerType), (s.y2, .IntegerType), (s.d, .BooleanType),
      (s.w, .IntegerType)] := by
  unfold varsShape at h
  split at h
  · simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  · cases h

/-! ## The graph -/

/-- The calls of the dispatch function: the body of the first lambda at code `0`, of the second
one at code `1`. -/
def gdyn (L1 L2 : Int × Int) : List Value → Result Value
  | [.IntV c, .IntV i] =>
    if c = 0 then .Ok (.IntV (at_ L1 i)) else if c = 1 then .Ok (.IntV (at_ L2 i)) else .Stuck
  | _ => .Stuck

/-- The graph of the dispatch function `f`, and of the functions `fails` of failures, which
answer `false`: the bodies of the lambdas never fail. -/
def graph (f : Id) (fails : List Id) (L1 L2 : Int × Int) : Graph := fun n =>
  if n = f then some (gdyn L1 L2)
  else if n ∈ fails then some (fun _ => .Ok (.BoolV false)) else none

/-- The code of the constant `y` of a lambda. -/
def code (s : Shape) (y : Id) : Int := if y = s.y1 then 0 else 1

/-- The values of the variables of the query, where the lambdas differ at `i`. -/
def vals (i : Int) : List Value := [.IntV 0, .IntV 1, .BoolV true, .IntV i]

def binds (s : Shape) (i : Int) : List Binding :=
  [.Binding s.y1 (.IntV 0), .Binding s.y2 (.IntV 1), .Binding s.d (.BoolV true),
    .Binding s.w (.IntV i)]

theorem bind_vals (s : Shape) (i : Int) :
    bind_all [s.y1, s.y2, s.d, s.w] (vals i) = .Ok (binds s i) := by
  simp [bind_all, vals, binds]

theorem lookups {s : Shape} (hnd : [s.y1, s.y2, s.d, s.w].Nodup) (i : Int) :
    lookup_var (binds s i) s.y1 = .Ok (.IntV 0) ∧ lookup_var (binds s i) s.y2 = .Ok (.IntV 1) ∧
      lookup_var (binds s i) s.d = .Ok (.BoolV true) ∧
      lookup_var (binds s i) s.w = .Ok (.IntV i) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨h12, h1d, h1w⟩, ⟨h2d, h2w⟩, hdw⟩ := hnd
  simp [binds, lookup_var, Ne.symm h12, Ne.symm h1d, Ne.symm h1w, Ne.symm h2d, Ne.symm h2w,
    Ne.symm hdw]

theorem lookup_code {s : Shape} (hnd : [s.y1, s.y2, s.d, s.w].Nodup) (i : Int) {y : Id}
    (hy : y ∈ [s.y1, s.y2]) : lookup_var (binds s i) y = .Ok (.IntV (code s y)) := by
  have hl := lookups hnd i
  have h12 : s.y2 ≠ s.y1 := by
    intro h; simp [h] at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · simp [code, hl.1]
  · simp [code, h12, hl.2.1]

theorem lookup_mem : ∀ (bs : List Binding) (x : Id) (v : Value), Binding.Binding x v ∈ bs →
    ∃ c, lookup_var bs x = .Ok c
  | [], _, _, h => by cases h
  | .Binding y u :: bs, x, v, h => by
    simp only [lookup_var]
    split
    · exact ⟨_, rfl⟩
    · rename_i hxy
      rcases List.mem_cons.mp h with h | h
      · cases h; exact absurd rfl hxy
      · exact lookup_mem bs x v h

theorem lookup_names {s : Shape} (i : Int) {x : Id} (hx : x ∈ [s.y1, s.y2, s.d, s.w]) :
    ∃ c, lookup_var (binds s i) x = .Ok c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact lookup_mem _ _ (.IntV 0) (by simp [binds])
  · exact lookup_mem _ _ (.IntV 1) (by simp [binds])
  · exact lookup_mem _ _ (.BoolV true) (by simp [binds])
  · exact lookup_mem _ _ (.IntV i) (by simp [binds])

theorem lookups_all {s : Shape} (i : Int) : ∀ (qs : List (Id × Ty)),
    (∀ q ∈ qs, q.1 ∈ [s.y1, s.y2, s.d, s.w]) → ∃ cs, List.Forall₂
      (fun q c => lookup_var (env_vars (Env.Env [] (binds s i))) q.1 = .Ok c) qs cs
  | [], _ => ⟨[], .nil⟩
  | q :: qs, h => by
    obtain ⟨c, hc⟩ := lookup_names i (h q (List.mem_cons_self ..))
    obtain ⟨cs, hcs⟩ := lookups_all i qs (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact ⟨c :: cs, .cons hc hcs⟩

theorem mem_of_lookup : ∀ {Γ : List (Id × Ty)} {x : Id} {A : Ty}, Γ.lookup x = some A →
    x ∈ Γ.map Prod.fst
  | [], _, _, h => by simp [List.lookup] at h
  | (y, B) :: Γ, x, A, h => by
    cases hb : x == y
    · simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)
    · simp [beq_iff_eq.mp hb]

/-! ## The check -/

/-- The equation of an application of a lambda: of the dispatch function, of the constant of
the lambda and an integer parameter, whose body is linear in it and the same function as the
body of the lambda. -/
def lamOk (D : List Data) (S : List Sig) (s : Shape) (L1 L2 : Int × Int) (e : Equation) :
    Bool :=
  (sigOf e).name == s.f && eqCheck D S e &&
    S.any (fun s' => s'.name == (sigOf e).name &&
      Inox.Input.tysEq (s'.params.map Prod.snd) ((sigOf e).params.map Prod.snd) &&
      Inox.Input.tyEq s'.ret (sigOf e).ret) &&
    match (sigOf e).params with
    | [(y, .IntegerType), (p, .IntegerType)] =>
      p != y && S.all (fun s' => s'.name != y && s'.name != p) &&
        ((y == s.y1 && decide (lin p (bodyOf e) = some L1)) ||
          (y == s.y2 && decide (lin p (bodyOf e) = some L2)))
    | _ => false

/-- The function that no equation defines is the dispatch function, from two integers to an
integer, or answers Booleans. -/
def freeOk (s : Shape) (sg : Sig) : Bool :=
  if sg.name = s.f then
    match sg.params.map Prod.snd, sg.ret with
    | [.IntegerType, .IntegerType], .IntegerType => true
    | _, _ => false
  else match sg.ret with
    | .BooleanType => true
    | _ => false

/-- The witness is about variables of the query, with a function of failures that the graph
answers, and the variable of whether the applications differ. -/
def witOk (s : Shape) (fails : List Id) (w : Wit) : Bool :=
  w.1.name != s.f && fails.contains w.1.name &&
    [s.y1, s.y2, s.d, s.w].contains w.2.1.1 && [s.y1, s.y2, s.d, s.w].contains w.2.2.1.1 &&
    w.2.2.2.1.all (fun q => [s.y1, s.y2, s.d, s.w].contains q.1) && w.2.2.2.2.1 == s.d

/-- The check of an input whose only constraint is that two lambdas of linear bodies differ,
lowered to the query of the certificate. -/
def lamNeCheck (R : InputRead) (r : TermSteps) : Bool :=
  match inputLams R.query, queryShape (queryOf r.query) with
  | some (x1, b1, x2, b2), some s =>
    match lin x1 b1, lin x2 b2 with
    | some L1, some L2 =>
      R.vars.isEmpty && varsShape s (varsOf (sigsR r) r.query) &&
        decide ([s.y1, s.y2, s.d, s.w].Nodup) && decide (s.ya ∈ [s.y1, s.y2]) &&
        decide (s.yb ∈ [s.y1, s.y2]) && s.ya != s.yb && (freeSigs r).all (freeOk s) &&
        r.equations.all (fun e => (sigOf e).name != s.f &&
          !((freeSigs r).map Sig.name).contains (sigOf e).name) &&
        r.lambdas.all (lamOk (dataOf r) (sigsR r) s L1 L2) &&
        (witsOf r (dataOf r) (sigsR r) (varsOf (sigsR r) r.query)).all
          (witOk s ((freeSigs r).map Sig.name)) &&
        reachedCheckU r [] [] false [] r.lambdas
    | _, _ => false
  | _, _ => false

/-! ## The theorem -/

theorem hasV_int {D : List Data} {v : Value} (h : HasV D v .IntegerType) : ∃ i, v = .IntV i := by
  cases v <;> simp [HasV] at h ⊢

theorem hasVs_int2 {D : List Data} {vs : List Value}
    (h : List.Forall₂ (HasV D) vs [.IntegerType, .IntegerType]) :
    ∃ c i, vs = [.IntV c, .IntV i] := by
  match vs, h with
  | [a, b], .cons ha (.cons hb .nil) =>
    obtain ⟨c, rfl⟩ := hasV_int ha
    obtain ⟨i, rfl⟩ := hasV_int hb
    exact ⟨c, i, rfl⟩

theorem fcall_lt {G : Graph} {O : Oracle} {P : Program} {n : Int} {f : Id} {vs : List Value}
    {v : Value} (h : fcall G O P n f [] [] vs = .Ok v) : ¬ n ≤ 0 := fun hn => by
  rw [fcall_zero hn] at h; cases h

/-- The input has no solution: where the check holds of an input whose only constraint is that
two lambdas differ and of the certificate, no values of its variables make the constraint
evaluate to `true`, whatever the interpretations of its uninterpreted functions. -/
theorem no_input_solution_lamNe {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked) (hr : termSteps checked = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {R : InputRead}
    (_hR : readInput certificate = .ok R) (h : lamNeCheck R r = true) :
    ∀ (is : List Interpretation) vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is vs hsol
  unfold lamNeCheck at h
  split at h
  case h_2 => cases h
  rename_i x1 b1 x2 b2 s hin hqs
  split at h
  case h_2 => cases h
  rename_i L1 L2 hl1 hl2
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    Bool.not_eq_true', List.contains_eq_any_beq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hΓ⟩, hnd⟩, hya⟩, hyb⟩, hab⟩, hfree⟩, heqs⟩, hlams⟩, hwits⟩,
    hreached⟩ := h
  have hΓ := varsShape_spec hΓ
  obtain ⟨ta, tb, hq⟩ := queryShape_spec hqs
  obtain ⟨i, hi⟩ := input_differ hO (R := { R with interps := is }) (inputLams_spec hin) hl1 hl2
    vs hsol
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hD := dataOk_of_check hsrc'.1.1.1.1
  let fails := (freeSigs r).map Sig.name
  let G := graph s.f fails L1 L2
  have hGf : G s.f = some (gdyn L1 L2) := by simp [G, graph]
  have hGfail : ∀ n, n ≠ s.f → n ∈ fails → G n = some (fun _ => .Ok (.BoolV false)) :=
    fun n h1 h2 => by simp [G, graph, h1, h2]
  have hl := lookups hnd i
  have h12 : s.y2 ≠ s.y1 := by intro h; simp [h] at hnd
  let P := programWithR (dataOf r) [] r.equations []
  have hns := no_solution_of_reachedA (G := G) (extra := []) sound hO hty hAccept hr hcheck htrust hsrc
    hreached
    (fun e he => by
      obtain ⟨h1, h2⟩ := heqs e he
      simp only [G, graph, h1, ite_false]
      split
      · rename_i hm
        rw [List.any_eq_true.mpr ⟨_, hm, beq_self_eq_true _⟩] at h2
        cases h2
      · rfl)
    (fun sg hsg => by
      refine Or.inr ?_
      have hok := hfree sg hsg
      unfold freeOk at hok
      split at hok
      · rename_i hname
        refine ⟨gdyn L1 L2, by rw [hname]; exact hGf, ?_⟩
        split at hok
        · rename_i hps hret
          rw [hps, hret]
          intro vs v hvs hv
          obtain ⟨c, j, rfl⟩ := hasVs_int2 hvs
          refine ⟨?_, fun vs' v' hvs' htr hv' => ?_⟩
          · simp only [gdyn] at hv
            split at hv
            · cases hv; trivial
            · split at hv
              · cases hv; trivial
              · cases hv
          · obtain ⟨c', j', rfl⟩ := hasVs_int2 hvs'
            simp only [List.map, trV, List.cons.injEq, Smtm.SmtValue.Numeral.injEq, and_true] at htr
            obtain ⟨rfl, rfl⟩ := htr
            rw [hv] at hv'
            cases hv'
            rfl
        · cases hok
      · rename_i hname
        refine ⟨_, hGfail _ hname (List.mem_map_of_mem hsg), ?_⟩
        split at hok
        · rename_i hret
          rw [hret]
          intro vs v _ hv
          cases hv
          exact ⟨trivial, fun _ _ _ _ hv' => by cases hv'; rfl⟩
        · cases hok)
    (fun _ he => by cases he) (vals i) (fun h => by cases h)
    (fun _ _ => raOk_nil _ _ _ _ _ _)
  have hbs : ∀ bs, bind_all ((varsOf (sigsR r) r.query).map Prod.fst) (vals i) = .Ok bs →
      bs = binds s i := by
    intro bs hb
    rw [hΓ] at hb
    simp only [List.map] at hb
    rw [bind_vals] at hb
    cases hb
    rfl
  have h1 : ¬ (1 : Int) ≤ 0 := by decide
  apply hns
  · -- the equations of the applications of the lambdas are those of the dispatch function
    intro bs hb e he
    rw [hbs bs hb]
    have hok := hlams e he
    simp only [lamOk, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hok
    obtain ⟨⟨⟨hname, heq⟩, sg, hsg, ⟨hsn, hsp⟩, hsr⟩, hm⟩ := hok
    have heq' := heq
    simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq] at heq'
    obtain ⟨⟨⟨hp, ht⟩, hk⟩, hi'⟩ := heq'
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    split at hm
    case h_2 => cases hm
    rename_i y p hps
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.all_eq_true] at hm
    obtain ⟨⟨hpy, hfr⟩, hcase⟩ := hm
    refine ⟨⟨sg, hsg, hsn, Inox.Input.tysEq_eq hsp, Inox.Input.tyEq_eq hsr⟩, ?_, ?_, ?_, hp, ht,
      ?_⟩
    · rw [hps]
      simp [Ne.symm hpy]
    · rw [hps]
      intro q hq s' hs'
      have := hfr s' hs'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact fun h => this.1 h.symm
      · exact fun h => this.2 h.symm
    · rw [kind_spec hk]
      exact infer_sound hD _ _ _ k (hi'.trans hk)
    intro x A _ hhead
    rw [hp, hps] at hhead
    simp only [ptys, List.map, List.head?, Option.mem_def, Option.some.injEq,
      Prod.mk.injEq] at hhead
    have hxy : x = y := (nm_inj hhead.1).symm
    subst hxy
    have hyin : x ∈ [s.y1, s.y2] := by
      rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    refine ⟨_, lookup_code hnd i hyin, ?_⟩
    intro n vs v hvs hhd hcall bs' hbs'
    rw [hps] at hvs hbs'
    obtain ⟨c, j, rfl⟩ := hasVs_int2 hvs
    simp only [List.head?, Option.map, trV, Option.some.injEq,
      Smtm.SmtValue.Numeral.injEq] at hhd
    subst hhd
    have hn := fcall_lt hcall
    rw [hname, fcall_graph hGf hn] at hcall
    simp only [List.map, bind_all] at hbs'
    cases hbs'
    have hlp : lookup_var (env_vars (Env.Env (bind_types [] [] [])
        [.Binding x (.IntV (code s x)), .Binding p (.IntV j)])) p = .Ok (.IntV j) := by
      simp [env_vars, lookup_var, hpy]
    rcases hcase with ⟨rfl, hL⟩ | ⟨rfl, hL⟩
    · simp only [gdyn, code, ite_true] at hcall
      cases hcall
      exact ⟨0, _, feval_lin hlp _ _ hL, rfl⟩
    · simp only [gdyn, code, h12, ite_false] at hcall
      cases hcall
      exact ⟨0, _, feval_lin hlp _ _ hL, rfl⟩
  · -- the functions of failures answer `false`
    intro bs hb _
    rw [hbs bs hb]
    intro F hF sg _ hFs e he x hx _
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hF
    have hname : sg.name = w.1.name := (nm_inj (uconst_inj hFs)).symm
    have hok := hwits w hw
    simp only [witOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hok
    obtain ⟨⟨⟨⟨⟨hne, hmem⟩, _⟩, _⟩, _⟩, _⟩ := hok
    rw [hΓ] at hx
    obtain ⟨c, hc⟩ := lookup_names i (by simpa using mem_of_lookup hx)
    refine ⟨c, hc, fun ws _ => ⟨⟨1, false, ?_⟩, fun n b hn bs' hbs' => ⟨fun hb => ?_, ?_⟩⟩⟩
    · rw [hname, fcall_graph (hGfail _ hne hmem) h1]
    · exfalso
      subst hb
      have hn' := fcall_lt hn
      rw [hname, fcall_graph (hGfail _ hne hmem) hn'] at hn
      cases hn
    · intro htyped _
      have hok := hlams e he
      simp only [lamOk, Bool.and_eq_true] at hok
      have hm := hok.2
      split at hm
      case h_2 => cases hm
      rename_i y p hps
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq, List.all_eq_true] at hm
      obtain ⟨⟨hpy, _⟩, hcase⟩ := hm
      rw [hps] at htyped hbs'
      obtain ⟨c', j, hcw⟩ := hasVs_int2 htyped
      rw [hcw] at hbs'
      simp only [List.map, bind_all] at hbs'
      cases hbs'
      have hlp : lookup_var (env_vars (Env.Env (bind_types [] [] [])
          [.Binding y (.IntV c'), .Binding p (.IntV j)])) p = .Ok (.IntV j) := by
        simp [env_vars, lookup_var, hpy]
      rcases hcase with ⟨_, hL⟩ | ⟨_, hL⟩
      · exact ⟨0, _, feval_lin hlp _ _ hL⟩
      · exact ⟨0, _, feval_lin hlp _ _ hL⟩
  · -- the witnesses hold
    intro bs hb _
    rw [hbs bs hb]
    intro w hw
    have hok := hwits w hw
    simp only [witOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem,
      List.all_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨hne, hmem⟩, ha⟩, hb'⟩, hqs⟩, hd⟩ := hok
    obtain ⟨ca, hca⟩ := lookup_names i ha
    obtain ⟨cb, hcb⟩ := lookup_names i hb'
    obtain ⟨cs, hcs⟩ := lookups_all i _ hqs
    refine ⟨ca, cb, cs, .BoolV true, 1, false, false, hca, hcb, hcs, ?_, ?_, ?_,
      fun _ => Or.inr ⟨rfl, rfl, rfl⟩⟩
    · rw [hd]
      exact hl.2.2.1
    · rw [fcall_graph (hGfail _ hne hmem) h1]
    · rw [fcall_graph (hGfail _ hne hmem) h1]
  · -- the values make the query true
    refine ⟨?_, binds s i, ?_, ?_⟩
    · rw [hΓ]
      simp [vals, HasV]
    · rw [hΓ]
      exact bind_vals s i
    · rw [hq]
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · refine ⟨1, ?_⟩
        simp [feval, feval_bool, env_vars, hl.1, hl.2.1, hO.value_eq]
      · refine ⟨1, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hya hyb
        rcases hya with ha | ha <;> rcases hyb with hb | hb
        · exact absurd (ha.trans hb.symm) hab
        · simp [feval, feval_bool, feval_list, env_vars, ha, hb, hl.1, hl.2.1, hl.2.2.1,
            hl.2.2.2, fcall_graph hGf h1, gdyn, hO.value_eq, hi]
        · simp [feval, feval_bool, feval_list, env_vars, ha, hb, hl.1, hl.2.1, hl.2.2.1,
            hl.2.2.2, fcall_graph hGf h1, gdyn, hO.value_eq, Ne.symm hi]
        · exact absurd (ha.trans hb.symm) hab

end Inox.LamInput
