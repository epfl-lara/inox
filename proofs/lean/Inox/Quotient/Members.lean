/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Admits
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Unordered pairs satisfy the solver's assumption

The program has the unordered pairs of integers, a quotient of ordered pairs, with two members: the
sum of a pair, and a choice of one of two values of any type by whether the pair holds the same
integer twice. A function outside the quotient calls the sum, and the constraints call these
functions on a variable and on a pair that is built, and read a map at the sum of a pair. All that
`quotientAssumption_of` asks holds of it (`assumption`), so what it asks doesn't conflict: the
laws of the members, the check of the bodies and the constraints, and the discipline of the
function values. The oracle admits no other closures than those of literals in this program.
-/

namespace Inox.Quotient.Members
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-- The type of the unordered pairs. -/
abbrev Q : Ty := .ADTType "Q" []
/-- The type of the ordered pairs, their representations. -/
abbrev R : Ty := .ADTType "R" []

/-- The components of a variable. -/
def fst (x : Id) : Expr := .ADTSelector (.Variable x) "a"
def snd (x : Id) : Expr := .ADTSelector (.Variable x) "b"

/-- The ordered pairs are the same up to their order. -/
def eqvBody : Expr :=
  .Or [.And [.Equals (fst "x") (fst "y"), .Equals (snd "x") (snd "y")],
    .And [.Equals (fst "x") (snd "y"), .Equals (snd "x") (fst "y")]]

def sumBody : Expr := .Plus (fst "p") (snd "p")
def pickBody : Expr := .IfExpr (.Equals (fst "p") (snd "p")) (.Variable "x") (.Variable "y")
def incBody : Expr :=
  .Plus (.FunctionInvocation "sum" [] [.FunctionInvocation "rep" [] [.Variable "q"]])
    (.IntegerLiteral 1)

def prog : Program := .Program
  [.FunDef "eqv" [] ["x", "y"] [R, R] .BooleanType eqvBody,
    .FunDef "rep" [] ["q"] [Q] R (.ADTSelector (.Variable "q") "rep"),
    .FunDef "sum" [] ["p"] [R] .IntegerType sumBody,
    .FunDef "pick" ["T"] ["p", "x", "y"] [R, .TypeParameter "T", .TypeParameter "T"]
      (.TypeParameter "T") pickBody,
    .FunDef "inc" [] ["q"] [Q] .IntegerType incBody]
  [.Constructor "abs" "Q" [.Param "rep" R],
    .Constructor "pair" "R" [.Param "a" .IntegerType, .Param "b" .IntegerType]]
  [.Sort "Q" [] none (some "eqv"), .Sort "R" [] none none] [] .NoFunctionEquality .TotalFunctions

/-- The variables of the constraints: a pair, and a map of integers. -/
def vars : List (Id × Ty) := [("q", Q), ("m", .MapType .IntegerType .IntegerType)]

def repQ : Expr := .FunctionInvocation "rep" [] [.Variable "q"]

/-- The constraints `inc(q) == sum(q) + 1`, `pick(q, 1, 2) == 1`, `m(sum(q)) == sum(q)` and
`sum({1, 2}) == 3`. -/
def constraints : List Expr := [
  .Equals (.FunctionInvocation "inc" [] [.Variable "q"])
    (.Plus (.FunctionInvocation "sum" [] [repQ]) (.IntegerLiteral 1)),
  .Equals (.FunctionInvocation "pick" [.IntegerType] [repQ, .IntegerLiteral 1, .IntegerLiteral 2])
    (.IntegerLiteral 1),
  .Equals (.MapApply (.Variable "m") (.FunctionInvocation "sum" [] [repQ]))
    (.FunctionInvocation "sum" [] [repQ]),
  .Equals (.FunctionInvocation "sum" [] [.FunctionInvocation "rep" []
    [.ADT "abs" [] [.ADT "pair" [] [.IntegerLiteral 1, .IntegerLiteral 2]]]]) (.IntegerLiteral 3)]

/-- The sorts whose values are compared. -/
def E (_ : Bool) (s : Id) : Bool := s == "Q" || s == "R"

/-- The functions that are answered by their results, at their type arguments. -/
def A (f : Id) : Option (List Ty) :=
  if f = "sum" ∨ f = "inc" then some [] else if f = "pick" then some [.IntegerType] else none

abbrev shQ : ST := .sh (.adt "Q" [])
abbrev shR : ST := .sh (.adt "R" [])
abbrev rep : ST := .rep "eqv" []

/-- The type environment of the body of a function. -/
def tyEnv (f : Id) : List TypeBinding :=
  if f = "pick" then [.TypeBinding "T" .IntegerType []] else []

/-- The types of the members, on representations. -/
inductive Law : Id → List ST → ST → Prop where
  | sum : Law "sum" [rep] .int
  | pick : Law "pick" [rep, .int, .int] .int

/-- The types at which bodies are checked. -/
inductive Body : Id → List ST → ST → Prop where
  | sum : Body "sum" [shR] .int
  | pick : Body "pick" [shR, .int, .int] .int
  | inc : Body "inc" [shQ] .int

theorem Law.ne {f : Id} {Ts : List ST} {U : ST} (h : Law f Ts U) : f ≠ "rep" := by
  cases h <;> simp

theorem Body.ne {f : Id} {Ts : List ST} {U : ST} (h : Body f Ts U) : f ≠ "rep" := by
  cases h <;> simp

/-- The rules of the check. -/
def D (O : Oracle) : Rules where
  F := fieldShapes prog
  FT c θ := (fieldTys prog c θ).map (stA E)
  RepT _ _ _ := False
  Body f tys Ts U := Body f Ts U ∧ SameTys O tys (tyEnv f)
  Law f tys Ts U := Law f Ts U ∧ SameTys O tys (tyEnv f)
  CLaw c θ g Ts := c = "pair" ∧ θ = [] ∧ g = "eqv" ∧ Ts = [.int, .int]
  Con _ _ := False
  Int _ _ _ _ := False
  Bnd _ _ _ _ := False
  Ext _ := False
  Cap _ := False
  Exp _ _ _ := False

/-- An ordered pair. -/
def pair (a b : Int) : Value := .ADTV "pair" [] [.IntV a, .IntV b]

/-! ## The definitions of the program -/

theorem eq_abs {c f : Id} (h : sort_equality prog c = some f) : c = "abs" ∧ f = "eqv" := by
  by_cases e : c = "abs"
  · subst e; simp [sort_equality, prog, lookup_ctor, lookup_sort] at h; exact ⟨rfl, h.symm⟩
  · by_cases e' : c = "pair"
    · subst e'; simp [sort_equality, prog, lookup_ctor, lookup_sort] at h
    · simp [sort_equality, prog, lookup_ctor, e, e'] at h

theorem abs_eq : sort_equality prog "abs" = some "eqv" := by
  simp [sort_equality, prog, lookup_ctor, lookup_sort]
theorem abs_sort : ctorSort prog "abs" = some "Q" := by simp [ctorSort, prog, lookup_ctor]
theorem pair_eq : sort_equality prog "pair" = none := by
  simp [sort_equality, prog, lookup_ctor, lookup_sort]
theorem pair_sort : ctorSort prog "pair" = some "R" := by simp [ctorSort, prog, lookup_ctor]

theorem of_sort {c s : Id} (h : ctorSort prog c = some s) :
    (c = "abs" ∧ s = "Q") ∨ (c = "pair" ∧ s = "R") := by
  by_cases e : c = "abs"
  · subst e; rw [abs_sort] at h; cases h; exact .inl ⟨rfl, rfl⟩
  · by_cases e' : c = "pair"
    · subst e'; rw [pair_sort] at h; cases h; exact .inr ⟨rfl, rfl⟩
    · simp [ctorSort, prog, lookup_ctor, e, e'] at h

theorem fields_abs (θ : List Ty) : fieldTys prog "abs" θ = some [R] := by
  simp [fieldTys, prog, lookup_ctor, lookup_sort, param_types, resolveA, resolveT, erase_all, erase]
theorem fields_pair (θ : List Ty) : fieldTys prog "pair" θ = some [.IntegerType, .IntegerType] := by
  simp [fieldTys, prog, lookup_ctor, lookup_sort, param_types, resolveA, resolveT, erase_all, erase]

theorem fun_sum : lookup_fun (funs prog) "sum" =
    .Ok (.FunDef "sum" [] ["p"] [R] .IntegerType sumBody) := by
  simp [funs, prog, lookup_fun]
theorem fun_pick : lookup_fun (funs prog) "pick" = .Ok (.FunDef "pick" ["T"] ["p", "x", "y"]
    [R, .TypeParameter "T", .TypeParameter "T"] (.TypeParameter "T") pickBody) := by
  simp [funs, prog, lookup_fun]
theorem fun_inc : lookup_fun (funs prog) "inc" =
    .Ok (.FunDef "inc" [] ["q"] [Q] .IntegerType incBody) := by
  simp [funs, prog, lookup_fun]

theorem isRep : IsRep prog "rep" := ⟨"abs", "abs", "Q", R,
  by simp [sort_equality, lookup_ctor, lookup_sort], by simp [lookup_ctor]⟩

theorem read_isRead : readFn prog "rep" = some "rep" := by
  have h := isRep
  rw [prog] at h ⊢
  simp [readFn, lookup_fun, h]

theorem read_only {f sel : Id} (h : readFn prog f = some sel) : f = "rep" := by
  by_cases e : f = "rep"
  · exact e
  · rw [prog] at h
    simp only [readFn] at h
    split at h <;> try cases h
    next hf =>
    simp only [lookup_fun] at hf
    repeat' split at hf
    all_goals cases hf

/-! ## Evaluation -/

section
variable {O : Oracle} (hO : O.Sound)
include hO

theorem int_eq (n a b : Int) : O.value_eq prog n (.IntV a) (.IntV b) = .Ok (decide (a = b)) := by
  rw [ve_base hO.toSoundRest (k := .int) rfl rfl]; simp

theorem eqv_call {n : Int} (hn : 0 < n) (tps : List Ty) (a b c d : Int) :
    call O prog false n "eqv" tps [] [pair a b, pair c d] =
      .Ok (.BoolV (decide ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))) := by
  have hv := fun m a b => int_eq hO m a b
  rw [prog] at hv ⊢
  simp only [eqvBody, fst, snd] at hv
  rw [call]
  simp only [show ¬ n ≤ 0 by omega, dite_false, lookup_fun, bind_all, dite_true]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> by_cases h3 : a = d <;> by_cases h4 : b = c <;>
    simp [eqvBody, fst, snd, pair, eval, eval_bool, eval_or, eval_and, lookup_var, env_vars, hv,
      lookup_ctor, select_field, h1, h2, h3, h4] <;>
    by_cases h5 : c = d <;> first | omega | simp [h5, Ne.symm h5]

omit hO in
theorem sum_call {n : Int} (hn : 0 < n) (tps : List Ty) (tys : List TypeBinding) (a b : Int) :
    fcall noGraph O prog n "sum" tps tys [pair a b] = .Ok (.IntV (a + b)) := by
  rw [prog, fcallA]
  simp [show ¬ n ≤ 0 by omega, lookup_fun, bind_all, sumBody, fst, snd, pair, fevalA, arith_plus,
    env_vars, lookup_var, lookup_ctor, select_field]

theorem pick_call {n : Int} (hn : 0 < n) (tps : List Ty) (tys : List TypeBinding) (a b : Int)
    (x y : Value) : fcall noGraph O prog n "pick" tps tys [pair a b, x, y] =
      .Ok (if a = b then x else y) := by
  have hv := fun m a b => int_eq hO m a b
  rw [prog] at hv ⊢
  simp only [pickBody, fst, snd] at hv
  rw [fcallA]
  by_cases h : a = b <;>
  simp [show ¬ n ≤ 0 by omega, lookup_fun, bind_all, pickBody, fst, snd, pair, fevalA,
    feval_boolA, env_vars, lookup_var, lookup_ctor, select_field, hv, h]

omit hO in
theorem call_pos {n : Int} {f : Id} {tps : List Ty} {tys : List TypeBinding} {vs : List Value}
    {v : Value} (h : fcall noGraph O prog n f tps tys vs = .Ok v) : 0 < n := by
  rcases Int.lt_or_le 0 n with hn | hn
  · exact hn
  · rw [fcallA] at h; simp [hn] at h

/-! ## The representations -/

variable {P0 : Program} (hT : O.TypingWF P0)

include hT in
/-- The representations are ordered pairs of integers. -/
theorem rep_pair {f : Id} {tps : List Ty} {x : Value} (h : TypedRep (CmpArgs E) O prog f tps x) :
    ∃ a b, x = pair a b := by
  obtain ⟨-, c, env, s, args, h1, h2⟩ := h
  cases (eq_abs h1).1
  have h3 := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) h2
  rw [resolveT, erase] at h3
  generalize erase_all (resolveA (env_types env) args) = θ at h3
  have int : ∀ {v}, HasE O prog .IntegerType v → ∃ a, v = .IntV a := by
    intro v h
    cases h with
    | prim h => cases v <;> simp [prim_has_type] at h; exact ⟨_, rfl⟩
  cases h3 with
  | prim h => simp [prim_has_type] at h
  | adt _ hf _ he _ =>
    rw [fields_abs] at hf; cases hf
    have h4 := he (x, R) (by simp)
    cases h4 with
    | prim h => simp [prim_has_type] at h
    | @adt _ c _ ts vs hs hf hl he _ =>
      rcases of_sort hs with ⟨-, e⟩ | ⟨rfl, -⟩
      · simp at e
      rw [fields_pair] at hf; cases hf
      match vs, hl with
      | [v, w], _ =>
        obtain ⟨a, rfl⟩ := int (he (v, .IntegerType) (by simp))
        obtain ⟨b, rfl⟩ := int (he (w, .IntegerType) (by simp))
        exact ⟨a, b, rfl⟩

include hT in
/-- Ordered pairs of integers are representations. -/
theorem pair_rep (a b : Int) : TypedRep (CmpArgs E) O prog "eqv" [] (pair a b) := by
  have det : ∀ {q : Question}, (∀ qa : Question → Bool,
      (∀ r, O.DetC QEquiv.SQ r true → qa r = true) → O.rhsWith qa q = true) →
        O.DetC QEquiv.SQ q true := fun h =>
    .closed ⟨fun r γ => O.DetC QEquiv.SQ r true ∧ γ = true, fun _ _ ⟨h, e⟩ => e ▸ h,
      fun _ _ _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ => h1.trans h2.symm,
      fun qa _ hq => h qa fun r hr => hq r true ⟨hr, rfl⟩⟩
  have h0 : ∀ env, O.DetC QEquiv.SQ (.params_have_types prog env [] []) true := fun env =>
    det fun _ _ => by simp [Oracle.rhsWith]
  have h1 : ∀ env z, O.DetC QEquiv.SQ (.has_type prog env (.IntV z) .IntegerType) true :=
    fun env z => det fun _ _ => by simp [Oracle.rhsWith, prim_has_type]
  have h2 : ∀ env x z, O.DetC QEquiv.SQ
      (.params_have_types prog env [.IntV z] [.Param x .IntegerType]) true := fun env x z =>
    det fun qa hq => by simp [Oracle.rhsWith, hq _ (h1 _ z), hq _ (h0 _)]
  have h3 : ∀ env, O.DetC QEquiv.SQ (.params_have_types prog env [.IntV a, .IntV b]
      [.Param "a" .IntegerType, .Param "b" .IntegerType]) true := fun env =>
    det fun qa hq => by simp [Oracle.rhsWith, hq _ (h1 _ a), hq _ (h2 _ "b" b)]
  have h4 : ∀ env, O.DetC QEquiv.SQ (.has_type prog env (pair a b) R) true := fun env => by
    refine det fun qa hq => ?_
    have := fun env => hq _ (h3 env)
    simp only [prog] at this
    simp [Oracle.rhsWith, pair, prog, lookup_ctor, lookup_sort, hO.resolve_all, this]
  have h5 : ∀ env, O.DetC QEquiv.SQ
      (.params_have_types prog env [pair a b] [.Param "rep" R]) true := fun env =>
    det fun qa hq => by simp [Oracle.rhsWith, hq _ (h4 _), hq _ (h0 _)]
  have h6 : ∀ env, O.DetC QEquiv.SQ (.has_type prog env (.ADTV "abs" [] [pair a b]) Q) true :=
    fun env => by
      refine det fun qa hq => ?_
      have := fun env => hq _ (h5 env)
      simp only [prog] at this
      simp [Oracle.rhsWith, prog, lookup_ctor, lookup_sort, hO.resolve_all, this]
  exact ⟨rfl, "abs", .Env [] [], "Q", [], abs_eq, hT.detC _ _ (h6 _)⟩

include hT in
theorem laws : Laws O prog (TypedRep (CmpArgs E) O prog) where
  total c f tps x y h hx hy := by
    obtain ⟨-, rfl⟩ := eq_abs h
    obtain ⟨a, b, rfl⟩ := rep_pair hO hT hx
    obtain ⟨c, d, rfl⟩ := rep_pair hO hT hy
    exact ⟨1, _, eqv_call hO (by omega) _ _ _ _ _⟩
  refl c f tps x h hx := by
    obtain ⟨-, rfl⟩ := eq_abs h
    obtain ⟨a, b, rfl⟩ := rep_pair hO hT hx
    exact ⟨1, by rw [eqv_call hO (by omega)]; simp⟩
  symm c f tps x y n h hx hy e := by
    obtain ⟨-, rfl⟩ := eq_abs h
    obtain ⟨a, b, rfl⟩ := rep_pair hO hT hx
    obtain ⟨c, d, rfl⟩ := rep_pair hO hT hy
    refine ⟨1, ?_⟩
    rcases Int.lt_or_le 0 n with hn | hn
    · rw [eqv_call hO hn] at e
      rw [eqv_call hO (by omega)]
      simp only [Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq] at e ⊢
      omega
    · rw [call] at e; simp [hn] at e
  trans c f tps x y z n m h hx hy hz e e' := by
    obtain ⟨-, rfl⟩ := eq_abs h
    obtain ⟨a, b, rfl⟩ := rep_pair hO hT hx
    obtain ⟨c, d, rfl⟩ := rep_pair hO hT hy
    obtain ⟨a', b', rfl⟩ := rep_pair hO hT hz
    refine ⟨1, ?_⟩
    rcases Int.lt_or_le 0 n with hn | hn
    · rcases Int.lt_or_le 0 m with hm | hm
      · rw [eqv_call hO hn] at e
        rw [eqv_call hO hm] at e'
        rw [eqv_call hO (by omega)]
        simp only [Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq] at e e' ⊢
        omega
      · rw [call] at e'; simp [hm] at e'
    · rw [call] at e; simp [hn] at e

include hT in
theorem equal {c f : Id} {tps : List Ty} {x y : Value} (h : sort_equality prog c = some f)
    (hx : TypedRep (CmpArgs E) O prog f tps x) (hy : TypedRep (CmpArgs E) O prog f tps y) (e : Veq O prog x y true) :
    ∃ n, call O prog false n f tps [] [x, y] = .Ok (.BoolV true) := by
  obtain ⟨-, rfl⟩ := eq_abs h
  obtain ⟨a, b, rfl⟩ := rep_pair hO hT hx
  obtain ⟨c, d, rfl⟩ := rep_pair hO hT hy
  obtain ⟨n, hn⟩ := e.at
  refine ⟨1, ?_⟩
  rw [eqv_call hO (by omega)]
  rw [pair, pair, ve_adt_none hO.toSoundRest pair_eq] at hn
  have hv := fun m a b => int_eq hO m a b
  by_cases h1 : a = c <;> by_cases h2 : b = d <;>
    simp [hO.values_eq, hv, h1, h2] at hn ⊢

include hT in
/-- Two representations of one unordered pair. -/
theorem repR_pair {x y : Value} (h : RepR O prog (TypedRep (CmpArgs E) O prog) "eqv" [] x y) :
    ∃ a b c d, x = pair a b ∧ y = pair c d ∧ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  obtain ⟨hx, hy, n, e⟩ := h
  obtain ⟨a, b, rfl⟩ := rep_pair hO hT hx
  obtain ⟨c, d, rfl⟩ := rep_pair hO hT hy
  refine ⟨a, b, c, d, rfl, rfl, ?_⟩
  rcases Int.lt_or_le 0 n with hn | hn
  · rw [eqv_call hO hn] at e
    simpa using e
  · rw [call] at e; simp [hn] at e

/-! ## The laws of the members -/

local notation "Rl" => Inox.Quotient.R (D O) O prog (TypedRep (CmpArgs E) O prog) (SameTys O)
local notation "RLl" => Inox.Quotient.RL (D O) O prog (TypedRep (CmpArgs E) O prog) (SameTys O)

include hT in
/-- What the members give on related arguments, which they have one on whatever the pair. -/
theorem member {f : Id} {Ts : List ST} {U : ST} {n : Int} {tps tps' : List Ty}
    {tys tys' : List TypeBinding} {vs vs' : List Value} {v : Value} (hL : Law f Ts U)
    (hr : RLl Ts vs vs') (h : fcall noGraph O prog n f tps tys vs = .Ok v) :
    ∃ w, (∀ m, 0 < m → fcall noGraph O prog m f tps' tys' vs' = .Ok w) ∧ Rl U v w := by
  have hn := call_pos h
  have int : ∀ z, Rl .int (.IntV z) (.IntV z) := fun z => (r_base hO).2 ⟨rfl, rfl, rfl⟩
  cases hL with
  | sum =>
    cases hr with | cons h1 hr =>
    cases hr
    obtain ⟨a, b, c, d, rfl, rfl, e⟩ := repR_pair hO hT (r_rep.1 h1)
    rw [sum_call hn] at h; cases h
    refine ⟨_, fun m hm => sum_call hm _ _ _ _, ?_⟩
    have : a + b = c + d := by omega
    rw [this]; exact int _
  | pick =>
    cases hr with | cons h1 hr =>
    cases hr with | cons h2 hr =>
    cases hr with | cons h3 hr =>
    cases hr
    obtain ⟨a, b, c, d, rfl, rfl, e⟩ := repR_pair hO hT (r_rep.1 h1)
    rw [pick_call hO hn] at h; cases h
    refine ⟨_, fun m hm => pick_call hO hm _ _ _ _ _ _, ?_⟩
    by_cases e' : a = b
    · rw [ite_eq_left e', ite_eq_left (by omega : c = d)]; exact h2
    · rw [ite_eq_right e', ite_eq_right (by omega : ¬ c = d)]; exact h3

omit hO in
theorem noInv {tys : List TypeBinding} {c : Id} {tps : List Ty} {T : ST} :
    InvOk (D O) prog tys c tps T := by
  intro k s fs n tparams inv eq _ hs
  simp only [sorts, prog, lookup_sort] at hs
  split at hs
  · cases hs
  · split at hs <;> cases hs

omit hO in
theorem cmpR : CmpSort (D O) prog "R" [] := by
  intro c hc
  rcases of_sort hc with ⟨-, e⟩ | ⟨rfl, -⟩
  · simp at e
  · exact ⟨pair_eq, [.base .int, .base .int], by simp [D, fieldShapes, fields_pair, shapeA, shapeT],
      by simp [D, fields_pair, stA, stT, shapeT]⟩

omit hO in
theorem repSel : RepSel prog "Q" "rep" "eqv" := by
  intro c hc
  rcases of_sort hc with ⟨rfl, -⟩ | ⟨-, e⟩
  · exact ⟨abs_eq, "abs", R, by simp [ctors, prog, lookup_ctor]⟩
  · simp at e

omit hO in
theorem j_field {tys : List TypeBinding} {Γ : List (Id × ST)} {x sel : Id}
    (hx : look Γ x = some shR) (hs : sel = "a" ∨ sel = "b") :
    J (D O) O prog tys Γ (.ADTSelector (.Variable x) sel) .int := by
  refine .field (.adtW (.adtU (.var hx .refl) cmpR)) fun c k fs Ts U hc hk hF hU => ?_
  rcases of_sort hc with ⟨-, e⟩ | ⟨rfl, -⟩
  · simp at e
  simp [ctors, prog, lookup_ctor] at hk
  obtain ⟨-, rfl⟩ := hk
  simp [D, fields_pair, stA, stT, shapeT] at hF
  subst hF
  rcases hs with rfl | rfl <;> simp [fieldT] at hU <;> exact hU.symm

omit hO in
theorem zip1 {C : Expr → ST → Prop} {e : Expr} {T : ST} (h : C e T) :
    ∀ p ∈ [e].zip [T], C p.1 p.2 := by
  intro p hp; simp at hp; subst hp; exact h

omit hO in
theorem j_rep {tys : List TypeBinding} {Γ : List (Id × ST)} {e : Expr}
    (h : J (D O) O prog tys Γ e shQ) :
    J (D O) O prog tys Γ (.FunctionInvocation "rep" [] [e]) rep :=
  .read read_isRead h repSel

omit hO in
theorem j_sum {tys : List TypeBinding} {Γ : List (Id × ST)} {e : Expr}
    (h : J (D O) O prog tys Γ e rep) :
    J (D O) O prog tys Γ (.FunctionInvocation "sum" [] [e]) .int :=
  .call ⟨_, _, _, _, _, _, fun_sum, .inr ⟨.sum, .refl _⟩⟩ rfl (zip1 h)

omit hO in
theorem j_plus {tys : List TypeBinding} {Γ : List (Id × ST)} {a b : Expr}
    (h : J (D O) O prog tys Γ a .int) (h' : J (D O) O prog tys Γ b .int) :
    J (D O) O prog tys Γ (.Plus a b) .int := .op2 .plus h h'

omit hO in
/-- The bodies of the functions are checked. -/
theorem j_body {f g : Id} {tys : List TypeBinding} {Ts : List ST} {U : ST} {tparams params : List Id}
    {ptypes : List Ty} {r : Ty} {body : Expr} (h : Body f Ts U)
    (hf : lookup_fun (funs prog) f = .Ok (.FunDef g tparams params ptypes r body)) :
    Ts.length = params.length ∧ J (D O) O prog tys (params.zip Ts) body U := by
  cases h with
  | sum =>
    rw [fun_sum] at hf; cases hf
    exact ⟨rfl, j_plus (j_field rfl (.inl rfl)) (j_field rfl (.inr rfl))⟩
  | pick =>
    rw [fun_pick] at hf; cases hf
    exact ⟨rfl, .ite (.eq (j_field rfl (.inl rfl)) (j_field rfl (.inr rfl))) (.var rfl .refl) (.var rfl .refl)⟩
  | inc =>
    rw [fun_inc] at hf; cases hf
    exact ⟨rfl, j_plus (j_sum (j_rep (.var rfl .refl))) (.lit rfl)⟩

omit hO in
theorem inst {f : Id} {θ : List Ty} {g : Id} {tparams params : List Id} {ptypes : List Ty} {r : Ty}
    {body : Expr} (hA : A f = some θ)
    (hf : lookup_fun (funs prog) f = .Ok (.FunDef g tparams params ptypes r body)) :
    bind_types tparams θ [] = tyEnv f := by
  simp only [A] at hA
  split at hA
  · next h =>
    cases hA
    rcases h with rfl | rfl
    · rw [fun_sum] at hf; cases hf; simp [bind_types, tyEnv]
    · rw [fun_inc] at hf; cases hf; simp [bind_types, tyEnv]
  · split at hA <;> cases hA
    next h => subst h; rw [fun_pick] at hf; cases hf; simp [bind_types, tyEnv]

include hT in
/-- The program satisfies what is asked of its functions and constructors. -/
theorem checked : Checked (D O) O prog (TypedRep (CmpArgs E) O prog) (SameTys O) A where
  fnAns _ h := h.elim
  fnRes _ h := h.elim
  fnClass _ _ _ _ := id
  fnClo h := h.elim fun _ h => h.elim
  ok := {
    total := False.elim
    rept := False.elim
    tag := fun h => h.tag hO _
    bind := fun h => h.bind hO _ _
    body := fun h hf => j_body h.1 hf
    interp := False.elim
    bnd := False.elim
    ext := False.elim
    exp := False.elim
    expSel := False.elim }
  refl := .refl
  eucl := .eucl
  lawRel := by
    intro f n m tps tys tps' tys' Ts U vs vs' v w g tparams params ptypes r body _ hL _ hr hv hw
    obtain ⟨w', h, r⟩ := member hO hT (tps' := tps') (tys' := tys') hL.1 hr hv
    rw [h m (call_pos hw)] at hw; cases hw; exact r
  lawDef := by
    intro f n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body _ hL _ hr hv
    obtain ⟨w', h, _⟩ := member hO hT (tps' := tps') (tys' := tys') hL.1 hr hv
    exact ⟨1, w', h 1 (by omega)⟩
  ctorRel := by
    rintro c θ g Ts xs ys ⟨rfl, rfl, rfl, rfl⟩ hr _ _
    cases hr with | cons h1 hr =>
    cases hr with | cons h2 hr =>
    cases hr
    obtain ⟨e1, -, rfl⟩ := (r_base hO).1 h1
    obtain ⟨e2, -, rfl⟩ := (r_base hO).1 h2
    have int : ∀ {v : Value}, baseKind v = some .int → ∃ a, v = .IntV a := fun {v} h => by
      cases v <;> simp [baseKind] at h; exact ⟨_, rfl⟩
    obtain ⟨a, rfl⟩ := int e1
    obtain ⟨b, rfl⟩ := int e2
    refine ⟨pair_rep hO hT a b, pair_rep hO hT a b, 1, ?_⟩
    exact (eqv_call hO (by omega) [] a b a b).trans (by simp)
  ctorDef := by
    rintro c θ g Ts xs ys ⟨rfl, rfl, rfl, rfl⟩ _ _ k s fs n tparams inv eq _ hs
    simp only [sorts, prog, lookup_sort] at hs
    split at hs
    · cases hs
    · split at hs <;> cases hs
  sort := fun ⟨_, c, _, _, _, h, _⟩ => ⟨c, h⟩
  inv := by
    rintro c θ k s fs n tparams i eq _ _ hs
    simp only [sorts, prog, lookup_sort] at hs
    split at hs
    · cases hs
    · split at hs <;> cases hs
  noRead := by
    intro f sel h
    cases read_only h
    exact ⟨by simp [A], fun _ _ _ =>
      ⟨fun h => h.1.ne rfl, fun h => h.1.ne rfl⟩⟩
  answered h := by cases h.1 <;> simp [A]
  inst hA hf := by
    rw [inst hA hf]
    exact ⟨fun h => ⟨h.2, h.1, .refl _⟩, fun h => ⟨h.2, h.1, .refl _⟩⟩

omit hO in
theorem sortsCmp : SortsCmp E prog where
  weak _ h := h
  fields b c s tps ts hs _ _ _ hf := by
    rcases of_sort hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [fields_abs] at hf; cases hf; rfl
    · rw [fields_pair] at hf; cases hf; rfl
  one c f tps ts h hf := by
    cases (eq_abs h).1; rw [fields_abs] at hf; cases hf; rfl

theorem checks : ∀ q ∈ constraints, ∃ T : ST, T.Truthy ∧ J (D O) O prog []
    ((vars.map Prod.fst).zip ((vars.map Prod.snd).map fun t => stT E (erase (resolveT [] t))))
      q T := by
  have e : ((vars.map Prod.fst).zip ((vars.map Prod.snd).map fun t => stT E (erase (resolveT [] t))))
      = [("q", shQ), ("m", .sh (.map (keyTy (.base .int)) (.base .int) (.base .int)))] := by
    simp [vars, resolveT, resolveA, erase, erase_all, stT, E, cmpT, cmpA, shapeT]
  rw [e]
  have hq : J (D O) O prog [] [("q", shQ), ("m", .sh (.map (keyTy (.base .int)) (.base .int) (.base .int)))] repQ rep :=
    j_rep (.var rfl .refl)
  intro q h
  refine ⟨.bool, .inl rfl, ?_⟩
  simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact .eq (.call ⟨_, _, _, _, _, _, fun_inc, .inl ⟨.inc, .refl _⟩⟩ rfl (zip1 (.var rfl .refl)))
      (j_plus (j_sum hq) (.lit rfl))
  · refine .eq (.call (Ts := [rep, .int, .int]) ⟨_, _, _, _, _, _, fun_pick, .inr ⟨.pick, .refl _⟩⟩
      rfl fun p hp => ?_) (.lit rfl)
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hq
    · exact .lit rfl
    · exact .lit rfl
  · exact .eq (.mapGet (.mapU (.var rfl .refl)) (j_sum hq)) (j_sum hq)
  · refine .eq (j_sum (j_rep ?_)) (.lit rfl)
    have t : tag O [] [] = [] := by simp [tag, hO.resolve_all]
    have h1 := J.ctorR (D := D O) (O := O) (P := prog) (tys := []) (c := "pair") (tps := [])
      (Γ := [("q", shQ), ("m", .sh (.map (keyTy (.base .int)) (.base .int) (.base .int)))])
      (es := [.IntegerLiteral 1, .IntegerLiteral 2]) (g := "eqv") (Ts := [.int, .int])
      ⟨rfl, t, rfl, rfl⟩ rfl (fun p hp => by
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
          or_false] at hp
        rcases hp with rfl | rfl <;> exact .lit rfl) noInv
    have h2 := J.abs (tps := []) abs_sort abs_eq h1 noInv
    rwa [t] at h2

/-- What the solver assumes holds of the program and the constraints, for an oracle that admits
no closures in the program but those of literals. -/
theorem assumption_of (hT : O.TypingWF P0) (ha : ∀ t v, O.admits prog t v = false) :
    QuotientAssumption (TypedRep (CmpArgs E) O prog) O prog (fieldShapes prog) A vars constraints := by
  refine quotientAssumption_of (D := D O) (E := E) (Te := SameTys O) (W := fun _ _ => False)
    hO hT (laws hO hT) (fun _ _ _ h => h) (fun c f tps x y => equal hO hT)
    (discipline_of_admits .refl fun _ T v ts u _ _ h => by rw [ha] at h; cases h)
    (fun h => absurd ⟨"abs", "eqv", abs_eq⟩ h) (fun _ => checked hO hT) sortsCmp
    (fun _ _ _ _ _ h => h.elim) rfl (fun _ _ _ _ _ h => h.elim) (fun _ _ h => h) ?_
    (fun _ h => h.elim) ?_ ?_ (checks hO)
  · intro c θ Ts hf T hm
    by_cases e : c = "abs"
    · subst e; simp [D, fields_abs, stA, stT, E, cmpA] at hf
      subst hf; cases List.mem_singleton.1 hm; exact .sh _
    · by_cases e' : c = "pair"
      · subst e'; simp [D, fields_pair, stA, stT, shapeT] at hf
        subst hf; simp at hm; subst hm; exact .sh _
      · simp [D, fieldTys, prog, lookup_ctor, e, e'] at hf
  · intro f θ hA
    simp only [A] at hA
    split at hA
    · next h =>
      cases hA
      rcases h with rfl | rfl
      · refine ⟨_, _, _, _, _, _, .int, fun_sum, rfl, ?_, ⟨?_, .refl _⟩, .sh _⟩
        · simp [bind_types, resolveA, resolveT, erase_all, erase, okT, cmpT, cmpA, E]
        · simp only [bind_types, resolveA, resolveT, erase_all, erase]; exact .sum
      · refine ⟨_, _, _, _, _, _, .int, fun_inc, rfl, ?_, ⟨?_, .refl _⟩, .sh _⟩
        · simp [bind_types, resolveA, resolveT, erase_all, erase, okT, cmpT, cmpA, E]
        · simp only [bind_types, resolveA, resolveT, erase_all, erase]; exact .inc
    · split at hA <;> cases hA
      next h =>
      subst h
      refine ⟨_, _, _, _, _, _, .int, fun_pick, rfl, ?_, ⟨?_, .refl _⟩, .sh _⟩
      · simp [bind_types, resolveA, resolveT, erase_all, erase, lookup_type, okT, cmpT, cmpA, E]
      · simp [bind_types, resolveA, resolveT, erase_all, erase, lookup_type, stA, stT, E, cmpA,
          shapeT]
        exact .pick
  · intro t ht
    simp only [vars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      simp [resolveT, resolveA, erase, erase_all, okT, cmpT, cmpA, E, keyT, infKey]

end

open Classical in
/-- An oracle that admits no closures in the program but those of literals. -/
noncomputable def oracle : Oracle := admitting fun P _ _ => decide (P ≠ prog)

open Classical in
/-- What `quotientAssumption_of` asks can be satisfied by a program with members. -/
theorem assumption : QuotientAssumption (TypedRep (CmpArgs E) oracle prog) oracle prog (fieldShapes prog) A vars constraints := by
  have h0 : ∀ (t : Ty) (v : Value), (fun (P : Program) (_ : Ty) (_ : Value) => decide (P ≠ prog))
      (.Program [] [] [] [] .NoFunctionEquality .TotalFunctions) t v = true := by simp [prog]
  exact assumption_of (admitting_sound fun _ _ _ _ _ => rfl)
    (admitting_typingWF (fun _ _ _ _ _ => rfl) h0).toTypingWF fun _ _ => by
      simp [oracle, admitting_admits]

end Inox.Quotient.Members
