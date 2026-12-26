/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Truth
public import Inox.Joined.HeldExpr
public import Inox.Joined.Up
public import Inox.Scoped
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
# Typings of function witnesses at their applications

A counterexample of a quantifier over function values of a type whose result is refined, such
as `(a: Int) => {r: Int | r > a}`, is a closure that Inox gives that type. Where the body of the
quantifier applies the parameter `x` to an integer literal `n`, the generator assumes, in the
query, the predicate of the refinement of the result at that application, under the refinement
of the parameter at `n` if it is refined. These are true: the application has a value in the
body (`appArgs_ok`), which the typing of the closure refines (`piTyp_sound`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Scoped (inScope)

variable {Gs : Graph}

/-- The integer literals that `x` is applied to in `e`, where `e` evaluates them whenever it has
a value: under comparisons, arithmetic and negations. -/
def appArgs (x : Id) : Expr → List Int
  | .Application (.Variable y) [.IntegerLiteral n] => if y == x then [n] else []
  | .GreaterThan a b => appArgs x a ++ appArgs x b
  | .LessThan a b => appArgs x a ++ appArgs x b
  | .GreaterEquals a b => appArgs x a ++ appArgs x b
  | .LessEquals a b => appArgs x a ++ appArgs x b
  | .Equals a b => appArgs x a ++ appArgs x b
  | .Plus a b => appArgs x a ++ appArgs x b
  | .Minus a b => appArgs x a ++ appArgs x b
  | .Not a => appArgs x a
  | _ => []

/-- Where `e` has a value, so do the applications of `appArgs`. -/
theorem appArgs_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {x : Id} {n : Int} (e : Expr) :
    ∀ {w}, n ∈ appArgs x e → fevalA A G O P fuel env e = .Ok w →
      ∃ r, fevalA A G O P fuel env (.Application (.Variable x) [.IntegerLiteral n]) = .Ok r := by
  fun_induction appArgs x e <;> intro w hn h <;>
    try simp only [List.mem_append, List.mem_singleton, List.not_mem_nil] at hn
  all_goals first
    | (rename_i hy; simp only [beq_iff_eq] at hy; subst hn hy; exact ⟨w, h⟩)
    | (rw [fevalA] at h
       repeat' (first | (split at h <;> try cases h))
       ((try rcases hn with hn | hn) <;> first | solve_by_elim | (rename_i hb; unfold feval_boolA at hb; split at hb <;> (try cases hb); solve_by_elim)))


theorem app_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {x : Id} {v a : Value} {arg : Expr} (hx : lookup_var (env_vars env) x = .Ok v)
    (ha : fevalA A G O P fuel env arg = .Ok a) :
    fevalA A G O P fuel env (.Application (.Variable x) [arg]) = fapplyA A G O P fuel v [a] := by
  rw [fevalA]
  simp only [show fevalA A G O P fuel env (.Variable x) = .Ok v by rw [fevalA]; exact hx]
  rw [feval_listA, ha, feval_listA]

theorem lit_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {n : Int} : fevalA A G O P fuel env (.IntegerLiteral n) = .Ok (.IntV n) := by
  rw [fevalA]

/-- `q` compares the variable `a` with an integer literal, and holds where `a` is `n`. -/
def litCmp (a : Id) (n : Int) : Expr → Bool
  | .GreaterThan (.Variable b) (.IntegerLiteral m) => b == a && decide (m < n)
  | .GreaterEquals (.Variable b) (.IntegerLiteral m) => b == a && decide (m ≤ n)
  | .LessThan (.Variable b) (.IntegerLiteral m) => b == a && decide (n < m)
  | .LessEquals (.Variable b) (.IntegerLiteral m) => b == a && decide (n ≤ m)
  | _ => false

theorem litCmp_eval {O : Oracle} {P : Program} {a : Id} {n : Int} {q : Expr}
    (h : litCmp a n q = true) (fuel : Int) (tys : List TypeBinding) (vars : List Binding) :
    eval O P true fuel (.Env tys (.Binding a (.IntV n) :: vars)) q = .Ok (.BoolV true) := by
  unfold litCmp at h
  split at h <;> simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at h
  all_goals
    obtain ⟨rfl, hm⟩ := h
    simp [eval, env_vars, lookup_var, arith_lt, arith_le, hm]

theorem litCmp_feval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {a : Id} {n : Int} {q : Expr}
    (h : litCmp a n q = true) (fuel : Int) (tys : List TypeBinding) (vars : List Binding) :
    fevalA A G O P fuel (.Env tys (.Binding a (.IntV n) :: vars)) q = .Ok (.BoolV true) := by
  unfold litCmp at h
  split at h <;> simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at h
  all_goals
    obtain ⟨rfl, hm⟩ := h
    simp [fevalA, env_vars, lookup_var, arith_lt, arith_le, hm]

/-- A type of function values of one integer parameter, which may be refined, and of a refined
result: the parameter where the type is dependent, its type, and the refinement of the
result. -/
def piRef : Ty → Option (Option Id × Ty × Id × Ty × Expr)
  | .FunctionType [A] (.RefinementType r U p) => some (none, A, r, U, p)
  | .PiType [.Param a A] (.RefinementType r U p) => some (some a, A, r, U, p)
  | _ => none

theorem piRef_none {T A U : Ty} {r : Id} {p : Expr} (h : piRef T = some (none, A, r, U, p)) :
    T = .FunctionType [A] (.RefinementType r U p) := by
  unfold piRef at h; split at h <;> simp_all

theorem piRef_some {T A U : Ty} {a r : Id} {p : Expr} (h : piRef T = some (some a, A, r, U, p)) :
    T = .PiType [.Param a A] (.RefinementType r U p) := by
  unfold piRef at h; split at h <;> simp_all

/-- The predicate of the refinement of the result of `x`, at its application to `n`. -/
def piExpr (x : Id) : Option Id → Id → Expr → Int → Expr
  | none, r, p, n => .Let r (.Application (.Variable x) [.IntegerLiteral n]) p
  | some a, r, p, n =>
    .Let a (.IntegerLiteral n) (.Let r (.Application (.Variable x) [.Variable a]) p)

/-- Whether `τ` is what the typing of the application of the parameter `x` of the type `T` to
`n` is lowered to: the predicate of the refinement of its result, under that of its parameter if
it is refined, which holds at `n`. -/
def piTypCheck (S : LSig) (Γx : Id → Option (Expr × LK)) (x : Id) (T : Ty) (n : Int)
    (τ : Expr) : Bool :=
  match piRef T with
  | some (a?, A, r, _, p) =>
    !S.hasQuots && inScope (r :: a?.toList) p && a? != some x &&
    match A, τ with
    | .IntegerType, τ => lowersCheck S 1000 Γx (piExpr x a? r p n) τ .prim
    | .RefinementType a' .IntegerType q, .Implies τq τp =>
      litCmp a' n q && lowersCheck S 1000 Γx (.Let a' (.IntegerLiteral n) q) τq .prim &&
        lowersCheck S 1000 Γx (piExpr x a? r p n) τp .prim
    | _, _ => false
  | none => false

/-- Whether the conjunct `c` of the body of a quantifier of the parameter `x` of the type `T`, a
type of function values of a refined result, is lowered to `b`, under the typing of an
application of `x` in `c`. -/
def piPairCheck (S : LSig) (Γx : Id → Option (Expr × LK)) (x : Id) (T : Ty) (c b : Expr) :
    Bool :=
  match b with
  | .Implies τ b'' =>
    (appArgs x c).any (piTypCheck S Γx x T · τ) && lowersCheck S 1000 Γx c b'' .prim
  | _ => false

theorem implies_of_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {a b : Expr} {β : Bool} (ha : feval G O P f env a = .Ok (.BoolV true))
    (hb : feval G O P f env b = .Ok (.BoolV β)) :
    feval G O P f env (.Implies a b) = .Ok (.BoolV β) := by
  simp [fevalA, feval_boolA, ha, hb]

/-- A closure of a type of function values of a refined result has, on an argument of the type
of its parameter, a value that satisfies the predicate of the refinement. -/
theorem fn_ref_holds {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.Answered)
    {env : Env} {f a res : Value} {A U : Ty} {r : Id} {p : Expr} {fuel : Int}
    (hT : O.has_type Ps env f (.FunctionType [A] (.RefinementType r U p)) = true)
    (hA : O.has_type Ps env a A = true) (ha : apply O Ps true fuel f [a] = .Ok res) :
    O.holds Ps (env_bind env r res) p = true := by
  (rw [(hTW.so hO).has_type] at hT <;> try twf)
  cases f with
  | ClosureV ps b e =>
    simp only [Bool.and_eq_true] at hT
    obtain ⟨⟨-, hf⟩, -⟩ := hT
    (rw [(hTW.so hO).function_has_type] at hf <;> try twf)
    simp only [decide_eq_true_eq] at hf
    have hAs : O.have_types Ps env [a] [A] = true :=
      hTW.have_types_cons_up hO hA (hO.have_types_of_det Oracle.Det.have_types_nil)
    have := hf [a] fuel res
    simp only [ha, hAs, decide_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true] at this
    have h2 := this.2
    (rw [(hTW.so hO).has_type] at h2 <;> try twf)
    simp only [Bool.and_eq_true] at h2
    exact h2.2
  | _ => simp at hT

/-- A closure of a dependent type of function values of a refined result has, on an argument of
the type of its parameter, a value that satisfies the predicate of the refinement, where the
parameter is the argument. -/
theorem pi_ref_holds {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.Answered)
    {tys : List TypeBinding} {vars : List Binding} {f a res : Value} {A U : Ty} {y r : Id}
    {p : Expr} {fuel : Int}
    (hT : O.has_type Ps (.Env tys vars) f (.PiType [.Param y A] (.RefinementType r U p)) = true)
    (hA : O.has_type Ps (.Env tys vars) a A = true) (ha : apply O Ps true fuel f [a] = .Ok res) :
    O.holds Ps (.Env tys (.Binding r res :: .Binding y a :: vars)) p = true := by
  (rw [(hTW.so hO).has_type] at hT <;> try twf)
  cases f with
  | ClosureV ps b e =>
    simp only [Bool.and_eq_true] at hT
    obtain ⟨⟨-, hf⟩, -⟩ := hT
    (rw [(hTW.so hO).pi_has_type] at hf <;> try twf)
    simp only [decide_eq_true_eq] at hf
    have hAs : O.params_have_types Ps (.Env tys vars) [a] [.Param y A] = true :=
      hTW.params_cons_up hO hA (hO.params_of_det Oracle.Det.params_nil)
    have hbs : bind_all (param_ids [.Param y A]) [a] = .Ok [.Binding y a] := by
      simp [param_ids, bind_all]
    have := hf [a] fuel res [.Binding y a]
    simp only [ha, hAs, hbs, decide_true, Bool.not_true, Bool.false_or,
      Bool.and_true, Bool.and_eq_true] at this
    have h2 := this.2
    (rw [(hTW.so hO).has_type] at h2 <;> try twf)
    simp only [Bool.and_eq_true] at h2
    simpa [env_bind, env_types, env_vars, append_env] using h2.2
  | _ => simp at hT

section Sound
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {env' : Env}
  {tys : List TypeBinding} {vars : List Binding} {v : Value} {Γx : Id → Option (Expr × LK)}
  {x : Id}

/-- Where `x` is a closure of a type of `piRef`, applied to `n` of the type of its parameter,
the predicate of the refinement of its result holds at that application. -/
theorem piExpr_holds (hO : O.Sound) (hTW : O.TypingWF Ps) (hRH : RefsHeld O Ps)
    {T A U : Ty} {a? : Option Id} {r : Id} {p : Expr} {n fuel : Int} {r0 : Value}
    (hpr : piRef T = some (a?, A, r, U, p)) (hsc : inScope (r :: a?.toList) p = true)
    (hax : a? ≠ some x)
    (hT : O.has_type Ps (.Env tys vars) v T = true)
    (hA : O.has_type Ps (.Env tys vars) (.IntV n) A = true)
    (ha : feval noGraph O Ps fuel (.Env tys (.Binding x v :: vars))
      (.Application (.Variable x) [.IntegerLiteral n]) = .Ok r0) :
    ∃ f0 w0, feval noGraph O Ps f0 (.Env tys (.Binding x v :: vars)) (piExpr x a? r p n) =
      .Ok w0 ∧ value_holds O Ps w0 = true := by
  have hx : lookup_var (env_vars (.Env tys (.Binding x v :: vars))) x = .Ok v := by
    simp [env_vars, lookup_var]
  have haF := (Inox.FMono.feval_mono_all hO (le_max_left fuel 0) _ _).ok ha
  have hap : fapplyA (asmC noGraph O Ps) noGraph O Ps fuel v [.IntV n] = .Ok r0 := by
    rw [app_eval hx lit_eval] at ha; exact ha
  have happ := Inox.Truth.fapply_sound_guarded hO hTW hap
  cases a? with
  | none =>
    have hT' := piRef_none hpr; subst hT'
    have hh := fn_ref_holds hO hTW hT hA happ
    (rw [(hTW.so hO).holds _ _ _ (hTW.wf hh)] at hh)
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
    obtain ⟨f0, w0, hf0, hw0⟩ := hh
    have hf1 : eval O Ps true f0 (.Env tys (.Binding r r0 :: .Binding x v :: vars)) p = .Ok w0 := by
      refine (Inox.Scoped.eval_scoped hO hsc (fun y hy => ?_) w0).1
        (by simpa [env_bind] using hf0)
      simp only [Option.toList, List.mem_singleton] at hy
      subst hy; simp [lookup_var]
    have hf2 := hRH _ _ _ _ hf1
    refine ⟨max fuel f0, w0, ?_, hw0⟩
    have haF := (Inox.FMono.feval_mono_all hO (le_max_left fuel f0) _ _).ok ha
    simp only [piExpr]
    rw [fevalA, haF]
    exact (Inox.FMono.feval_mono_all hO (le_max_right fuel f0) _ _).ok
      (by simpa [env_bind] using hf2)
  | some a =>
    have hax' : a ≠ x := fun h => hax (by rw [h])
    have hT' := piRef_some hpr; subst hT'
    have hh := pi_ref_holds hO hTW hT hA happ
    (rw [(hTW.so hO).holds _ _ _ (hTW.wf hh)] at hh)
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
    obtain ⟨f0, w0, hf0, hw0⟩ := hh
    have hf1 : eval O Ps true f0
        (.Env tys (.Binding r r0 :: .Binding a (.IntV n) :: .Binding x v :: vars)) p = .Ok w0 := by
      refine (Inox.Scoped.eval_scoped hO hsc (fun y hy => ?_) w0).1 hf0
      simp only [Option.toList, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> simp [lookup_var]
    have hf2 := hRH _ _ _ _ hf1
    refine ⟨max fuel f0, w0, ?_, hw0⟩
    have haF := (Inox.FMono.feval_mono_all hO (le_max_left fuel f0) _ _).ok ha
    rw [app_eval hx lit_eval] at haF
    have hx2 : lookup_var (env_vars (env_bind (.Env tys (.Binding x v :: vars)) a (.IntV n))) x =
        .Ok v := by
      simp [env_bind, env_vars, lookup_var, Ne.symm hax']
    have hav : fevalA (asmC noGraph O Ps) noGraph O Ps (max fuel f0)
        (env_bind (.Env tys (.Binding x v :: vars)) a (.IntV n)) (.Variable a) = .Ok (.IntV n) := by
      rw [fevalA]; simp [env_bind, env_vars, lookup_var]
    simp only [piExpr]
    rw [fevalA, lit_eval]
    dsimp only
    rw [fevalA, app_eval hx2 hav, haF]
    dsimp only
    exact (Inox.FMono.feval_mono_all hO (le_max_right fuel f0) _ _).ok
      (by simpa [env_bind] using hf2)

/-- What the lowering needs of the evaluation of the predicates of refinements, those of `ok`, on
the graph `Gs`. They have the values that they have in the semantics, and the predicate of the
refinement of the result of a closure of a type of `piRef`, applied to an integer of the type of its
parameter, holds at that application, where function values are read (`fn`). Without a graph, both
follow from the typing (`refsOn_noGraph`). -/
structure RefsOn (Gs : Graph) (O : Oracle) (P : Program) (ok : Expr → Bool) (fn : Bool) : Prop where
  value : ∀ E p, ok p = true → ∀ fuel w, eval O P true fuel E p = .Ok w →
    ∃ m, feval Gs O P m E p = .Ok w
  app : ∀ {tys : List TypeBinding} {vars : List Binding} {v : Value} {x : Id} {T A U : Ty}
    {a? : Option Id} {r : Id} {p : Expr} {n fuel : Int} {r0 : Value}, fn = true →
    piRef T = some (a?, A, r, U, p) → inScope (r :: a?.toList) p = true →
    a? ≠ some x → O.has_type P (.Env tys vars) v T = true →
    O.has_type P (.Env tys vars) (.IntV n) A = true →
    feval Gs O P fuel (.Env tys (.Binding x v :: vars))
      (.Application (.Variable x) [.IntegerLiteral n]) = .Ok r0 →
    ∃ f0 w0, feval Gs O P f0 (.Env tys (.Binding x v :: vars)) (piExpr x a? r p n) = .Ok w0 ∧
      value_holds O P w0 = true

/-- The expressions of `ok` that have a value on the graph `Gs` have it without a graph. -/
def TruthOn (Gs : Graph) (O : Oracle) (P : Program) (ok : Expr → Bool) : Prop :=
  ∀ {n : Int} {env : Env} {e : Expr} {v : Value}, ok e = true →
    feval Gs O P n env e = .Ok v → feval noGraph O P n env e = .Ok v

theorem truthOn_noGraph {ok : Expr → Bool} : TruthOn noGraph O Ps ok := fun _ h => h

/-- The predicates of `ok` that evaluate to a Boolean on the graph `Gs` have its truth in the
semantics. -/
theorem TruthOn.holds {Gs : Graph} {ok : Expr → Bool} (hTr : TruthOn Gs O Ps ok) (hO : O.Sound)
    (hTW : O.TypingWF Ps) {n : Int} {env : Env} {e : Expr} {r : Bool} (he : ok e = true)
    (h : feval Gs O Ps n env e = .Ok (.BoolV r)) :
    O.WFC (.holds Ps env e) ∧ O.holds Ps env e = r :=
  Inox.Truth.ftruth_holds hO hTW (Inox.FMono.ftruth_of_bool (hTr he h))

/-- The predicates whose value on the graph of the input is their truth in the semantics: all of
them where the input has no quotients, and those that are held where it has. -/
def truthOk (S : LSig) (e : Expr) : Bool := !S.hasQuots || heldE S.heldSel S.held e

theorem refsOn_noGraph (hO : O.Sound) (hTW : O.TypingWF Ps) {ok : Expr → Bool} {fn : Bool}
    (hRH : RefsHeld O Ps) : RefsOn noGraph O Ps ok fn where
  value E p _ fuel w hw := ⟨fuel, hRH E p fuel w hw⟩
  app _ h1 h2 h3 h4 h5 h6 := piExpr_holds hO hTW hRH h1 h2 h3 h4 h5 h6

/-- What `piTypCheck` lowers the typing of an application of `x` that has a value to holds. -/
theorem piTyp_sound (hO : O.Sound) (hTW : O.TypingWF Ps) (hRH : RefsOn Gs O Ps (truthOk S) !S.hasQuots)
    (hL : ∀ e t (fl : Int) (w : Value), lowersCheck S 1000 Γx e t .prim = true →
      feval Gs O Ps fl (.Env tys (.Binding x v :: vars)) e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    {T : Ty} {n : Int} {τ : Expr} {fuel : Int} {r0 : Value}
    (hT : O.has_type Ps (.Env tys vars) v T = true) (hc : piTypCheck S Γx x T n τ = true)
    (ha : feval Gs O Ps fuel (.Env tys (.Binding x v :: vars))
      (.Application (.Variable x) [.IntegerLiteral n]) = .Ok r0) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true) := by
  unfold piTypCheck at hc
  split at hc
  · next a? A r U p hpr =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨hq, hsc⟩, hax⟩, hc⟩ := hc
    have hp := fun hA => hRH.app hq hpr hsc hax hT hA ha
    split at hc
    · obtain ⟨f0, w0, hf0, hw0⟩ := hp hO.int_typed
      have h1 := hL _ _ _ _ hc hf0
      exact h1.2 true (holds_true h1.1 hw0)
    · next a' q τq τp =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hlit, hcq⟩, hcp⟩ := hc
      have hq0 : O.holds Ps (env_bind (.Env tys vars) a' (.IntV n)) q = true :=
        hTW.holds_of_eval_true hO (fuel := 0) (litCmp_eval hlit 0 tys vars)
      obtain ⟨f0, w0, hf0, hw0⟩ := hp (hTW.refinement_up hO hO.int_typed hq0)
      have h1 := hL _ _ _ _ hcp hf0
      obtain ⟨B1, hB1⟩ := h1.2 true (holds_true h1.1 hw0)
      have hq : feval Gs O Ps 0 (.Env tys (.Binding x v :: vars))
          (.Let a' (.IntegerLiteral n) q) = .Ok (.BoolV true) := by
        rw [fevalA, lit_eval]
        exact litCmp_feval hlit 0 _ _
      obtain ⟨B2, hB2⟩ := (hL _ _ _ _ hcq hq).2 true rfl
      exact ⟨max B1 B2, fun f hf => implies_of_true (hB2 f (le_trans (le_max_right _ _) hf))
        (hB1 f (le_trans (le_max_left _ _) hf))⟩
    · cases hc
  · cases hc

/-- A conjunct of the body of a quantifier has, at the witness `v` of its parameter `x`, the
value of what `piPairCheck` lowers it to. -/
theorem piPair_sound (hO : O.Sound) (hTW : O.TypingWF Ps) (hRH : RefsOn Gs O Ps (truthOk S) !S.hasQuots)
    (hL : ∀ e t (fl : Int) (w : Value), lowersCheck S 1000 Γx e t .prim = true →
      feval Gs O Ps fl (.Env tys (.Binding x v :: vars)) e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    {T : Ty} {c b : Expr} {fuel : Int} {β : Bool}
    (hT : O.has_type Ps (.Env tys vars) v T = true) (hc : piPairCheck S Γx x T c b = true)
    (he : feval Gs O Ps fuel (.Env tys (.Binding x v :: vars)) c = .Ok (.BoolV β)) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b = .Ok (.BoolV β) := by
  unfold piPairCheck at hc
  split at hc
  · next τ b'' =>
    simp only [Bool.and_eq_true, List.any_eq_true] at hc
    obtain ⟨⟨n, hn, hτ⟩, hcb⟩ := hc
    obtain ⟨r0, ha⟩ := appArgs_ok c hn he
    obtain ⟨B1, h1⟩ := piTyp_sound hO hTW hRH hL hT hτ ha
    obtain ⟨B2, h2⟩ := (hL _ _ _ _ hcb he).2 β rfl
    exact ⟨max B1 B2, fun f hf => implies_of_true (h1 f (le_trans (le_max_left _ _) hf))
      (h2 f (le_trans (le_max_right _ _) hf))⟩
  · cases hc

end Sound

end Inox.Joined
