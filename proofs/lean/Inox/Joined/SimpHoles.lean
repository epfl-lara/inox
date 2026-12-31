/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SimpSame
public import Inox.NameLams
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Lambdas in the bodies of lambdas, by the values of variables

`cutBy` puts variables in the place of lambdas in an expression: it has the same value where the
variables have the values of the lambdas (`cutBy_eval`). A lambda whose body has lambdas has thus
the same results as the closure that captures the values of these (`cutBy_apply`), and closures
with the results of closures that are equivalent are of one class (`csame_of_apply`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Simplified Inox.Bridge

/-! ## The variables in the place of the lambdas -/

/-- The expression `e` with the variable of each of `H` in the place of its lambda, one after the
other. -/
def cutBy : List (Id × Expr) → Expr → Option Expr
  | [], e => some e
  | (x, l) :: H, e =>
    let t := Naming.expr { x, lam := l } e
    if (substL x l 1000 t).any (Inox.Lowered.exprEq 1000 · e) then cutBy H t else none

/-- The bindings `vs` with the variables `xs` bound to their values by `φ`. -/
def bindBy (φ : Id → Value) (xs : List Id) (vs : List Binding) : List Binding :=
  xs.map (fun x => .Binding x (φ x)) ++ vs

theorem lookup_bindBy {φ : Id → Value} {vs : List Binding} {z : Id} : ∀ {xs : List Id},
    lookup_var (bindBy φ xs vs) z = if z ∈ xs then .Ok (φ z) else lookup_var vs z
  | [] => by simp [bindBy]
  | x :: xs => by
    have ih := lookup_bindBy (φ := φ) (vs := vs) (z := z) (xs := xs)
    simp only [bindBy, List.map_cons, List.cons_append, lookup_var] at ih ⊢
    by_cases h : z = x
    · subst h; simp
    · simp only [h, dite_false, List.mem_cons, false_or]; exact ih

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

/-- The value of a lambda. -/
theorem feval_lam [G.Unfolds] {n : Int} {env : Env} {ps : List Param} {b : Expr} :
    fevalA A G O P n env (.Lambda ps b) = .Ok (.ClosureV ps b (capture env (.Lambda ps b))) := by
  rw [fevalA, Graph.clo_unfolds]

/-- An expression has the value of the one with variables in the place of lambdas, where the variables
have the values of these. -/
theorem cutBy_eval (hA : Inox.FLocal.ALocal A) {n : Int} {φ : Id → Value} {tys : List TypeBinding} :
    ∀ {H : List (Id × Expr)} {e t : Expr}, cutBy H e = some t →
      (∀ p ∈ H, ∀ q ∈ H, occurs_free q.1 p.2 = false) → ∀ {vs : List Binding},
      (∀ p ∈ H, fevalA A noGraph O P n (.Env tys vs) p.2 = .Ok (φ p.1)) →
      fevalA A noGraph O P n (.Env tys vs) e =
        fevalA A noGraph O P n (.Env tys (bindBy φ (H.map Prod.fst) vs)) t
  | [], e, t, h, _, vs, _ => by cases h; rfl
  | (x, l) :: H, e, t, h, hf, vs, hv => by
    simp only [cutBy] at h
    split at h
    swap
    · cases h
    next hs =>
    obtain ⟨e', hs, he⟩ := (Option.any_eq_true _ _).mp hs
    rw [← Inox.Lowered.exprEq_eq _ _ _ he]
    have h0 := substL_evalA hA (hv _ List.mem_cons_self) 1000 _ _ hs
    rw [← h0]
    simp only [env_bind]
    rw [cutBy_eval hA (φ := φ) h (fun p hp q hq => hf p (.tail _ hp) q (.tail _ hq)) (vs := .Binding x (φ x) :: vs)
      (fun p hp => ?_)]
    · refine (Inox.FLocal.flocal_all hA _).1 t (Nat.lt_succ_self _) _ _ _ _ fun z _ => ?_
      rw [lookup_bindBy, lookup_bindBy]
      by_cases hz : z = x
      · subst hz; simp [lookup_var]
      · simp only [lookup_var, hz, dite_false, List.map_cons, List.mem_cons, false_or]
    · rw [← hv p (.tail _ hp)]
      exact fevalA_bind hA (env := .Env tys vs) (hf p (.tail _ hp) (x, l) List.mem_cons_self)

end

/-! ## The closures -/

variable [Inox.Bridge.FunTyping] [ByResults]
variable {O : Oracle}

/-- What `cutBy` asks of the variables `H` of a lambda of the parameters `ps`: neither the parameters
nor the variables are free in its lambdas, and the variables are no parameters. -/
def cutOkB (ps : List Param) (H : List (Id × Expr)) : Bool :=
  H.all fun p => !(param_ids ps).contains p.1 && (p.2 matches .Lambda _ _) &&
    H.all (fun q => !occurs_free q.1 p.2) && (param_ids ps).all fun x => !occurs_free x p.2

/-- The value of the lambda `l` in an environment that binds the variables `vs`. -/
def lamVal (vs : List Binding) : Expr → Value
  | .Lambda ps b => .ClosureV ps b (capture (.Env [] vs) (.Lambda ps b))
  | _ => .UnitV

/-- The closure of a lambda has the results of the one with variables in the place of lambdas of its
body, which captures the values of these. -/
theorem cutBy_apply {P : Program} {ps : List Param} {H : List (Id × Expr)} {b t : Expr}
    (h : cutBy H b = some t) (hok : cutOkB ps H = true) {vs : List Binding} {φ : Id → Value}
    (hφ : ∀ p ∈ H, φ p.1 = lamVal vs p.2) {W : Oracle} (hW : World O P W) (n : Int) (xs : List Value) :
    apply W P true n (.ClosureV ps b (.Env [] vs)) xs =
      apply W P true n (.ClosureV ps t (.Env [] (bindBy φ (H.map Prod.fst) vs))) xs := by
  obtain ⟨qa, rfl⟩ := world_answers hW
  simp only [cutOkB, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hok
  rw [apply, apply]
  split
  · rfl
  · cases hb : bind_all (param_ids ps) xs with
    | Ok bx =>
      simp only [eval_withAnswers_eq]
      have hA := answerAsm_local (P := P) qa
      rw [cutBy_eval hA (φ := φ) h (fun p hp q hq => (hok p hp).1.2 q hq) fun p hp => ?_]
      · refine (Inox.FLocal.flocal_all hA _).1 t (Nat.lt_succ_self _) _ _ _ _ fun z _ => ?_
        rw [lookup_bindBy, Inox.Closures.lookup_append _ _ hb, Inox.Closures.lookup_append _ _ hb, lookup_bindBy]
        split
        · next hz =>
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
          have := (hok p hp).1.1.1
          simp only [List.contains_eq_mem, decide_eq_false_iff_not] at this
          rw [ite_eq_right this]
        · rfl
      · obtain ⟨⟨⟨-, hl⟩, -⟩, hx⟩ := hok p hp
        rw [hφ p hp]
        obtain ⟨x, l⟩ := p
        cases l <;> first | (simp at hl; done) | rw [feval_lam]
        simp only [lamVal, capture]
        rw [Inox.Canon.sort_trim_eq fun z hz => ?_]
        rw [Inox.Closures.lookup_append _ _ hb, ite_eq_right]
        intro hm
        have := hx z hm
        rw [hz] at this
        cases this
    | _ => rfl

/-- **Closures with the results of equivalent closures are of one class** (`DeepTy`). -/
theorem csame_of_apply (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P)
    {Ts : List Ty} {U : Ty} (hU : DeepTy P U) {f1 f2 g1 g2 : Value}
    (h1 : SelfT O P (.FunctionType Ts U) f1) (h2 : SelfT O P (.FunctionType Ts U) f2)
    (e1 : ∀ {W : Oracle}, World O P W → ∀ xs, TCVL O P Ts xs → ∀ r,
      (∃ n, apply W P true n f1 xs = .Ok r) ↔ ∃ n, apply W P true n g1 xs = .Ok r)
    (e2 : ∀ {W : Oracle}, World O P W → ∀ xs, TCVL O P Ts xs → ∀ r,
      (∃ n, apply W P true n f2 xs = .Ok r) ↔ ∃ n, apply W P true n g2 xs = .Ok r)
    (hev : Inox.Equivalent.EV g1 g2) : CSame O P (.FunctionType Ts U) f1 f2 := by
  refine csame_of_ev_results hO hTW hU h1 h2.1 (fun {_} w {n xs r} hx hr => ?_) fun {_} w {n xs r} hx hr => ?_
  · obtain ⟨_, hr⟩ := (e1 w xs hx r).1 ⟨n, hr⟩
    obtain ⟨r', hr', he⟩ := apply_equiv hO hTW w hev hr
    obtain ⟨m, hm⟩ := (e2 w xs hx r').2 ⟨_, hr'⟩
    exact ⟨m, r', hm, he⟩
  · obtain ⟨_, hr⟩ := (e2 w xs hx r).1 ⟨n, hr⟩
    obtain ⟨r', hr', he⟩ := apply_equiv hO hTW w (Inox.Equivalent.eqv_symm hev) hr
    obtain ⟨m, hm⟩ := (e1 w xs hx r').2 ⟨_, hr'⟩
    exact ⟨m, r', hm, he⟩

end Inox.Joined
