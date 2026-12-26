/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
public import Inox.Simplified
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Steps that keep the result both ways, with some fuel

In the body of a definition of a program with partial functions, a step also keeps where the body
gets stuck, and runs only where it does (`Lowered.BodyTo`). `Simplified.Equiv` asks for the same
result with the same fuel, which a step that takes an application or a call away doesn't give: the
result takes less fuel. `Both` asks for the result with the same fuel one way, and with some fuel
the other way. The steps at a position of an expression keep it (`rewriteAt_both`), as each
operand is evaluated once at most (`Hole`).
-/

namespace Inox.Steps

open Inox.Semantics Inox.Simplified Inox.Bridge

section
variable {A : Asm} {O : Oracle} {P : Program}

/-- `t'` has the result of `t` with the same fuel, and `t` that of `t'` with some more, where the
facts `Fs` hold. -/
def Both (A : Asm) (O : Oracle) (P : Program) (Fs : List Fact) (t t' : Expr) : Prop :=
  ∀ (n : Int) (env : Env), (∀ f ∈ Fs, f.Holds (A := A) O P n env) →
    Le (fevalA A noGraph O P n env t) (fevalA A noGraph O P n env t') ∧
      ∃ m, n ≤ m ∧ Le (fevalA A noGraph O P n env t') (fevalA A noGraph O P m env t)

/-- Facts that hold with some fuel hold with more. -/
theorem holds_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {Fs : List Fact}
    (h : ∀ f ∈ Fs, f.Holds (A := A) O P n env) : ∀ f ∈ Fs, f.Holds (A := A) O P m env := by
  intro f hf
  have := h f hf
  cases f with
  | holds e | outer e => exact (Inox.FMono.feval_mono_all hO hnm e env).ok this
  | binds x v =>
    obtain ⟨w, hw, he⟩ := this
    exact ⟨w, hw, (Inox.FMono.feval_mono_all hO hnm v env).ok he⟩
  | prim x | typed x T | arg x T | kinded K xs | noTys | tyArgs Θ | self x | boolFn f => exact this
  | refines t t' =>
    exact ⟨fun k env' e v hk => (Inox.FMono.feval_mono_all hO hk e env').ok,
      fun k v hk => this.2 k v (Int.le_trans hnm hk)⟩

theorem le_trans' {α : Type} {r s t : Result α} (h : Le r s) (h' : Le s t) : Le r t := by
  rcases h with h | h
  · exact .inl h
  · rcases h' with h' | h'
    · exact .inl (h ▸ h')
    · exact .inr (h'.trans h)

theorem both_of_equiv {Fs : List Fact} {t t' : Expr} (h : Equiv (A := A) O P Fs t t') :
    Both A O P Fs t t' := fun n env hF =>
  ⟨.inr (h n env hF).symm, n, Int.le_refl _, .inr (h n env hF)⟩

theorem Both.refl {Fs : List Fact} {t : Expr} : Both A O P Fs t t :=
  both_of_equiv fun _ _ _ => rfl

theorem Both.trans (hO : O.Sound) {Fs : List Fact} {t t' t'' : Expr} (h : Both A O P Fs t t')
    (h' : Both A O P Fs t' t'') : Both A O P Fs t t'' := by
  intro n env hF
  obtain ⟨h1, -⟩ := h n env hF
  obtain ⟨h2, m, hm, h3⟩ := h' n env hF
  obtain ⟨-, k, hk, h4⟩ := h m env (holds_mono hO hm hF)
  exact ⟨le_trans' h1 h2, k, Int.le_trans hm hk, le_trans' h3 h4⟩

theorem Both.refines {Fs : List Fact} {t t' : Expr} (h : Both A O P Fs t t') :
    Refines (A := A) O P Fs t t' := fun n env _ hF hv => (h n env hF).1.ok hv

/-- A step that keeps the value of a term that has one, with some fuel, keeps the result. -/
theorem both_of_val (hO : O.Sound) {Fs : List Fact} {t t' : Expr} (h : Refines (A := A) O P Fs t t')
    (hv : ∀ n env, (∀ f ∈ Fs, f.Holds (A := A) O P n env) →
      ∃ m v, n ≤ m ∧ fevalA A noGraph O P m env t = .Ok v) : Both A O P Fs t t' := by
  intro n env hF
  obtain ⟨m, v, hm, ht⟩ := hv n env hF
  have h1 := Inox.FMono.feval_mono_all (A := A) (G := noGraph) (P := P) hO hm t env
  have h2 := Inox.FMono.feval_mono_all (A := A) (G := noGraph) (P := P) hO hm t' env
  have h3 := h m env v (holds_mono hO hm hF) ht
  refine ⟨?_, m, hm, ?_⟩
  · rcases h1 with h1 | h1
    · exact .inl h1
    · exact .inr ((h n env v hF (h1.symm.trans ht)).trans (h1.symm.trans ht).symm)
  · rw [ht, ← h3]; exact h2

/-! ## Operands -/

/-- `C e` depends on `e` by its result only, in one environment, where the facts `Fs'` hold, if it
does at all: the evaluation of `C e` where the facts `Fs` hold evaluates `e` once at most, there. -/
def Hole (A : Asm) (O : Oracle) (P : Program) (Fs Fs' : List Fact) (C : Expr → Expr) : Prop :=
  ∀ (n : Int) (env : Env), (∀ f ∈ Fs, f.Holds (A := A) O P n env) →
    (∀ a b, fevalA A noGraph O P n env (C a) = fevalA A noGraph O P n env (C b)) ∨
    ∃ env', (∀ f ∈ Fs', f.Holds (A := A) O P n env') ∧ ∀ m, n ≤ m →
      (∀ a, fevalA A noGraph O P m env' a = .OutOfFuel → fevalA A noGraph O P m env (C a) = .OutOfFuel) ∧
      ∀ a b, fevalA A noGraph O P m env' a = fevalA A noGraph O P m env' b →
        fevalA A noGraph O P m env (C a) = fevalA A noGraph O P m env (C b)

theorem Both.hole (hO : O.Sound) {Fs Fs' : List Fact} {C : Expr → Expr} (hC : Hole A O P Fs Fs' C)
    {t t' : Expr} (h : Both A O P Fs' t t') : Both A O P Fs (C t) (C t') := by
  intro n env hF
  rcases hC n env hF with hc | ⟨env', hF', hc⟩
  · exact ⟨.inr (hc _ _), n, Int.le_refl _, .inr (hc _ _)⟩
  obtain ⟨h1, m, hm, h2⟩ := h n env' hF'
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · exact .inl ((hc n (Int.le_refl _)).1 _ h1)
    · exact .inr ((hc n (Int.le_refl _)).2 _ _ h1)
  · rcases h2 with h2 | h2
    · exact ⟨n, Int.le_refl _, .inl ((hc n (Int.le_refl _)).1 _ h2)⟩
    · refine ⟨m, hm, ?_⟩
      have h3 := Inox.FMono.feval_mono_all (A := A) (G := noGraph) (P := P) hO hm t' env'
      rcases h3 with h3 | h3
      · exact .inl ((hc n (Int.le_refl _)).1 _ h3)
      · rw [(hc m hm).2 t t' (h2.trans h3.symm)]
        exact Inox.FMono.feval_mono_all hO hm (C t') env

theorem both_map (hO : O.Sound) {f : Expr → Expr} {x : Option Expr} {a e' : Expr} {Fs Fs' : List Fact}
    (h : x.map f = some e') (ih : ∀ t', x = some t' → Both A O P Fs' a t')
    (hC : Hole A O P Fs Fs' f) : Both A O P Fs (f a) e' := by
  obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (ih t' ht).hole hO hC

/-- The operand of a list of operands. -/
theorem hole_list (hO : O.Sound) {post : List Expr} {n : Int} {env : Env} : ∀ (pre : List Expr),
    (∀ a b, feval_listA A noGraph O P n env (pre ++ a :: post) =
      feval_listA A noGraph O P n env (pre ++ b :: post)) ∨ ∀ m, n ≤ m →
      (∀ a, fevalA A noGraph O P m env a = .OutOfFuel →
        feval_listA A noGraph O P m env (pre ++ a :: post) = .OutOfFuel) ∧
      ∀ a b, fevalA A noGraph O P m env a = fevalA A noGraph O P m env b →
        feval_listA A noGraph O P m env (pre ++ a :: post) = feval_listA A noGraph O P m env (pre ++ b :: post)
  | [] => .inr fun m _ => ⟨fun a h => by rw [List.nil_append, feval_listA, h],
      fun a b h => by rw [List.nil_append, List.nil_append, feval_listA, feval_listA, h]⟩
  | q :: pre => by
    cases hq : fevalA A noGraph O P n env q with
    | Ok v =>
      rcases hole_list hO (post := post) (n := n) (env := env) pre with h | h
      · exact .inl fun a b => by rw [List.cons_append, List.cons_append, feval_listA, feval_listA, h a b]
      · refine .inr fun m hm => ?_
        have hq := (Inox.FMono.feval_mono_all (A := A) (G := noGraph) (P := P) hO hm q env).ok hq
        exact ⟨fun a ha => by rw [List.cons_append, feval_listA, hq]; simp only [(h m hm).1 a ha],
          fun a b hab => by
            rw [List.cons_append, List.cons_append, feval_listA, feval_listA, (h m hm).2 a b hab]⟩
    | Stuck | OutOfFuel =>
      exact .inl fun a b => by
        rw [List.cons_append, List.cons_append, feval_listA, feval_listA, hq]

theorem hole_and (hO : O.Sound) {post : List Expr} : ∀ (pre : List Expr) {Fs : List Fact},
    Hole A O P Fs (Fs ++ pre.map .holds) fun a => .And (pre ++ a :: post)
  | [], Fs => fun n env hF => .inr ⟨env, by simpa using hF, fun m _ =>
      ⟨fun a h => by simp only [fevalA, List.nil_append]; rw [feval_andA, feval_boolA, h],
        fun a b h => by
          simp only [fevalA, List.nil_append]; rw [feval_andA, feval_andA, feval_boolA, feval_boolA, h]⟩⟩
  | q :: pre, Fs => fun n env hF => by
    cases hq : feval_boolA A noGraph O P n env q with
    | Ok x =>
      cases x with
      | false =>
        refine .inl fun a b => ?_
        simp only [fevalA, List.cons_append]; rw [feval_andA, feval_andA, hq]; simp
      | true =>
        have ih := hole_and hO (post := post) pre (Fs := Fs ++ [.holds q]) n env
          (facts_append hF (by simpa [Fact.Holds] using eval_bool_ok.mp hq))
        have hs : ∀ m, n ≤ m → ∀ a, fevalA A noGraph O P m env (.And (q :: pre ++ a :: post)) =
            fevalA A noGraph O P m env (.And (pre ++ a :: post)) := fun m hm a => by
          have hq := eval_bool_ok.mpr ((Inox.FMono.feval_mono_all (A := A) (G := noGraph) (P := P) hO hm
            q env).ok (eval_bool_ok.mp hq))
          simp only [fevalA, List.cons_append]; rw [feval_andA, hq]; simp
        rcases ih with ih | ⟨env', hF', ih⟩
        · exact .inl fun a b => by rw [hs n (Int.le_refl _), hs n (Int.le_refl _)]; exact ih a b
        · exact .inr ⟨env', by simpa using hF', fun m hm =>
            ⟨fun a ha => by rw [hs m hm]; exact (ih m hm).1 a ha,
              fun a b hab => by rw [hs m hm, hs m hm]; exact (ih m hm).2 a b hab⟩⟩
    | Stuck | OutOfFuel =>
      refine .inl fun a b => ?_
      simp only [fevalA, List.cons_append]; rw [feval_andA, feval_andA, hq]

theorem hole_or (hO : O.Sound) {post : List Expr} : ∀ (pre : List Expr) {Fs : List Fact},
    Hole A O P Fs (Fs ++ pre.map fun e => .holds (.Not e)) fun a => .Or (pre ++ a :: post)
  | [], Fs => fun n env hF => .inr ⟨env, by simpa using hF, fun m _ =>
      ⟨fun a h => by simp only [fevalA, List.nil_append]; rw [feval_orA, feval_boolA, h],
        fun a b h => by
          simp only [fevalA, List.nil_append]; rw [feval_orA, feval_orA, feval_boolA, feval_boolA, h]⟩⟩
  | q :: pre, Fs => fun n env hF => by
    cases hq : feval_boolA A noGraph O P n env q with
    | Ok x =>
      cases x with
      | true =>
        refine .inl fun a b => ?_
        simp only [fevalA, List.cons_append]; rw [feval_orA, feval_orA, hq]; simp
      | false =>
        have ih := hole_or hO (post := post) pre (Fs := Fs ++ [.holds (.Not q)]) n env
          (facts_append hF (by simpa using holds_cond (b := false) hq))
        have hs : ∀ m, n ≤ m → ∀ a, fevalA A noGraph O P m env (.Or (q :: pre ++ a :: post)) =
            fevalA A noGraph O P m env (.Or (pre ++ a :: post)) := fun m hm a => by
          have hq := eval_bool_ok.mpr ((Inox.FMono.feval_mono_all (A := A) (G := noGraph) (P := P) hO hm
            q env).ok (eval_bool_ok.mp hq))
          simp only [fevalA, List.cons_append]; rw [feval_orA, hq]; simp
        rcases ih with ih | ⟨env', hF', ih⟩
        · exact .inl fun a b => by rw [hs n (Int.le_refl _), hs n (Int.le_refl _)]; exact ih a b
        · exact .inr ⟨env', by simpa using hF', fun m hm =>
            ⟨fun a ha => by rw [hs m hm]; exact (ih m hm).1 a ha,
              fun a b hab => by rw [hs m hm, hs m hm]; exact (ih m hm).2 a b hab⟩⟩
    | Stuck | OutOfFuel =>
      refine .inl fun a b => ?_
      simp only [fevalA, List.cons_append]; rw [feval_orA, feval_orA, hq]

/-- The operand that is evaluated first. -/
theorem hole_first {Fs : List Fact} {C : Expr → Expr}
    (h0 : ∀ n env a, fevalA A noGraph O P n env a = .OutOfFuel →
      fevalA A noGraph O P n env (C a) = .OutOfFuel)
    (h : ∀ n env a b, fevalA A noGraph O P n env a = fevalA A noGraph O P n env b →
      fevalA A noGraph O P n env (C a) = fevalA A noGraph O P n env (C b)) : Hole A O P Fs Fs C :=
  fun _ env hF => .inr ⟨env, hF, fun m _ => ⟨h0 m env, h m env⟩⟩

/-- The operand that is evaluated after what `R` evaluates, where that has a value. -/
theorem hole_after {α : Type} {Fs : List Fact} {C : Expr → Expr} (R : Int → Env → Result α)
    (hm : ∀ {n m} env, n ≤ m → Le (R n env) (R m env))
    (hn : ∀ n env, (∀ v, R n env ≠ .Ok v) → ∀ a b,
      fevalA A noGraph O P n env (C a) = fevalA A noGraph O P n env (C b))
    (h0 : ∀ n env v, R n env = .Ok v → ∀ a, fevalA A noGraph O P n env a = .OutOfFuel →
      fevalA A noGraph O P n env (C a) = .OutOfFuel)
    (h : ∀ n env a b, fevalA A noGraph O P n env a = fevalA A noGraph O P n env b →
      fevalA A noGraph O P n env (C a) = fevalA A noGraph O P n env (C b)) : Hole A O P Fs Fs C := by
  intro n env hF
  cases hr : R n env with
  | Ok v => exact .inr ⟨env, hF, fun m hnm => ⟨h0 m env v ((hm env hnm).ok hr), h m env⟩⟩
  | Stuck | OutOfFuel => exact .inl (hn n env fun v hv => by rw [hr] at hv; cases hv)

theorem le_rm (hO : O.Sound) {n m : Int} (hnm : n ≤ m) (q : Expr) (env : Env) :
    Le (feval_rmA A noGraph O P n env q) (feval_rmA A noGraph O P m env q) := by
  unfold feval_rmA
  rcases Inox.FMono.feval_mono_all (A := A) (G := noGraph) (P := P) hO hnm q env with h | h
  · rw [h]; exact .inl rfl
  · rw [h]; exact .inr rfl

/-- The result of `r'` where `r` has one. -/
def andThen {α β : Type} (r : Result α) (r' : Result β) : Result β :=
  match r with
  | .Ok _ => r'
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

theorem le_andThen {α β : Type} {r s : Result α} {r' s' : Result β} (h : Le r s) (h' : Le r' s') :
    Le (andThen r r') (andThen s s') := by
  rcases h with h | h
  · rw [h]; exact .inl rfl
  · rw [h]
    cases r with
    | Ok => exact h'
    | Stuck => exact .inr rfl
    | OutOfFuel => exact .inl rfl

/-- An operand of a list of operands, which are evaluated after what `R` evaluates, where that has a
value. -/
theorem hole_args {α : Type} (hO : O.Sound) {Fs : List Fact} {F : List Expr → Expr} (R : Int → Env → Result α)
    (hm : ∀ {n m} env, n ≤ m → Le (R n env) (R m env))
    (hn : ∀ n env, (∀ v, R n env ≠ .Ok v) → ∀ es es',
      fevalA A noGraph O P n env (F es) = fevalA A noGraph O P n env (F es'))
    (h0 : ∀ n env v, R n env = .Ok v → ∀ es, feval_listA A noGraph O P n env es = .OutOfFuel →
      fevalA A noGraph O P n env (F es) = .OutOfFuel)
    (h : ∀ n env es es', feval_listA A noGraph O P n env es = feval_listA A noGraph O P n env es' →
      fevalA A noGraph O P n env (F es) = fevalA A noGraph O P n env (F es')) (pre post : List Expr) :
    Hole A O P Fs Fs fun a => F (pre ++ a :: post) := by
  intro n env hF
  cases hr : R n env with
  | Ok v =>
    rcases hole_list hO (post := post) (n := n) (env := env) pre with hl | hl
    · exact .inl fun a b => h n env _ _ (hl a b)
    · exact .inr ⟨env, hF, fun m hnm => ⟨fun a ha => h0 m env v ((hm env hnm).ok hr) _ ((hl m hnm).1 a ha),
        fun a b hab => h m env _ _ ((hl m hnm).2 a b hab)⟩⟩
  | Stuck | OutOfFuel => exact .inl fun a b => hn n env (fun v hv => by rw [hr] at hv; cases hv) _ _

/-- What a condition evaluates to, for the operand after it. -/
theorem hole_cond (hO : O.Sound) {Fs : List Fact} {C : Expr → Expr} {c : Expr} {x : Bool}
    (hn : ∀ n env, feval_boolA A noGraph O P n env c ≠ .Ok x → ∀ a b,
      fevalA A noGraph O P n env (C a) = fevalA A noGraph O P n env (C b))
    (h0 : ∀ n env, feval_boolA A noGraph O P n env c = .Ok x → ∀ a, fevalA A noGraph O P n env a = .OutOfFuel →
      fevalA A noGraph O P n env (C a) = .OutOfFuel)
    (h : ∀ n env a b, fevalA A noGraph O P n env a = fevalA A noGraph O P n env b →
      fevalA A noGraph O P n env (C a) = fevalA A noGraph O P n env (C b)) :
    Hole A O P Fs (Fs ++ [.holds (if x then c else .Not c)]) C := by
  intro n env hF
  by_cases hc : feval_boolA A noGraph O P n env c = .Ok x
  · refine .inr ⟨env, facts_append hF (by simpa using holds_cond hc), fun m hnm => ⟨h0 m env ?_, h m env⟩⟩
    exact eval_bool_ok.mpr ((Inox.FMono.feval_mono_all (A := A) (G := noGraph) (P := P) hO hnm
      c env).ok (eval_bool_ok.mp hc))
  · exact .inl (hn n env hc)

/-- The body of a let. -/
theorem hole_let (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {Fs : List Fact} {x : Id} {v : Expr} :
    Hole A O P Fs (letFacts Fs x v) (.Let x v ·) := by
  intro n env hF
  cases hv : fevalA A noGraph O P n env v with
  | Ok vv =>
    refine .inr ⟨env_bind env x vv, letFacts_hold hA hv hF, fun m hnm => ?_⟩
    have hv := (Inox.FMono.feval_mono_all (A := A) (G := noGraph) (P := P) hO hnm v env).ok hv
    exact ⟨fun a h => by simp only [fevalA, hv, h], fun a b h => by simp only [fevalA, hv, h]⟩
  | Stuck | OutOfFuel => exact .inl fun a b => by simp only [fevalA, hv]

end

/-- The operand that is evaluated first. -/
macro "hole_1" : tactic => `(tactic|
  (refine hole_first ?_ ?_
   · intro n env a h; simp only [fevalA, feval_boolA, h]
   · intro n env a b h; simp only [fevalA, feval_boolA, h]))

/-- The operand that is evaluated after `q`. -/
macro "hole_2 " hO:term:max A:term:max O:term:max P:term:max q:term:max : tactic => `(tactic|
  (refine hole_after (fun n env => fevalA $A noGraph $O $P n env $q)
     (fun env hnm => Inox.FMono.feval_mono_all (A := $A) (P := $P) $hO hnm $q env) ?_ ?_ ?_
   · intro n env hn a b
     cases hq : fevalA $A noGraph $O $P n env $q with
     | Ok v => exact absurd hq (hn v)
     | Stuck | OutOfFuel => simp only [fevalA, hq]
   · intro n env v hq a h; simp only [fevalA, hq, h]
   · intro n env a b h; simp only [fevalA, h]))

/-- The operand that is evaluated after the rounding mode `q`. -/
macro "hole_rm " hO:term:max A:term:max O:term:max P:term:max q:term:max : tactic => `(tactic|
  (refine hole_after (fun n env => feval_rmA $A noGraph $O $P n env $q)
     (fun env hnm => le_rm (A := $A) (P := $P) $hO hnm $q env) ?_ ?_ ?_
   · intro n env hn a b
     cases hq : feval_rmA $A noGraph $O $P n env $q with
     | Ok v => exact absurd hq (hn v)
     | Stuck | OutOfFuel => simp only [fevalA, hq]
   · intro n env v hq a h; simp only [fevalA, hq, h]
   · intro n env a b h; simp only [fevalA, h]))

/-- The operand that is evaluated after the rounding mode `q` and `q'`. -/
macro "hole_rm2 " hO:term:max A:term:max O:term:max P:term:max q:term:max q':term:max : tactic => `(tactic|
  (refine hole_after
     (fun n env => andThen (feval_rmA $A noGraph $O $P n env $q) (fevalA $A noGraph $O $P n env $q'))
     (fun env hnm => le_andThen (le_rm (A := $A) (P := $P) $hO hnm $q env) (Inox.FMono.feval_mono_all (A := $A) (P := $P) $hO hnm $q' env)) ?_ ?_ ?_
   · intro n env hn a b
     cases hq : feval_rmA $A noGraph $O $P n env $q with
     | Ok v => cases hq' : fevalA $A noGraph $O $P n env $q' with
       | Ok v' => refine absurd ?_ (hn v'); simp only [andThen, hq, hq']
       | Stuck | OutOfFuel => simp only [fevalA, hq, hq']
     | Stuck | OutOfFuel => simp only [fevalA, hq]
   · intro n env v hq a h
     simp only [andThen] at hq
     split at hq
     · next hr => simp only [fevalA, hr, hq, h]
     · cases hq
     · cases hq
   · intro n env a b h; simp only [fevalA, h]))

/-- The operand that is evaluated after the rounding mode `q`, `q'` and `q''`. -/
macro "hole_rm3 " hO:term:max A:term:max O:term:max P:term:max q:term:max q':term:max q'':term:max : tactic => `(tactic|
  (refine hole_after (fun n env => andThen (feval_rmA $A noGraph $O $P n env $q)
       (andThen (fevalA $A noGraph $O $P n env $q') (fevalA $A noGraph $O $P n env $q'')))
     (fun env hnm => le_andThen (le_rm (A := $A) (P := $P) $hO hnm $q env) (le_andThen
       (Inox.FMono.feval_mono_all (A := $A) (P := $P) $hO hnm $q' env) (Inox.FMono.feval_mono_all (A := $A) (P := $P) $hO hnm $q'' env))) ?_ ?_ ?_
   · intro n env hn a b
     cases hq : feval_rmA $A noGraph $O $P n env $q with
     | Ok v => cases hq' : fevalA $A noGraph $O $P n env $q' with
       | Ok v' => cases hq'' : fevalA $A noGraph $O $P n env $q'' with
         | Ok v'' => refine absurd ?_ (hn v''); simp only [andThen, hq, hq', hq'']
         | Stuck | OutOfFuel => simp only [fevalA, hq, hq', hq'']
       | Stuck | OutOfFuel => simp only [fevalA, hq, hq']
     | Stuck | OutOfFuel => simp only [fevalA, hq]
   · intro n env v hq a h
     simp only [andThen] at hq
     split at hq
     · next hr =>
       split at hq
       · next hr' => simp only [fevalA, hr, hr', hq, h]
       · cases hq
       · cases hq
     · cases hq
     · cases hq
   · intro n env a b h; simp only [fevalA, h]))

section
variable {A : Asm} {O : Oracle} {P : Program}

set_option maxHeartbeats 4000000 in
/-- **A step at a position keeps the result both ways** where the step that it takes there does. In
the body of a lambda that is compared, which gives no result, any step does. -/
theorem rewriteAt_both (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {r : List Fact → Expr → Option Expr}
    {q : List Fact → Expr → Expr → Bool} (hr : ∀ Fs t t', r Fs t = some t' → Both A O P Fs t t') :
    ∀ (Fs : List Fact) (p : List Nat) (e e' : Expr), rewriteAt r q Fs p e = some e' → Both A O P Fs e e'
  | Fs, [], e, e', h => hr Fs e e' (by simpa [rewriteAt] using h)
  | Fs, i :: p, e, e', h => by
    unfold rewriteAt at h
    split at h
    all_goals try
      have key := both_map (Fs := Fs) hO h (fun t' ht => rewriteAt_both hO hA hr _ _ _ _ ht)
      refine key ?_
      clear key h
    all_goals try first
      | hole_1
      | (rename_i a b; hole_2 hO A O P a)
      | (rename_i m a; hole_rm hO A O P m)
      | (rename_i m a b; hole_rm hO A O P m)
      | (rename_i m a b; hole_rm2 hO A O P m a)
      | (rename_i m a b c; hole_rm hO A O P m)
      | (rename_i m a b c; hole_rm2 hO A O P m a)
      | (rename_i m a b c; hole_rm3 hO A O P m a b)
    case h_22 ps b c =>
      split at h
      · obtain ⟨b', _, rfl⟩ := Option.map_eq_some_iff.mp h
        refine both_of_equiv fun n env _ => ?_
        simp only [fevalA]
        cases fevalA A noGraph O P n env c with
        | Ok d => simp only [value_eq_closure hO]
        | _ => rfl
      · have key := both_map (Fs := Fs) hO h (fun t' ht => rewriteAt_both hO hA hr _ _ _ _ ht)
        refine key ?_
        hole_1
    case h_29 a b =>
      refine hole_cond (x := true) hO (c := a) ?_ ?_ ?_
      · intro n env hn u v
        cases hq : feval_boolA A noGraph O P n env a with
        | Ok x => cases x with
          | true => exact absurd hq hn
          | false => simp [fevalA, hq]
        | Stuck | OutOfFuel => simp only [fevalA, hq]
      · intro n env hq u h; simp [fevalA, hq, feval_boolA, h]
      · intro n env u v h; simp only [fevalA, feval_boolA, h]
    case h_31 c a b =>
      refine hole_cond (x := true) hO (c := c) ?_ ?_ ?_
      · intro n env hn u v
        cases hq : feval_boolA A noGraph O P n env c with
        | Ok x => cases x with
          | true => exact absurd hq hn
          | false => simp [fevalA, hq]
        | Stuck | OutOfFuel => simp only [fevalA, hq]
      · intro n env hq u h; simp [fevalA, hq, h]
      · intro n env u v h; simp only [fevalA, h]
    case h_32 c a b =>
      refine hole_cond (x := false) hO (c := c) ?_ ?_ ?_
      · intro n env hn u v
        cases hq : feval_boolA A noGraph O P n env c with
        | Ok x => cases x with
          | true => simp [fevalA, hq]
          | false => exact absurd hq hn
        | Stuck | OutOfFuel => simp only [fevalA, hq]
      · intro n env hq u h; simp [fevalA, hq, h]
      · intro n env u v h; simp only [fevalA, h]
    case h_34 c a =>
      refine hole_cond (x := true) hO (c := c) ?_ ?_ ?_
      · intro n env hn u v
        cases hq : feval_boolA A noGraph O P n env c with
        | Ok x => cases x with
          | true => exact absurd hq hn
          | false => simp [fevalA, hq]
        | Stuck | OutOfFuel => simp only [fevalA, hq]
      · intro n env hq u h; simp [fevalA, hq, h]
      · intro n env u v h; simp only [fevalA, h]
    case h_35 => exact hole_let hO hA
    case h_36 x v b =>
      split at h
      · have key := both_map (Fs := Fs) hO h (fun t' ht => rewriteAt_both hO hA hr _ _ _ _ ht)
        refine key ?_
        hole_1
      · cases h
    case h_37 j es =>
      split at h
      · next t post hd =>
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have key := both_map (Fs := Fs) hO h (fun t' ht => rewriteAt_both hO hA hr _ _ _ _ ht)
        have key := key (hole_and hO _)
        rwa [← hes] at key
      · cases h
    case h_38 j es =>
      split at h
      · next t post hd =>
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have key := both_map (Fs := Fs) hO h (fun t' ht => rewriteAt_both hO hA hr _ _ _ _ ht)
        have key := key (hole_or hO _)
        rwa [← hes] at key
      · cases h
    case h_39 j f tps es =>
      split at h
      · next t post hd =>
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have key := both_map (Fs := Fs) hO h (fun t' ht => rewriteAt_both hO hA hr _ _ _ _ ht)
        have key := key (hole_args hO (F := fun es => .FunctionInvocation f tps es) (fun _ _ => Result.Ok ()) (fun _ _ => .inr rfl)
          (fun n env hn => absurd rfl (hn ())) (fun n env v _ es h => by simp only [fevalA, h])
          (fun n env es es' h => by simp only [fevalA, h]) _ _)
        rwa [← hes] at key
      · cases h
    case h_40 j f tps es =>
      split at h
      · next t post hd =>
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have key := both_map (Fs := Fs) hO h (fun t' ht => rewriteAt_both hO hA hr _ _ _ _ ht)
        have key := key (hole_args hO (F := fun es => .UninterpretedCall f tps es) (fun _ _ => Result.Ok ()) (fun _ _ => .inr rfl)
          (fun n env hn => absurd rfl (hn ())) (fun n env v _ es h => by simp only [fevalA, h])
          (fun n env es es' h => by simp only [fevalA, h]) _ _)
        rwa [← hes] at key
      · cases h
    case h_42 j g es =>
      split at h
      · next t post hd =>
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have key := both_map (Fs := Fs) hO h (fun t' ht => rewriteAt_both hO hA hr _ _ _ _ ht)
        have key := key (hole_args hO (F := fun es => .Application g es)
          (fun n env => fevalA A noGraph O P n env g)
          (fun env hnm => Inox.FMono.feval_mono_all (A := A) (P := P) hO hnm g env)
          (fun n env hn es es' => by
            cases hq : fevalA A noGraph O P n env g with
            | Ok v => exact absurd hq (hn v)
            | Stuck | OutOfFuel => simp only [fevalA, hq])
          (fun n env v hq es h => by simp only [fevalA, hq, h])
          (fun n env es es' h => by simp only [fevalA, h]) _ _)
        rwa [← hes] at key
      · cases h
    case h_43 j c tps es =>
      split at h
      · next t post hd =>
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have key := both_map (Fs := Fs) hO h (fun t' ht => rewriteAt_both hO hA hr _ _ _ _ ht)
        have key := key (hole_args hO (F := fun es => .ADT c tps es) (fun _ _ => Result.Ok ()) (fun _ _ => .inr rfl)
          (fun n env hn => absurd rfl (hn ())) (fun n env v _ es h => by simp only [fevalA, h])
          (fun n env es es' h => by simp only [fevalA, h]) _ _)
        rwa [← hes] at key
      · cases h
    cases h
end

end Inox.Steps
