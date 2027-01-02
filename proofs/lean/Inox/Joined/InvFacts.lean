/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Known
public import Inox.Joined.NonZero
public import Inox.Joined.ApplyAdmitted
public import Inox.Lowered.TypingOf
import all Inox.Semantics

@[expose] public section

/-!
# What the invariants of typed values say

A value that Inox types at a sort with an invariant satisfies it. `invTrues` reads the invariant as conditions on an
expression `a` of this type: the conjuncts of its body, with `a` in place of its parameter (`atArg`). `selBases` has the
expressions whose fields an expression reads, of which this is worth knowing.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

mutual
/-- The expression with `a` in place of the variable `y`, where it is of comparisons and arithmetic on its fields. -/
def atArg (y : Id) (a : Expr) : Expr → Option Expr
  | .IntegerLiteral n => some (.IntegerLiteral n)
  | .BooleanLiteral b => some (.BooleanLiteral b)
  | .ADTSelector (.Variable x) f => if x = y then some (.ADTSelector a f) else none
  | .IsConstructor (.Variable x) c => if x = y then some (.IsConstructor a c) else none
  | .Plus p q => (atArg y a p).bind fun p' => (atArg y a q).map (.Plus p')
  | .Minus p q => (atArg y a p).bind fun p' => (atArg y a q).map (.Minus p')
  | .Times p q => (atArg y a p).bind fun p' => (atArg y a q).map (.Times p')
  | .LessThan p q => (atArg y a p).bind fun p' => (atArg y a q).map (.LessThan p')
  | .LessEquals p q => (atArg y a p).bind fun p' => (atArg y a q).map (.LessEquals p')
  | .GreaterThan p q => (atArg y a p).bind fun p' => (atArg y a q).map (.GreaterThan p')
  | .GreaterEquals p q => (atArg y a p).bind fun p' => (atArg y a q).map (.GreaterEquals p')
  | .Equals p q => (atArg y a p).bind fun p' => (atArg y a q).map (.Equals p')
  | .MultiplicityInBag p q => (atArg y a p).bind fun p' => (atArg y a q).map (.MultiplicityInBag p')
  | .Implies p q => (atArg y a p).bind fun p' => (atArg y a q).map (.Implies p')
  | .UMinus p => (atArg y a p).map .UMinus
  | .Not p => (atArg y a p).map .Not
  | .IfExpr c p q => (atArg y a c).bind fun c' => (atArg y a p).bind fun p' => (atArg y a q).map (.IfExpr c' p')
  | .And l => (atArgL y a l).map .And
  | .Or l => (atArgL y a l).map .Or
  | _ => none
/-- `atArg` of each. -/
def atArgL (y : Id) (a : Expr) : List Expr → Option (List Expr)
  | [] => some []
  | e :: l => (atArg y a e).bind fun e' => (atArgL y a l).map (e' :: ·)
end

/-- The conjuncts of a conjunction, `n` deep. -/
def splitAnds : Nat → Expr → List Expr
  | n + 1, .And l => l.flatMap (splitAnds n)
  | _, e => [e]

/-- The conditions that hold of the expression `a` whose value is of the type `T` for Inox, by the invariant of a sort. -/
def invTrues (fns : List FunDef) (ss : List ADTSort) (T : Ty) (a : Expr) : List (Bool × Expr) :=
  match T with
  | .ADTType s _ => match lookup_sort ss s with
    | .Ok (.Sort _ _ (some g) _) => match lookup_fun fns g with
      | .Ok (.FunDef _ _ [y] _ _ b) => if !boolHead b then [] else ((splitAnds 100 b).filterMap (atArg y a)).map (true, ·)
      | _ => []
    | _ => []
  | _ => []

/-- The expressions whose fields the evaluation of `e` reads in its environment, `n` deep. -/
def selBases : Nat → Expr → List Expr
  | n + 1, .ADTSelector a _ => a :: selBases n a
  | n + 1, e => (valKids e).flatMap (selBases n)
  | 0, _ => []

section
variable {A : Ask} {O : Oracle} {P : Program} {y : Id} {a : Expr} {v : Value} {env env' : Env} {m : Int}

set_option linter.unusedTactic false in
mutual
theorem atArg_ok (hO : EvalOk O P) (hy : lookup_var (env_vars env') y = .Ok v) (ha : eval O P true m env a = .Ok v)
    {j : Int} (hj : m ≤ j) : ∀ (e : Expr) {e' : Expr}, atArg y a e = some e' → eval O P true j env e' = eval O P true j env' e
  | e, e', h => by
    have IH := fun (p : Expr) (_ : sizeOf p < sizeOf e) (p' : Expr) (h : atArg y a p = some p') => atArg_ok hO hy ha hj p h
    have hv : eval O P true j env a = .Ok v := (hO.eval hj _ _).ok ha
    unfold atArg at h
    split at h
    all_goals first
      | (cases h; rw [eval, eval]; done)
      | (cases h; done)
      | (split at h <;> cases h
         next hx => subst hx; rw [eval, eval, eval]; simp only [hv, hy])
      | (next p q =>
          obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨q', hq, rfl⟩ := Option.map_eq_some_iff.mp h
          have h1 := IH p (by simp; omega) p' hp
          have h2 := IH q (by simp; try omega) q' hq
          rw [eval, eval]; simp only [eval_bool, eval_bag, h1, h2])
      | (next p =>
          obtain ⟨p', hp, rfl⟩ := Option.map_eq_some_iff.mp h
          have h1 := IH p (by simp) p' hp
          rw [eval, eval]; simp only [eval_bool, h1])
      | (next c p q =>
          obtain ⟨c', hc, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨q', hq, rfl⟩ := Option.map_eq_some_iff.mp h
          have h0 := IH c (by simp; omega) c' hc
          have h1 := IH p (by simp; omega) p' hp
          have h2 := IH q (by simp; try omega) q' hq
          rw [eval, eval]; simp only [eval_bool, h0, h1, h2])
      | (next l =>
          obtain ⟨l', hl, rfl⟩ := Option.map_eq_some_iff.mp h
          have h1 := atArgL_ok hO hy ha hj l hl
          rw [eval, eval]; first | exact h1.1 | exact h1.2)
termination_by e => sizeOf e
theorem atArgL_ok (hO : EvalOk O P) (hy : lookup_var (env_vars env') y = .Ok v) (ha : eval O P true m env a = .Ok v)
    {j : Int} (hj : m ≤ j) : ∀ (l : List Expr) {l' : List Expr}, atArgL y a l = some l' →
      eval_and O P true j env l' = eval_and O P true j env' l ∧ eval_or O P true j env l' = eval_or O P true j env' l
  | [], l', h => by cases h; simp only [eval_and, eval_or, and_self]
  | e :: l, l', h => by
    obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l', hl, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := atArg_ok hO hy ha hj e he
    have h2 := atArgL_ok hO hy ha hj l hl
    constructor
    · rw [eval_and, eval_and]; simp only [eval_bool, h1, h2.1]
    · rw [eval_or, eval_or]; simp only [eval_bool, h1, h2.2]
termination_by l => sizeOf l
end

theorem splitAnds_ok {j : Int} : ∀ (n : Nat) {e : Expr}, eval O P true j env e = .Ok (.BoolV true) →
    ∀ p ∈ splitAnds n e, eval O P true j env p = .Ok (.BoolV true)
  | n, e, h, p, hp => by
    unfold splitAnds at hp
    split at hp
    · next n l =>
      rw [eval] at h
      obtain ⟨e', he, hp⟩ := List.mem_flatMap.mp hp
      exact splitAnds_ok n (eval_and_all h e' he) p hp
    · rw [List.mem_singleton.mp hp]; exact h
termination_by n => n

theorem bool_of_boolHead {j : Int} {e : Expr} {r : Value} (h : boolHead e = true) (he : eval O P true j env e = .Ok r) :
    ∃ b, r = .BoolV b := by
  have hand : ∀ {l : List Expr} {r : Value}, eval_and O P true j env l = .Ok r → ∃ b, r = .BoolV b := by
    intro l
    induction l with
    | nil => intro r h; rw [eval_and] at h; cases h; exact ⟨_, rfl⟩
    | cons e l ih =>
      intro r h
      rw [eval_and] at h
      split at h <;> try cases h
      split at h
      · exact ih h
      · cases h; exact ⟨_, rfl⟩
  have hor : ∀ {l : List Expr} {r : Value}, eval_or O P true j env l = .Ok r → ∃ b, r = .BoolV b := by
    intro l
    induction l with
    | nil => intro r h; rw [eval_or] at h; cases h; exact ⟨_, rfl⟩
    | cons e l ih =>
      intro r h
      rw [eval_or] at h
      split at h <;> try cases h
      split at h
      · cases h; exact ⟨_, rfl⟩
      · exact ih h
  cases e <;> simp only [boolHead, Bool.false_eq_true] at h <;> rw [eval] at he
  all_goals first
    | exact hand he
    | exact hor he
    | (repeat' split at he
       all_goals first
         | (cases he; done)
         | (cases he; exact ⟨_, rfl⟩))

/-- The conditions of `invTrues` hold. -/
theorem invTrues_ok (hO : O.Sound) (hE : EvalOk O P) (hTW : O.TypingWF P) {T : Ty}
    (ht : O.has_type P (.Env [] []) v T = true) (ha : eval O P true m env a = .Ok v) :
    ∀ p ∈ invTrues (pFs P) (pSs P) T a, ∃ j, eval O P true j env p.2 = .Ok (.BoolV p.1) := by
  intro p hp
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  unfold invTrues at hp
  split at hp
  swap
  · cases hp
  next s As =>
  split at hp
  swap
  · cases hp
  next _ _ g _ hs =>
  split at hp
  swap
  · cases hp
  next _ tparams y _ _ b hg =>
  split at hp
  · cases hp
  next hbo =>
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨e, he, hq⟩ := List.mem_filterMap.mp hq
  have hTW' := hTW.toAnswered
  obtain ⟨c, tps, vs, c0, fields, s0, tps', inv, eq, rfl, hc, hs', -, -, hi⟩ := (has_type_adt hO hTW').mp ht
  have hs2 : lookup_sort ss s = _ := hs
  rw [hs2] at hs'
  cases hs'
  have hi := hi g rfl
  (rw [(hTW'.so hO).invariant_holds] at hi <;> try twf)
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hi
  obtain ⟨n, r, hr, hv⟩ := hi
  rw [call] at hr
  split at hr
  · cases hr
  have hg' : lookup_fun fns g = _ := hg
  simp only [hg', bind_all] at hr
  obtain ⟨b', rfl⟩ := bool_of_boolHead (by simpa using hbo) hr
  obtain rfl : b' = true := by simpa [value_holds] using hv
  have h1 := splitAnds_ok 100 hr e he
  refine ⟨max m (n - 1), ?_⟩
  rw [atArg_ok (env' := .Env (bind_types tparams As []) [.Binding y (.ADTV c tps vs)]) hE
    (by unfold lookup_var env_vars; simp) ha (le_max_left _ _) e hq]
  exact (hE.eval (le_max_right _ _) _ _).ok h1

theorem selBases_ok {Q : Expr → Prop} (hQ : ∀ e, Q e → ∀ a ∈ valKids e, Q a) : ∀ (n : Nat) {e : Expr}, Q e →
    ∀ a ∈ selBases n e, Q a
  | n, e, he, a, h => by
    unfold selBases at h
    split at h
    · next n a' _ =>
      have ha := hQ _ he a' (by simp [valKids])
      rcases List.mem_cons.mp h with rfl | h
      · exact ha
      · exact selBases_ok hQ n ha a h
    · rename_i n _
      obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
      exact selBases_ok hQ n (hQ _ he k hk) a h
    · cases h
termination_by n => n

theorem entries_pos (hO : O.Sound) (hTW : O.TypingWF P) {E : Env} {T : Ty} : ∀ {xs : List BagEntry},
    O.bag_has_type P E xs T = true → ∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k
  | [], _, _, _, h => by cases h
  | .BagEntry x n :: xs, h, y, k, hm => by
    have hTW' := hTW.toAnswered
    (rw [(hTW'.so hO).bag_has_type] at h <;> try twf)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact h.1.1
    · exact entries_pos hO hTW h.2 y k hm

/-- The multiplicities of a bag that Inox types are positive. -/
theorem bagTyped_pos (hO : O.Sound) (hTW : O.TypingWF P) {E : Env} {T : Ty} {t : Ty} {xs : List BagEntry}
    (h : O.has_type P E (.BagV t xs) (.BagType T) = true) : ∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k := by
  have hTW' := hTW.toAnswered
  (rw [(hTW'.so hO).has_type] at h <;> try twf)
  simp only [Bool.and_eq_true] at h
  exact entries_pos hO hTW h.2.1

/-- `K` with more conditions. -/
def Known.withTrues (K : Known) (l : List (Bool × Expr)) : Known := { K with trues := l ++ K.trues }

theorem knownV_withTrues {K : Known} {tys : List TypeBinding} {vs : List Binding} (hK : KnownV A O P tys K vs)
    {l : List (Bool × Expr)} (hl : ∀ p ∈ l, ∃ m, eval O P true m (.Env tys vs) p.2 = .Ok (.BoolV p.1)) :
    KnownV A O P tys (K.withTrues l) vs :=
  { hK with trues := fun p hp => (List.mem_append.mp hp).elim (hl p) (hK.trues p) }
end

end Inox.Joined
