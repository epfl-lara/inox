/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FLocal
public import Inox.PropRead
import all Inox.FEval
import all Inox.Semantics
import all Inox.FLocal
import all Inox.FMono

@[expose] public section

/-!
# Comparisons read more weakly in positive positions

A solver that compares functions intensionally reads an equality of functions by a relation that
implies their extensional equality. Here the comparisons of a proposition are any leaves `l` of a
family `S` that are read in their place, as `l'`, where `S l l'` says that whenever both hold or
fail, `l` holding makes `l'` hold (`LeafUp`). Where the leaves of `S` occur only in positive
positions (`PosR`: under conjunctions, disjunctions, the right of implications, the branches of
conditionals, the bodies of quantifiers, bindings and assumptions, and under a negation or on the
left of an implication where they are negative there, as in `¬ (l → c)`, under connectives only (`ConnR`);
never in the conditions of conditionals, equivalences, nor in a value that is
stored, passed or compared), a proposition that holds with the leaves `l` holds with the leaves
`l'`, wherever the latter has a truth (`posR_truth`). So where the proposition with the leaves `l'`
fails, it doesn't hold with the leaves `l` (`posR_fails`): if the extensional reading of a set of
constraints has no solution, nor does any reading by a relation that implies it. `strengthen σ e`
reads each comparison `l` (an extensional equality, membership or inclusion, `isCmp`) in a positive
position of `e` as `σ l` (`posR_strengthen`), so where `σ l` holding makes `l` hold, `e` failing
rules out `strengthen σ e` holding (`strengthen_fails`); `l ∧ q l` is such a reading
(`andWith_up`).

The proof is by induction on the fuel (the truth of a proposition that a value holds is read with
one unit of fuel less) and, for quantifiers, on the depth of the truth of quantifiers (`asmD`):
the instances of a quantifier at a depth hold, so the instances of its counterpart do. Values in
positive positions are related only through the propositions that they hold (`VUp`).
-/

namespace Inox.Polarity
open Inox.Semantics

section
variable (S : Expr → Expr → Prop)

/-- `e'` is `e` with leaves of `S` replaced, each in a positive position under connectives: under a
negation and on the left of an implication `e` is replaced the other way around, so that its leaves are in negative
positions there. -/
inductive ConnR : Expr → Expr → Prop where
  | refl (e : Expr) : ConnR e e
  | leaf {l l' : Expr} (h : S l l') : ConnR l l'
  | and_ {es es' : List Expr} (hs : es.length = es'.length) (ht : ∀ p ∈ es.zip es', ConnR p.1 p.2) :
      ConnR (.PropAnd es) (.PropAnd es')
  | or_ {es es' : List Expr} (hs : es.length = es'.length) (ht : ∀ p ∈ es.zip es', ConnR p.1 p.2) :
      ConnR (.PropOr es) (.PropOr es')
  | implies {a a' b b' : Expr} (h1 : ConnR a' a) (h2 : ConnR b b') :
      ConnR (.PropImplies a b) (.PropImplies a' b')
  | not_ {a a' : Expr} (h : ConnR a' a) : ConnR (.PropNot a) (.PropNot a')
  | if_ (c : Expr) {a a' b b' : Expr} (h1 : ConnR a a') (h2 : ConnR b b') :
      ConnR (.PropIf c a b) (.PropIf c a' b')

/-- `e'` is `e` with leaves of `S` replaced, each in a positive position. -/
inductive PosR : Expr → Expr → Prop where
  | refl (e : Expr) : PosR e e
  | leaf {l l' : Expr} (h : S l l') : PosR l l'
  | and_ {es es' : List Expr} (hs : es.length = es'.length) (ht : ∀ p ∈ es.zip es', PosR p.1 p.2) :
      PosR (.PropAnd es) (.PropAnd es')
  | or_ {es es' : List Expr} (hs : es.length = es'.length) (ht : ∀ p ∈ es.zip es', PosR p.1 p.2) :
      PosR (.PropOr es) (.PropOr es')
  | not_ {a a' : Expr} (ha : ConnR S a' a) : PosR (.PropNot a) (.PropNot a')
  | implies {a a' b b' : Expr} (ha : ConnR S a' a) (h : PosR b b') :
      PosR (.PropImplies a b) (.PropImplies a' b')
  | if_ (c : Expr) {a a' b b' : Expr} (h1 : PosR a a') (h2 : PosR b b') :
      PosR (.PropIf c a b) (.PropIf c a' b')
  | forall_ (ps : List Param) {b b' : Expr} (h : PosR b b') : PosR (.Forall ps b) (.Forall ps b')
  | let_ (x : Id) (v : Expr) {b b' : Expr} (h : PosR b b') : PosR (.Let x v b) (.Let x v b')
  | ite (c : Expr) {a a' b b' : Expr} (h1 : PosR a a') (h2 : PosR b b') :
      PosR (.IfExpr c a b) (.IfExpr c a' b')
  | assume (c : Expr) {b b' : Expr} (h : PosR b b') : PosR (.Assume c b) (.Assume c b')
  | propAssume (q : Expr) {b b' : Expr} (h : PosR b b') : PosR (.PropAssume q b) (.PropAssume q b')

/-- The leaves of `S` are propositions, and wherever both have a truth, `l` holding makes `l'`
hold, with any assignment of truth to quantifiers and one that says more. -/
structure LeafUp (O : Oracle) (P : Program) : Prop where
  form : ∀ l l', S l l' → Inox.FMono.propForm l = true ∧ Inox.FMono.propForm l' = true
  truth : ∀ (A A' : Asm), A.Le A' → ∀ l l', S l l' → ∀ n env b b',
    ftruthA A noGraph O P n env l = .Ok b → ftruthA A' noGraph O P n env l' = .Ok b' →
      b = true → b' = true

/-- Values related through the propositions that they hold. -/
def VUp (v v' : Value) : Prop :=
  v' = v ∨ ∃ t t' env0, PosR S t t' ∧ Inox.FMono.propForm t = true ∧
    v = .PropV t (capture env0 t) ∧ v' = .PropV t' (capture env0 t')

/-- Assignments of truth to quantifiers under which a quantifier holding makes its counterpart
hold, wherever both have a truth. -/
def AsmUp (A A' : Asm) : Prop :=
  ∀ ps b b', PosR S b b' → ∀ env r r', A env ps b = some r → A' env ps b' = some r' →
    r = true → r' = true
end

variable {S : Expr → Expr → Prop} {O : Oracle} {P : Program}

theorem posR_propForm (hS : LeafUp S O P) {e e' : Expr} (h : PosR S e e') :
    Inox.FMono.propForm e' = Inox.FMono.propForm e := by
  cases h with
  | refl => rfl
  | leaf h => rw [(hS.form _ _ h).1, (hS.form _ _ h).2]
  | _ => rfl

/-! ## Values -/

section
variable {A A' : Asm} (hO : O.Sound) (hA : A.Le A')
include hO hA

theorem boolA_ok {n : Int} {env : Env} {c : Expr} {b : Bool}
    (h : feval_boolA A noGraph O P n env c = .Ok b) : feval_boolA A' noGraph O P n env c = .Ok b := by
  rw [feval_boolA] at h ⊢
  rcases hv : fevalA A noGraph O P n env c with v | _ | _ <;> simp only [hv] at h <;> try cases h
  rw [Inox.FMono.fevalA_le hO hA hv]
  exact h

theorem boolA_stuck {n : Int} {env : Env} {c : Expr}
    (h : feval_boolA A noGraph O P n env c = .Stuck) :
    feval_boolA A' noGraph O P n env c = .Stuck := by
  rw [feval_boolA] at h ⊢
  rcases hv : fevalA A noGraph O P n env c with v | _ | _ <;> simp only [hv] at h <;> try cases h
  · rw [Inox.FMono.fevalA_le hO hA hv]; exact h
  · rw [(Inox.FMono.feval_mono_allA hO hA (Int.le_refl n) c env).stuck hv]

/-- Where both have values, the value of `e'` is related to that of `e`; where `e` is stuck, so is
`e'`. -/
theorem vup (hS : LeafUp S O P) {e e' : Expr} (h : PosR S e e') (n : Int) :
    ∀ env, (∀ v v', fevalA A noGraph O P n env e = .Ok v → fevalA A' noGraph O P n env e' = .Ok v' →
      VUp S v v') ∧
    (fevalA A noGraph O P n env e = .Stuck → fevalA A' noGraph O P n env e' = .Stuck) := by
  induction h with
  | refl e =>
    intro env
    refine ⟨fun v v' h1 h2 => ?_, fun h1 => ?_⟩
    · rw [Inox.FMono.fevalA_le hO hA h1] at h2; cases h2; exact .inl rfl
    · exact (Inox.FMono.feval_mono_allA hO hA (Int.le_refl n) e env).stuck h1
  | leaf hl =>
    intro env
    obtain ⟨p1, p2⟩ := hS.form _ _ hl
    rw [Inox.FMono.feval_propForm p1, Inox.FMono.feval_propForm p2]
    refine ⟨fun v v' h1 h2 => ?_, fun h1 => by cases h1⟩
    cases h1; cases h2
    exact .inr ⟨_, _, env, .leaf hl, p1, rfl, rfl⟩
  | and_ hs ht =>
    intro env
    rw [fevalA, fevalA]
    refine ⟨fun v v' h1 h2 => ?_, fun h1 => by cases h1⟩
    cases h1; cases h2
    exact .inr ⟨_, _, env, .and_ hs ht, rfl, rfl, rfl⟩
  | or_ hs ht =>
    intro env
    rw [fevalA, fevalA]
    refine ⟨fun v v' h1 h2 => ?_, fun h1 => by cases h1⟩
    cases h1; cases h2
    exact .inr ⟨_, _, env, .or_ hs ht, rfl, rfl, rfl⟩
  | not_ ha =>
    intro env
    rw [fevalA, fevalA]
    refine ⟨fun v v' h1 h2 => ?_, fun h1 => by cases h1⟩
    cases h1; cases h2
    exact .inr ⟨_, _, env, .not_ ha, rfl, rfl, rfl⟩
  | implies ha h =>
    intro env
    rw [fevalA, fevalA]
    refine ⟨fun v v' h1 h2 => ?_, fun h1 => by cases h1⟩
    cases h1; cases h2
    exact .inr ⟨_, _, env, .implies ha h, rfl, rfl, rfl⟩
  | if_ c h1 h2 =>
    intro env
    rw [fevalA, fevalA]
    refine ⟨fun v v' e1 e2 => ?_, fun e1 => by cases e1⟩
    cases e1; cases e2
    exact .inr ⟨_, _, env, .if_ c h1 h2, rfl, rfl, rfl⟩
  | forall_ ps h =>
    intro env
    rw [fevalA, fevalA]
    refine ⟨fun v v' e1 e2 => ?_, fun e1 => by cases e1⟩
    cases e1; cases e2
    exact .inr ⟨_, _, env, .forall_ ps h, rfl, rfl, rfl⟩
  | let_ x v _ ih =>
    intro env
    rw [fevalA, fevalA]
    rcases hv : fevalA A noGraph O P n env v with w | _ | _
    · rw [Inox.FMono.fevalA_le hO hA hv]
      exact ih _
    · rw [(Inox.FMono.feval_mono_allA hO hA (Int.le_refl n) v env).stuck hv]
      exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
    · exact ⟨fun _ _ h => (by cases h), fun h => by cases h⟩
  | ite c _ _ ih1 ih2 =>
    intro env
    rw [fevalA, fevalA]
    rcases hv : feval_boolA A noGraph O P n env c with x | _ | _
    · rw [boolA_ok hO hA hv]
      cases x
      · exact ih2 env
      · exact ih1 env
    · rw [boolA_stuck hO hA hv]
      exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
    · exact ⟨fun _ _ h => (by cases h), fun h => by cases h⟩
  | assume c _ ih =>
    intro env
    rw [fevalA, fevalA]
    rcases hv : feval_boolA A noGraph O P n env c with x | _ | _
    · rw [boolA_ok hO hA hv]
      cases x
      · exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
      · exact ih env
    · rw [boolA_stuck hO hA hv]
      exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
    · exact ⟨fun _ _ h => (by cases h), fun h => by cases h⟩
  | propAssume q _ ih =>
    intro env
    rw [fevalA, fevalA]
    rcases hv : A.as env q with _ | x
    · exact ⟨fun _ _ h => (by cases h), fun h => by cases h⟩
    · rw [hA.2 _ _ _ hv]
      cases x
      · exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
      · exact ih env

end

/-! ## Truth -/

theorem leafT_ok {r : Result Value} {k : Expr → Env → Result Bool} {b : Bool}
    (h : Inox.FMono.leafT r k = .Ok b) :
    r = .Ok (.BoolV b) ∨ ∃ t penv, r = .Ok (.PropV t penv) ∧ k t penv = .Ok b := by
  unfold Inox.FMono.leafT at h
  split at h <;> first | (cases h; exact .inl rfl) | exact .inr ⟨_, _, rfl, h⟩ | cases h

section
variable {A A' : Asm}

/-- An expression that isn't read as a proposition holds as its value does: where the values are
related and the propositions that they hold are related at one unit of fuel less. -/
theorem leaf_up (hO : O.Sound) (hA : A.Le A') (hL : Inox.FLocal.ALocal A)
    (hL' : Inox.FLocal.ALocal A') (hS : LeafUp S O P) {n : Int} {env : Env} {e e' : Expr}
    (he : Inox.FMono.propForm e = false) (he' : Inox.FMono.propForm e' = false)
    (hv : ∀ v v', fevalA A noGraph O P n env e = .Ok v → fevalA A' noGraph O P n env e' = .Ok v' →
      VUp S v v')
    (ih : 0 < n → ∀ t t', PosR S t t' → ∀ env0 b b',
      ftruthA A noGraph O P (n - 1) env0 t = .Ok b → ftruthA A' noGraph O P (n - 1) env0 t' = .Ok b' →
        b = true → b' = true)
    {b b' : Bool} (h1 : ftruthA A noGraph O P n env e = .Ok b)
    (h2 : ftruthA A' noGraph O P n env e' = .Ok b') (hb : b = true) : b' = true := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ he] at h1
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ he'] at h2
  rcases leafT_ok h1 with r1 | ⟨t1, p1, r1, k1⟩ <;>
    rcases leafT_ok h2 with r2 | ⟨t2, p2, r2, k2⟩ <;>
    rcases hv _ _ r1 r2 with hu | ⟨t, t', env0, hp, ht, hu1, hu2⟩ <;>
    (try cases hu) <;> (try cases hu1) <;> (try cases hu2)
  · exact hb
  · split at k1
    · cases k1
    · split at k1
      · next hpt =>
        simp only [show ¬ n ≤ 0 by omega, ↓reduceIte, hpt] at k2
        rw [Inox.FMono.ftruth_le hO hA k1] at k2
        cases k2; exact hb
      · cases k1
  · split at k1
    · cases k1
    · next hn0 =>
      rw [Inox.FLocal.ftruth_capture hL] at k1
      simp only [hn0, posR_propForm hS hp, ht, ↓reduceIte] at k2
      rw [Inox.FLocal.ftruth_capture hL'] at k2
      exact ih (by omega) _ _ hp env0 b b' k1 k2 hb

theorem truth_all {n : Int} {env : Env} :
    ∀ {es es' : List Expr}, es.length = es'.length →
    (∀ p ∈ es.zip es', ∀ b b', ftruthA A noGraph O P n env p.1 = .Ok b →
      ftruthA A' noGraph O P n env p.2 = .Ok b' → b = true → b' = true) →
      ∀ b b', ftruth_allA A noGraph O P n env es = .Ok b →
        ftruth_allA A' noGraph O P n env es' = .Ok b' → b = true → b' = true
  | [], [], _, _, _, _, _, h2, _ => by rw [ftruth_allA] at h2; cases h2; rfl
  | [], _ :: _, h, _, _, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _, _, _ => by simp at h
  | e :: es, e' :: es', hl, ih, b, b', h1, h2, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [ftruth_allA] at h1 h2
    rcases r1 : ftruthA A noGraph O P n env e with x | _ | _ <;> simp only [r1] at h1 <;>
      try cases h1
    rcases r2 : ftruthA A' noGraph O P n env e' with y | _ | _ <;> simp only [r2] at h2 <;>
      try cases h2
    cases x
    · simp only [Bool.false_eq_true, ↓reduceDIte] at h1; cases h1; cases hb
    · have hy := ih (e, e') List.mem_cons_self _ _ r1 r2 rfl
      subst hy
      simp only [↓reduceDIte] at h1 h2
      exact truth_all hl (fun p hp => ih p (List.mem_cons_of_mem _ hp)) _ _ h1 h2 hb

theorem truth_any {n : Int} {env : Env} :
    ∀ {es es' : List Expr}, es.length = es'.length →
    (∀ p ∈ es.zip es', ∀ b b', ftruthA A noGraph O P n env p.1 = .Ok b →
      ftruthA A' noGraph O P n env p.2 = .Ok b' → b = true → b' = true) →
      ∀ b b', ftruth_anyA A noGraph O P n env es = .Ok b →
        ftruth_anyA A' noGraph O P n env es' = .Ok b' → b = true → b' = true
  | [], [], _, _, _, _, h1, _, hb => by rw [ftruth_anyA] at h1; cases h1; cases hb
  | [], _ :: _, h, _, _, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _, _, _ => by simp at h
  | e :: es, e' :: es', hl, ih, b, b', h1, h2, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [ftruth_anyA] at h1 h2
    rcases r1 : ftruthA A noGraph O P n env e with x | _ | _ <;> simp only [r1] at h1 <;>
      try cases h1
    rcases r2 : ftruthA A' noGraph O P n env e' with y | _ | _ <;> simp only [r2] at h2 <;>
      try cases h2
    cases y
    · simp only [Bool.false_eq_true, ↓reduceDIte] at h2
      cases x
      · simp only [Bool.false_eq_true, ↓reduceDIte] at h1
        exact truth_any hl (fun p hp => ih p (List.mem_cons_of_mem _ hp)) _ _ h1 h2 hb
      · exact absurd (ih (e, e') List.mem_cons_self _ _ r1 r2 rfl) Bool.false_ne_true
    · simp only [↓reduceDIte] at h2; cases h2; rfl

/-- Under connectives, a proposition that holds with the leaves `l` holds with the leaves `l'`,
wherever the latter has a truth, with the same assignment of truth to quantifiers. -/
theorem connR_truth (hS : LeafUp S O P) {n : Int} {env : Env} {e e' : Expr} (h : ConnR S e e') :
    ∀ b b', ftruthA A noGraph O P n env e = .Ok b → ftruthA A noGraph O P n env e' = .Ok b' →
      b = true → b' = true := by
  induction h with
  | refl e => intro b b' h1 h2 hb; rw [h1] at h2; cases h2; exact hb
  | leaf hl => exact fun b b' h1 h2 => hS.truth A A (Asm.Le.refl _) _ _ hl n env b b' h1 h2
  | and_ hs _ ih =>
    intro b b' h1 h2
    rw [ftruthA] at h1 h2
    exact truth_all hs ih b b' h1 h2
  | or_ hs _ ih =>
    intro b b' h1 h2
    rw [ftruthA] at h1 h2
    exact truth_any hs ih b b' h1 h2
  | @not_ a a' ha ih =>
    intro b b' h1 h2 hb
    rw [ftruthA] at h1 h2
    rcases ra : ftruthA A noGraph O P n env a with x | _ | _ <;> simp only [ra] at h1 <;>
      cases h1
    rcases ra' : ftruthA A noGraph O P n env a' with y | _ | _ <;> simp only [ra'] at h2 <;>
      cases h2
    cases y
    · rfl
    · have hx := ih _ _ ra' ra rfl
      subst hx
      exact absurd hb Bool.false_ne_true
  | @implies a a' b₁ b₂ _ _ ih1 ih2 =>
    intro b b' h1 h2 hb
    rw [ftruthA] at h1 h2
    rcases ra : ftruthA A noGraph O P n env a with x | _ | _ <;> simp only [ra] at h1 <;>
      try cases h1
    rcases ra' : ftruthA A noGraph O P n env a' with y | _ | _ <;> simp only [ra'] at h2 <;>
      try cases h2
    cases y
    · simp only [Bool.false_eq_true, ↓reduceDIte] at h2; cases h2; rfl
    · have hx := ih1 _ _ ra' ra rfl
      subst hx
      simp only [↓reduceDIte] at h1 h2; exact ih2 _ _ h1 h2 hb
  | if_ c _ _ ih1 ih2 =>
    intro b b' h1 h2 hb
    rw [ftruthA] at h1 h2
    rcases ra : ftruthA A noGraph O P n env c with x | _ | _ <;> simp only [ra] at h1 h2 <;>
      try cases h1
    cases x
    · simp only [Bool.false_eq_true, ↓reduceDIte] at h1 h2; exact ih2 _ _ h1 h2 hb
    · simp only [↓reduceDIte] at h1 h2; exact ih1 _ _ h1 h2 hb

/-- **A proposition that holds with the leaves `l` holds with the leaves `l'`,** wherever the
latter has a truth at the same fuel, with assignments of truth to quantifiers under which the
quantifiers do so. -/
theorem posR_truth_at (hO : O.Sound) (hA : A.Le A') (hL : Inox.FLocal.ALocal A)
    (hL' : Inox.FLocal.ALocal A') (hS : LeafUp S O P) (hQ : AsmUp S A A') :
    ∀ (k : Nat) (n : Int), n.toNat = k → ∀ e e', PosR S e e' →
    ∀ env b b', ftruthA A noGraph O P n env e = .Ok b →
      ftruthA A' noGraph O P n env e' = .Ok b' → b = true → b' = true := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro n hn e e' h
  have ihn : 0 < n → ∀ t t', PosR S t t' → ∀ env0 b b',
      ftruthA A noGraph O P (n - 1) env0 t = .Ok b →
        ftruthA A' noGraph O P (n - 1) env0 t' = .Ok b' → b = true → b' = true :=
    fun hn0 => ihk _ (by omega) (n - 1) rfl
  induction h with
  | refl e =>
    intro env b b' h1 h2 hb
    rw [Inox.FMono.ftruth_le hO hA h1] at h2; cases h2; exact hb
  | leaf hl => exact fun env b b' h1 h2 => hS.truth A A' hA _ _ hl n env b b' h1 h2
  | and_ hs _ ih =>
    intro env b b' h1 h2
    rw [ftruthA] at h1 h2
    exact truth_all hs (fun p hp => ih p hp env) b b' h1 h2
  | or_ hs _ ih =>
    intro env b b' h1 h2
    rw [ftruthA] at h1 h2
    exact truth_any hs (fun p hp => ih p hp env) b b' h1 h2
  | @not_ a a' ha =>
    intro env b b' h1 h2 hb
    rw [ftruthA] at h1 h2
    rcases ra : ftruthA A noGraph O P n env a with x | _ | _ <;> simp only [ra] at h1 <;>
      cases h1
    rcases ra' : ftruthA A' noGraph O P n env a' with y | _ | _ <;> simp only [ra'] at h2 <;>
      cases h2
    cases y
    · rfl
    · have hx := connR_truth hS ha _ _ ra' (Inox.FMono.ftruth_le hO hA ra) rfl
      subst hx
      exact absurd hb Bool.false_ne_true
  | @implies a a' _ _ ha _ ih =>
    intro env b b' h1 h2 hb
    rw [ftruthA] at h1 h2
    rcases ra : ftruthA A noGraph O P n env a with x | _ | _ <;> simp only [ra] at h1 <;>
      try cases h1
    rcases ra' : ftruthA A' noGraph O P n env a' with y | _ | _ <;> simp only [ra'] at h2 <;>
      try cases h2
    cases y
    · simp only [Bool.false_eq_true, ↓reduceDIte] at h2; cases h2; rfl
    · have hx := connR_truth hS ha _ _ ra' (Inox.FMono.ftruth_le hO hA ra) rfl
      subst hx
      simp only [↓reduceDIte] at h1 h2; exact ih env _ _ h1 h2 hb
  | if_ c _ _ ih1 ih2 =>
    intro env b b' h1 h2 hb
    rw [ftruthA] at h1 h2
    rcases ra : ftruthA A noGraph O P n env c with x | _ | _ <;> simp only [ra] at h1 <;>
      try cases h1
    rw [Inox.FMono.ftruth_le hO hA ra] at h2
    cases x
    · simp only [Bool.false_eq_true, ↓reduceDIte] at h1 h2; exact ih2 env _ _ h1 h2 hb
    · simp only [↓reduceDIte] at h1 h2; exact ih1 env _ _ h1 h2 hb
  | forall_ ps h =>
    intro env b b' h1 h2 hb
    rw [ftruthA] at h1 h2
    split at h1
    · next x e1 =>
      split at h2
      · next y e2 => cases h1; cases h2; exact hQ ps _ _ h env _ _ e1 e2 hb
      · cases h2
    · cases h1
  | let_ x v h =>
    intro env b b' h1 h2 hb
    exact leaf_up hO hA hL hL' hS rfl rfl (vup hO hA hS (.let_ x v h) n env).1 ihn h1 h2 hb
  | ite c h1 h2 =>
    intro env b b' e1 e2 hb
    exact leaf_up hO hA hL hL' hS rfl rfl (vup hO hA hS (.ite c h1 h2) n env).1 ihn e1 e2 hb
  | assume c h =>
    intro env b b' h1 h2 hb
    exact leaf_up hO hA hL hL' hS rfl rfl (vup hO hA hS (.assume c h) n env).1 ihn h1 h2 hb
  | propAssume q h =>
    intro env b b' h1 h2 hb
    exact leaf_up hO hA hL hL' hS rfl rfl (vup hO hA hS (.propAssume q h) n env).1 ihn h1 h2 hb

/-- The instances of quantifiers related by `PosR` are related as their bodies are. -/
theorem inst_up (hO : O.Sound) (hA : A.Le A') (hL : Inox.FLocal.ALocal A)
    (hL' : Inox.FLocal.ALocal A') (hS : LeafUp S O P) (hQ : AsmUp S A A') {n : Int} {env : Env}
    {ps : List Param} {vs : List Value} {b b' : Expr} (h : PosR S b b') {x y : Bool}
    (h1 : ftinstanceA A noGraph O P n env ps vs b = .Ok x)
    (h2 : ftinstanceA A' noGraph O P n env ps vs b' = .Ok y) (hx : x = true) : y = true := by
  cases env with
  | Env tys vars =>
    unfold ftinstanceA at h1 h2
    dsimp only at h1 h2
    rcases hbs : bind_all (param_ids ps) vs with bs | _ | _ <;> simp only [hbs] at h1 h2 <;>
      try cases h1
    exact posR_truth_at hO hA hL hL' hS hQ _ n rfl b b' h _ x y h1 h2 hx

theorem inst_stuck (hO : O.Sound) (hA : A.Le A') (hS : LeafUp S O P) {n : Int} {env : Env}
    {ps : List Param} {vs : List Value} {b b' : Expr} (h : PosR S b b')
    (h1 : finstanceA A noGraph O P n env ps vs b = .Stuck) :
    finstanceA A' noGraph O P n env ps vs b' = .Stuck := by
  cases env with
  | Env tys vars =>
    unfold finstanceA at h1 ⊢
    dsimp only at h1 ⊢
    rcases hbs : bind_all (param_ids ps) vs with bs | _ | _ <;> simp only [hbs] at h1 ⊢
    · exact (vup hO hA hS h n _).2 h1
    · cases h1

end

/-! ## Quantifiers -/

/-- A quantifier that holds at a depth makes its counterpart hold, wherever the latter has a
truth: else an instance of the counterpart fails, so the instance of the quantifier, which isn't
stuck since the instance of the counterpart isn't, holds, against `posR_truth_at` at the depth
below. -/
theorem asmUp_asmD (hO : O.Sound) (hS : LeafUp S O P) :
    ∀ d, AsmUp S (asmD noGraph O P d) (asmC noGraph O P) := by
  intro d
  induction d with
  | zero => intro ps b b' _ env r r' h1; simp [asmD] at h1
  | node g ih =>
    intro ps b b' hp env r r' h1 h2 hr
    subst hr
    cases r'
    · exfalso
      obtain ⟨vs, -, hty, m2, hm2⟩ := (Inox.FLocal.asmC_false_iff hO).1 h2
      rcases Inox.FMono.asmD_node_inv h1 with ⟨hf, -⟩ | ⟨-, ht⟩
      · cases hf
      · have hle := Inox.FMono.asmD_le_asmC (G := noGraph) (P := P) hO (g (capture env (.Forall ps b)) ps b vs)
        obtain ⟨m1, hm1⟩ := ht vs (fun _ => hty) (fun _ _ ⟨m, hm⟩ => by
          rw [Inox.FLocal.finstance_capture (Inox.FLocal.asmD_local _)] at hm
          exact Inox.FMono.ftinstance_not_stuck hO hm2 ⟨m, inst_stuck hO hle hS hp hm⟩)
        rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm1
        have a1 := (Inox.FMono.ftinstance_mono hO (Asm.Le.refl _) (Int.le_max_left m1 m2)
          env ps vs b).ok hm1
        have a2 := (Inox.FMono.ftinstance_mono hO (Asm.Le.refl _) (Int.le_max_right m1 m2)
          env ps vs b').ok hm2
        exact Bool.false_ne_true (inst_up hO hle (Inox.FLocal.asmD_local _) Inox.FLocal.asmC_local
          hS (ih _ _ _ _) hp a1 a2 rfl)
    · rfl

/-! ## The polarity theorem -/

/-- **Polarity.** Where the leaves of `S` occur only in positive positions of `e'` in place of
those of `e`, and each leaf `l` holding makes its counterpart `l'` hold, `e` holding makes `e'`
hold, wherever `e'` holds or fails, with any fuel. -/
theorem posR_truth (hO : O.Sound) (hS : LeafUp S O P) {e e' : Expr} (h : PosR S e e')
    {env : Env} {n m : Int} {b' : Bool}
    (h1 : ftruthA (asmC noGraph O P) noGraph O P n env e = .Ok true)
    (h2 : ftruthA (asmC noGraph O P) noGraph O P m env e' = .Ok b') : b' = true := by
  have a1 := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_left n m) e env).ok h1
  have a2 := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_right n m) e' env).ok h2
  exact posR_truth_at hO (Asm.Le.refl _) Inox.FLocal.asmC_local Inox.FLocal.asmC_local hS
    (asmUp_asmD hO hS _) _ _ rfl e e' h env true b' a1 a2 rfl

/-- **Corollary.** Where `e'` fails, `e` doesn't hold, with any fuel: if the reading with the
leaves `l'` (the extensional one) has no solution, nor has the reading with the leaves `l`. -/
theorem posR_fails (hO : O.Sound) (hS : LeafUp S O P) {e e' : Expr} (h : PosR S e e')
    {env : Env} {m : Int} (h2 : ftruthA (asmC noGraph O P) noGraph O P m env e' = .Ok false) :
    ¬ ∃ n, ftruthA (asmC noGraph O P) noGraph O P n env e = .Ok true :=
  fun ⟨_, h1⟩ => Bool.false_ne_true (posR_truth hO hS h h1 h2)

/-! ## Strengthening the comparisons in positive positions

`strengthen σ e` reads each comparison `l` of `e` in a positive position as `σ l`; where `σ l`
holding makes `l` hold, `e` with its comparisons so read holding makes `e` hold. -/

/-- The comparisons: extensional equalities, memberships and inclusions. -/
def isCmp : Expr → Bool
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | _ => false

/-- `e` with each comparison `l` under connectives that is in a position of the polarity `pos` read
as `σ l`. -/
def strengthenC (σ : Expr → Expr) (pos : Bool) : Expr → Expr
  | .PropAnd es => .PropAnd (es.attach.map fun x => strengthenC σ pos x.1)
  | .PropOr es => .PropOr (es.attach.map fun x => strengthenC σ pos x.1)
  | .PropNot a => .PropNot (strengthenC σ (!pos) a)
  | .PropImplies a b => .PropImplies (strengthenC σ (!pos) a) (strengthenC σ pos b)
  | .PropIf c a b => .PropIf c (strengthenC σ pos a) (strengthenC σ pos b)
  | e => if pos && isCmp e then σ e else e
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem x.2; simp_wf; omega)
    | decreasing_tactic

/-- `e` with each comparison `l` in a positive position read as `σ l`. -/
def strengthen (σ : Expr → Expr) : Expr → Expr
  | .PropAnd es => .PropAnd (es.attach.map fun x => strengthen σ x.1)
  | .PropOr es => .PropOr (es.attach.map fun x => strengthen σ x.1)
  | .PropNot a => .PropNot (strengthenC σ false a)
  | .PropImplies a b => .PropImplies (strengthenC σ false a) (strengthen σ b)
  | .PropIf c a b => .PropIf c (strengthen σ a) (strengthen σ b)
  | .Forall ps b => .Forall ps (strengthen σ b)
  | .Let x v b => .Let x v (strengthen σ b)
  | .IfExpr c a b => .IfExpr c (strengthen σ a) (strengthen σ b)
  | .Assume c b => .Assume c (strengthen σ b)
  | .PropAssume q b => .PropAssume q (strengthen σ b)
  | e => if isCmp e then σ e else e
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem x.2; simp_wf; omega)
    | decreasing_tactic

/-- A comparison and its reading by `σ`. -/
def ByS (σ : Expr → Expr) (l l' : Expr) : Prop := isCmp l' = true ∧ l = σ l'

theorem posR_zip {S : Expr → Expr → Prop} {f : Expr → Expr} :
    ∀ (es : List Expr), (∀ x ∈ es, PosR S (f x) x) →
      (es.map f).length = es.length ∧ ∀ p ∈ (es.map f).zip es, PosR S p.1 p.2
  | [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | x :: es, h => by
    obtain ⟨hl, hz⟩ := posR_zip es fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨by simp, fun p hp => ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h x List.mem_cons_self
    · exact hz p hp

theorem connR_zip {S : Expr → Expr → Prop} {f g : Expr → Expr} :
    ∀ (es : List Expr), (∀ x ∈ es, ConnR S (f x) (g x)) →
      ∀ p ∈ (es.map f).zip (es.map g), ConnR S p.1 p.2
  | [], _ => fun _ h => by simp at h
  | x :: es, h => fun p hp => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h x List.mem_cons_self
    · exact connR_zip es (fun y hy => h y (List.mem_cons_of_mem _ hy)) p hp

/-- The comparisons under connectives read by `σ` are in positions of the polarity `pos`. -/
theorem connR_strengthenC (σ : Expr → Expr) (pos : Bool) (e : Expr) :
    if pos then ConnR (ByS σ) (strengthenC σ pos e) e
    else ConnR (ByS σ) e (strengthenC σ pos e) := by
  fun_induction strengthenC σ pos e with
  | case1 pos es ih =>
    rw [List.attach_map_val (f := strengthenC σ pos)]
    cases pos
    · exact .and_ (by simp) (by simpa using connR_zip (f := id) es fun x hx => ih ⟨x, hx⟩)
    · exact .and_ (by simp) (by simpa using connR_zip (g := id) es fun x hx => ih ⟨x, hx⟩)
  | case2 pos es ih =>
    rw [List.attach_map_val (f := strengthenC σ pos)]
    cases pos
    · exact .or_ (by simp) (by simpa using connR_zip (f := id) es fun x hx => ih ⟨x, hx⟩)
    · exact .or_ (by simp) (by simpa using connR_zip (g := id) es fun x hx => ih ⟨x, hx⟩)
  | case3 pos a ih => cases pos <;> exact .not_ ih
  | case4 pos a b ih1 ih2 => cases pos <;> exact .implies ih1 ih2
  | case5 pos c a b ih1 ih2 => cases pos <;> exact .if_ c ih1 ih2
  | case6 pos e _ _ _ _ _ h =>
    simp only [Bool.and_eq_true] at h
    rw [ite_eq_left h.1]; exact .leaf ⟨h.2, rfl⟩
  | case7 pos e => split <;> exact .refl e

/-- The comparisons read by `σ` are in positive positions. -/
theorem posR_strengthen (σ : Expr → Expr) (e : Expr) : PosR (ByS σ) (strengthen σ e) e := by
  fun_induction strengthen σ e with
  | case1 es ih =>
    rw [List.attach_map_val (f := strengthen σ)]
    obtain ⟨hl, hz⟩ := posR_zip es fun x hx => ih ⟨x, hx⟩
    exact .and_ hl hz
  | case2 es ih =>
    rw [List.attach_map_val (f := strengthen σ)]
    obtain ⟨hl, hz⟩ := posR_zip es fun x hx => ih ⟨x, hx⟩
    exact .or_ hl hz
  | case3 a => exact .not_ (connR_strengthenC σ false a)
  | case4 a b ih => exact .implies (connR_strengthenC σ false a) ih
  | case5 c a b ih1 ih2 => exact .if_ c ih1 ih2
  | case6 ps b ih => exact .forall_ ps ih
  | case7 x v b ih => exact .let_ x v ih
  | case8 c a b ih1 ih2 => exact .ite c ih1 ih2
  | case9 c b ih => exact .assume c ih
  | case10 q b ih => exact .propAssume q ih
  | case11 e _ _ _ _ _ _ _ _ _ _ h => exact .leaf ⟨h, rfl⟩
  | case12 e _ _ _ _ _ _ _ _ _ _ _ => exact .refl e


/-- **Corollary for readings of the comparisons.** Where `e` fails, `e` with each comparison `l`
in a positive position read as `σ l`, which holding makes `l` hold, doesn't hold. -/
theorem strengthen_fails (hO : O.Sound) {σ : Expr → Expr} (hσ : LeafUp (ByS σ) O P) {e : Expr}
    {env : Env} {m : Int} (h2 : ftruthA (asmC noGraph O P) noGraph O P m env e = .Ok false) :
    ¬ ∃ n, ftruthA (asmC noGraph O P) noGraph O P n env (strengthen σ e) = .Ok true :=
  posR_fails hO hσ (posR_strengthen σ e) h2

/-! ## Comparisons only in positive positions

`positiveOnly n e` checks, with the fuel `n`, that every comparison of `e` (`isCmp`) is in a
position that `strengthen` reaches: none is under one negation, or on the left of an implication
that is itself in a positive position, in a condition, an equivalence, the value of a binding, an argument, the body of a lambda, an operand of
a comparison, or a type, such as the refinement of a parameter of a quantifier. So, where it holds,
`strengthen σ e` reads every comparison of `e` by `σ`: it has no comparison but those of the
readings `σ l` (`positiveOnly_strengthen`). -/

/-- The types that `T` is made of, one level down. -/
def tySubs : Ty → List Ty
  | .TupleType Ts | .ADTType _ Ts => Ts
  | .SetType A | .BagType A | .RefinementType _ A _ => [A]
  | .MapType A B => [A, B]
  | .FunctionType As B => As ++ [B]
  | .PiType ps B | .SigmaType ps B => ps.map (fun | .Param _ T => T) ++ [B]
  | _ => []

/-- The expressions of the refinements of `T`, one level down. -/
def tyExprs : Ty → List Expr
  | .RefinementType _ _ p => [p]
  | _ => []

/-- The types that `e` mentions, one level down: those of the parameters of its lambdas and
quantifiers, its type arguments and the types of its literals of collections. -/
def tysOf : Expr → List Ty
  | .Lambda ps _ | .Forall ps _ => ps.map fun | .Param _ T => T
  | .UninterpretedCall _ tps _ | .FunctionInvocation _ tps _ | .ADT _ tps _ => tps
  | .FiniteSet _ T | .FiniteBag _ T => [T]
  | .FiniteMap _ _ K V => [K, V]
  | _ => []

mutual
/-- The type `T` has no comparison, as far as the fuel goes. -/
def cmpFreeT : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => (tySubs T).all (cmpFreeT n) && (tyExprs T).all (cmpFree n)

/-- `e` has no comparison, in its types too, as far as the fuel goes. -/
def cmpFree : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => !isCmp e && (Inox.PropRead.subs e).all (cmpFree n) && (tysOf e).all (cmpFreeT n)
end

/-- Every comparison of `e` is under connectives, in a position of the polarity `pos`, and has no
comparison in its operands. -/
def polarOnly : Nat → Bool → Expr → Bool
  | 0, _, _ => false
  | n + 1, pos, e => match e with
    | .PropAnd es | .PropOr es => es.all (polarOnly n pos)
    | .PropNot a => polarOnly n (!pos) a
    | .PropImplies a b => polarOnly n (!pos) a && polarOnly n pos b
    | .PropIf c a b => cmpFree n c && polarOnly n pos a && polarOnly n pos b
    | e => if pos && isCmp e then (Inox.PropRead.subs e).all (cmpFree n) else cmpFree (n + 1) e

/-- Every comparison of `e` is in a positive position, which `strengthen` reaches, and has no
comparison in its operands. -/
def positiveOnly : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .PropAnd es | .PropOr es => es.all (positiveOnly n)
    | .PropNot a => polarOnly n false a
    | .PropImplies a b => polarOnly n false a && positiveOnly n b
    | .PropIf c a b | .IfExpr c a b => cmpFree n c && positiveOnly n a && positiveOnly n b
    | .Forall ps b => (ps.all fun | .Param _ T => cmpFreeT n T) && positiveOnly n b
    | .Let _ v b | .Assume v b | .PropAssume v b => cmpFree n v && positiveOnly n b
    | e => if isCmp e then (Inox.PropRead.subs e).all (cmpFree n) else cmpFree (n + 1) e

theorem cmpFree_mono : ∀ n m, n ≤ m →
    (∀ e, cmpFree n e = true → cmpFree m e = true) ∧
    (∀ T, cmpFreeT n T = true → cmpFreeT m T = true)
  | 0, _, _ => ⟨fun _ h => by simp [cmpFree] at h, fun _ h => by simp [cmpFreeT] at h⟩
  | n + 1, m + 1, hm => by
    have ih := cmpFree_mono n m (by omega)
    refine ⟨fun e h => ?_, fun T h => ?_⟩
    · simp only [cmpFree, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨⟨h.1.1, fun x hx => ih.1 x (h.1.2 x hx)⟩, fun x hx => ih.2 x (h.2 x hx)⟩
    · simp only [cmpFreeT, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨fun x hx => ih.2 x (h.1 x hx), fun x hx => ih.1 x (h.2 x hx)⟩

/-- The expressions on which `strengthen` and `positiveOnly` go down. -/
def strengthens : Expr → Bool
  | .PropAnd _ | .PropOr _ | .PropNot _ | .PropImplies _ _ | .PropIf _ _ _ | .Forall _ _ | .Let _ _ _
  | .IfExpr _ _ _ | .Assume _ _ | .PropAssume _ _ => true
  | _ => false

theorem strengthen_leaf (σ : Expr → Expr) {e : Expr} (h : strengthens e = false) :
    strengthen σ e = if isCmp e then σ e else e := by
  cases e <;> simp_all [strengthens, strengthen]

theorem positiveOnly_leaf (n : Nat) {e : Expr} (h : strengthens e = false) :
    positiveOnly (n + 1) e =
      if isCmp e then (Inox.PropRead.subs e).all (cmpFree n) else cmpFree (n + 1) e := by
  cases e <;> simp_all [strengthens, positiveOnly]

/-- The expressions on which `strengthenC` and `polarOnly` go down. -/
def connective : Expr → Bool
  | .PropAnd _ | .PropOr _ | .PropNot _ | .PropImplies _ _ | .PropIf _ _ _ => true
  | _ => false

/-- Where every comparison of `e` is under connectives in a position of the polarity `pos`,
`strengthenC σ pos e` has no comparison where the readings `σ l` of the comparisons have none. -/
theorem polarOnly_strengthenC (σ : Expr → Expr) {k : Nat}
    (hσ : ∀ l, isCmp l = true → cmpFree k (σ l) = true) :
    ∀ n pos e, polarOnly n pos e = true → cmpFree (n + k) (strengthenC σ pos e) = true
  | 0, _, _, h => by simp [polarOnly] at h
  | n + 1, pos, e, h => by
    have ih := polarOnly_strengthenC σ hσ n
    have mono := fun e (h : cmpFree n e = true) => (cmpFree_mono n (n + k) (by omega)).1 e h
    rcases hs : connective e
    · have h' : (if pos && isCmp e then (Inox.PropRead.subs e).all (cmpFree n)
          else cmpFree (n + 1) e) = true := by
        cases e <;> simp_all [connective, polarOnly]
      have e' : strengthenC σ pos e = if pos && isCmp e then σ e else e := by
        cases e <;> simp_all [connective, strengthenC]
      rw [e']
      split
      · next hc =>
        exact (cmpFree_mono k _ (by omega)).1 _ (hσ e (Bool.and_eq_true _ _ ▸ hc).2)
      · next hc =>
        rw [ite_eq_right hc] at h'
        exact (cmpFree_mono (n + 1) _ (by omega)).1 _ h'
    · cases e <;> simp only [connective, Bool.false_eq_true] at hs <;>
        simp only [polarOnly, Bool.and_eq_true, List.all_eq_true] at h <;>
        rw [strengthenC] <;> rw [show n + 1 + k = (n + k) + 1 by omega] <;>
        simp [cmpFree, isCmp, tysOf, Inox.PropRead.subs] <;>
        first
          | exact fun x hx => ih _ x (h x hx)
          | exact ih _ _ h
          | exact ⟨mono _ h.1.1, ih _ _ h.1.2, ih _ _ h.2⟩
          | exact ⟨ih _ _ h.1, ih _ _ h.2⟩

/-- **Every comparison is read by `σ`.** Where every comparison of `e` is in a positive position,
`strengthen σ e` has no comparison where the readings `σ l` of the comparisons have none. -/
theorem positiveOnly_strengthen (σ : Expr → Expr) {k : Nat}
    (hσ : ∀ l, isCmp l = true → cmpFree k (σ l) = true) :
    ∀ n e, positiveOnly n e = true → cmpFree (n + k) (strengthen σ e) = true
  | 0, _, h => by simp [positiveOnly] at h
  | n + 1, e, h => by
    have ih := positiveOnly_strengthen σ hσ n
    have mono := fun e (h : cmpFree n e = true) => (cmpFree_mono n (n + k) (by omega)).1 e h
    have monoT := fun T (h : cmpFreeT n T = true) => (cmpFree_mono n (n + k) (by omega)).2 T h
    rcases hs : strengthens e
    · rw [positiveOnly_leaf n hs] at h
      rw [strengthen_leaf σ hs]
      split
      · exact (cmpFree_mono k _ (by omega)).1 _ (hσ e (by assumption))
      · next hc =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        exact (cmpFree_mono (n + 1) _ (by omega)).1 _ h
    · cases e <;> simp only [strengthens, Bool.false_eq_true] at hs <;>
        simp only [positiveOnly, Bool.and_eq_true, List.all_eq_true] at h <;>
        rw [strengthen] <;> rw [show n + 1 + k = (n + k) + 1 by omega] <;>
        simp [cmpFree, isCmp, tysOf, Inox.PropRead.subs] <;>
        first
          | exact fun x hx => ih x (h x hx)
          | exact polarOnly_strengthenC σ hσ n _ _ h
          | exact ⟨mono _ h.1.1, ih _ h.1.2, ih _ h.2⟩
          | exact ⟨ih _ h.2, fun x hx => by cases x; exact monoT _ (h.1 _ hx)⟩
          | exact ⟨mono _ h.1, ih _ h.2⟩
          | exact ⟨polarOnly_strengthenC σ hσ n _ _ h.1, ih _ h.2⟩

/-! ## An instance: comparisons by relations that imply them

A comparison `l` read as `l ∧ q l`, by a relation that is the comparison and more, holding makes
the comparison hold. -/

theorem isCmp_propForm {l : Expr} (h : isCmp l = true) : Inox.FMono.propForm l = true := by
  cases l <;> simp_all [isCmp, Inox.FMono.propForm]

theorem andWith_up (hO : O.Sound) (q : Expr → Expr) :
    LeafUp (ByS fun l => .PropAnd [l, q l]) O P where
  form := by rintro _ l ⟨hl, rfl⟩; exact ⟨rfl, isCmp_propForm hl⟩
  truth := by
    rintro A A' hA _ l ⟨-, rfl⟩ n env x y h1 h2 rfl
    rw [ftruthA, ftruth_allA] at h1
    rcases r1 : ftruthA A noGraph O P n env l with z | _ | _ <;>
      simp only [r1] at h1 <;> try cases h1
    cases z
    · simp only [Bool.false_eq_true, ↓reduceDIte] at h1; cases h1
    · rw [Inox.FMono.ftruth_le hO hA r1] at h2; cases h2; rfl

end Inox.Polarity
