/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.RulesOnce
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
# The recognizers of `Dispatched`, `SameLambda` and `Witness`, with the steps in tables

The recognizers search all steps of the certificate for those about a term, at each term that they come
to (`dTrueC`, `dFalseC`, `sameC`). The functions here look these steps up in a table (`StepTab`).
Each is the function it replaces, by induction on the fuel (`dispatchedBM_eq`, `sameLambdaBM_eq`,
`witnessBM_eq`). The check makes the table once for all facts.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics

/-- The terms that the step is about: its constant, and what it defines this as. -/
def CStep.keys : CStep → List SmtTerm
  | .define c rhs | .defineGuarded c _ rhs | .defineGuardedR c _ rhs => [c, rhs]
  | .root c | .enables c _ => [c]
  | .other => []

/-- The clauses `B`, also in a table, and the steps by the terms that they are about. -/
structure StepTab where
  B : List SmtTerm
  clauses : LitMap
  steps : @Std.HashMap SmtTerm (List CStep) smtBEq _

/-- `u` is one of the clauses. -/
def StepTab.has (T : StepTab) (u : SmtTerm) : Bool := T.clauses[u]?.isSome

/-- The steps about `u`. -/
def StepTab.at (T : StepTab) (u : SmtTerm) : List CStep := T.steps[u]?.getD []

/-- The table of the steps `F`, by the terms that they are about. -/
def stepsBy (F : List CStep) : @Std.HashMap SmtTerm (List CStep) smtBEq _ :=
  (F.flatMap fun st => st.keys.map (·, st)).foldl
    (fun m p => m.insert p.1 (p.2 :: m[p.1]?.getD [])) ∅

/-- The tables of the clauses `B` and of the steps `F`. -/
def stepTab (B : List SmtTerm) (F : List CStep) : StepTab :=
  { B, clauses := B.foldl (fun m b => m.insert b true) ∅, steps := stepsBy F }

/-- `T` has the clauses `B` and the steps `F`. -/
structure StepTab.Ok (T : StepTab) (B : List SmtTerm) (F : List CStep) : Prop where
  base : T.B = B
  has : ∀ u, T.has u = B.any (fun b => decide (b = u))
  steps : ∀ u st, st ∈ T.at u ↔ st ∈ F ∧ u ∈ st.keys

theorem smtBEq_eq (a b : SmtTerm) : (@BEq.beq _ smtBEq a b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, smtBEq_iff, decide_eq_true_iff]

theorem stepTab_ok (B : List SmtTerm) (F : List CStep) : (stepTab B F).Ok B F := by
  refine ⟨rfl, fun u => ?_, fun u st => ?_⟩
  · have h : ∀ (B : List SmtTerm) (m : LitMap), (B.foldl (fun m b => m.insert b true) m)[u]?.isSome =
        (m[u]?.isSome || B.any (fun b => decide (b = u))) := by
      intro B
      induction B with
      | nil => simp
      | cons b B ih =>
        intro m
        rw [List.foldl_cons, ih, @Std.HashMap.getElem?_insert _ _ smtBEq _ _, smtBEq_eq, List.any_cons]
        by_cases hb : b = u <;> simp [hb]
    simpa [StepTab.has, stepTab] using h B ∅
  · have h : ∀ (ps : List (SmtTerm × CStep)) (m : @Std.HashMap SmtTerm (List CStep) smtBEq _),
        st ∈ ((ps.foldl (fun m p => m.insert p.1 (p.2 :: m[p.1]?.getD [])) m)[u]?.getD []) ↔
          st ∈ m[u]?.getD [] ∨ (u, st) ∈ ps := by
      intro ps
      induction ps with
      | nil => simp
      | cons p ps ih =>
        intro m
        obtain ⟨k, s⟩ := p
        rw [List.foldl_cons, ih, @Std.HashMap.getElem?_insert _ _ smtBEq _ _, smtBEq_eq, List.mem_cons]
        by_cases hk : k = u
        · subst hk; simp [or_assoc, or_left_comm]
        · have hk' : ¬ u = k := fun e => hk e.symm
          simp [hk, hk']
    have := h (F.flatMap fun st => st.keys.map (·, st)) ∅
    simp only [StepTab.at, stepTab, stepsBy, this]
    simp [List.mem_flatMap, and_comm]

/-- Whether one of the steps is of `f`, which only holds of steps about `u`. -/
theorem StepTab.Ok.any_at {T : StepTab} {B : List SmtTerm} {F : List CStep} (h : T.Ok B F)
    {u : SmtTerm} {f : CStep → Bool} (hf : ∀ st, f st = true → u ∈ st.keys) :
    (T.at u).any f = F.any f := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨st, hs, he⟩ => ⟨st, ((h.steps u st).mp hs).1, he⟩,
    fun ⟨st, hs, he⟩ => ⟨st, (h.steps u st).mpr ⟨hs, hf st he⟩, he⟩⟩

/-- Whether one of the steps is of `f`, which only holds of steps about `a` or `b`. -/
theorem StepTab.Ok.any_at₂ {T : StepTab} {B : List SmtTerm} {F : List CStep} (h : T.Ok B F)
    {a b : SmtTerm} {f : CStep → Bool} (hf : ∀ st, f st = true → a ∈ st.keys ∨ b ∈ st.keys) :
    (T.at a ++ T.at b).any f = F.any f := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨st, hs, he⟩
    rcases List.mem_append.mp hs with hs | hs <;> exact ⟨st, ((h.steps _ st).mp hs).1, he⟩
  · rintro ⟨st, hs, he⟩
    refine ⟨st, List.mem_append.mpr ((hf st he).imp (fun hk => ?_) fun hk => ?_), he⟩ <;>
      exact (h.steps _ st).mpr ⟨hs, hk⟩

/-- Whether one of the clauses says that `a` and `b` are equal. -/
theorem StepTab.Ok.hasEq {T : StepTab} {B : List SmtTerm} {F : List CStep} (h : T.Ok B F)
    (a b : SmtTerm) : (T.has (.eq a b) || T.has (.eq b a)) =
      B.any (fun t => match t with
        | .eq x y => decide ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
        | _ => false) := by
  rw [h.has, h.has, Bool.eq_iff_iff, Bool.or_eq_true, List.any_eq_true, List.any_eq_true,
    List.any_eq_true]
  constructor
  · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩) <;> obtain rfl := of_decide_eq_true he <;>
      exact ⟨_, ht, by simp⟩
  · rintro ⟨t, ht, he⟩
    split at he
    · next x y =>
      rcases of_decide_eq_true he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨_, ht, by simp⟩
      · exact .inr ⟨_, ht, by simp⟩
    · cases he

/-- The hash of the top two levels of a term, for tables of a few hundred terms where most of the terms
looked up are missing. -/
@[instance_reducible] def topHash : Hashable SmtTerm := ⟨smtHashD 2⟩

/-- Terms, by `topHash`. -/
abbrev TermSet := @Std.HashSet SmtTerm smtBEq topHash

theorem TermSet.contains_insert (s : TermSet) (a u : SmtTerm) :
    (s.insert a).contains u = (decide (a = u) || s.contains u) := by
  rw [@Std.HashSet.contains_insert _ smtBEq topHash _
    (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
    (@instLawfulHashableOfLawfulBEq _ smtBEq topHash smtBEq_lawful), smtBEq_eq]

/-- The literals `K`, with the terms that they say hold and those that they say don't in tables. -/
structure KTab where
  K : List (SmtTerm × Bool) := []
  holds : TermSet := ∅
  fails : TermSet := ∅

/-- The table with the literal `p`. -/
def KTab.add (T : KTab) (p : SmtTerm × Bool) : KTab where
  K := p :: T.K
  holds := if p.2 then T.holds.insert p.1 else T.holds
  fails := match p with
    | (.not u, true) => T.fails.insert u
    | (_, true) => T.fails
    | (u, false) => T.fails.insert u

/-- The table of the literals `K`. -/
def kTab (K : List (SmtTerm × Bool)) : KTab := K.foldr (fun p T => T.add p) {}

/-- `termTrueIn`, with the literals in tables. -/
def KTab.isTrue (T : KTab) (prem t : SmtTerm) : Bool :=
  decide (t = .Boolean true) || decide (t = prem) || T.holds.contains t

/-- Whether a literal says that `u` doesn't hold. -/
def KTab.isFalse (T : KTab) (u : SmtTerm) : Bool := T.fails.contains u

/-- `termEqIn`, with the literals in tables. -/
def KTab.equal (T : KTab) (a b : SmtTerm) : Bool :=
  decide (a = b) || T.holds.contains (.eq a b) || T.holds.contains (.eq b a)

theorem kTab_K (K : List (SmtTerm × Bool)) : (kTab K).K = K := by
  induction K with
  | nil => rfl
  | cons p K ih => exact congrArg (p :: ·) ih

theorem kTab_add (K : List (SmtTerm × Bool)) (p : SmtTerm × Bool) : (kTab K).add p = kTab (p :: K) := rfl

theorem kTab_append (L K : List (SmtTerm × Bool)) :
    L.foldr (fun p T => T.add p) (kTab K) = kTab (L ++ K) := List.foldr_append.symm

theorem kTab_holds (u : SmtTerm) (K : List (SmtTerm × Bool)) :
    (kTab K).holds.contains u = K.contains (u, true) := by
  induction K with
  | nil => simp [kTab]
  | cons p K ih =>
    obtain ⟨t, b⟩ := p
    rw [← kTab_add, List.contains_cons, ← ih]
    cases b
    · simp [KTab.add]
    · show ((kTab K).holds.insert t).contains u = _
      rw [TermSet.contains_insert]
      simp [eq_comm, Bool.beq_eq_decide_eq]

theorem kTab_fails (u : SmtTerm) (K : List (SmtTerm × Bool)) :
    (kTab K).isFalse u = (K.contains (u, false) || K.contains (.not u, true)) := by
  induction K with
  | nil => simp [kTab, KTab.isFalse]
  | cons p K ih =>
    rw [← kTab_add, List.contains_cons, List.contains_cons]
    simp only [KTab.isFalse] at ih ⊢
    simp only [KTab.add]
    split
    · rw [TermSet.contains_insert, ih]
      simp [Bool.beq_eq_decide_eq, eq_comm, Bool.or_left_comm]
    · next h =>
      have hne : ¬ SmtTerm.not u = _ := fun e => h u e.symm
      simp [ih, Bool.beq_eq_decide_eq, hne]
    · rw [TermSet.contains_insert, ih]
      simp [Bool.beq_eq_decide_eq, eq_comm, Bool.or_assoc]

theorem kTab_isTrue (K : List (SmtTerm × Bool)) (prem t : SmtTerm) :
    (kTab K).isTrue prem t = termTrueIn K prem t := by
  simp only [KTab.isTrue, termTrueIn, kTab_holds]

theorem kTab_equal (K : List (SmtTerm × Bool)) (a b : SmtTerm) :
    (kTab K).equal a b = termEqIn K a b := by
  simp only [KTab.equal, termEqIn, kTab_holds]

theorem kTab_false (K : List (SmtTerm × Bool)) (prem u : SmtTerm) (z : Bool) :
    (z || ((kTab K).isFalse u || decide (.not u = prem))) =
      (z || K.contains (u, false) || termTrueIn K prem (.not u)) := by
  rw [kTab_fails, termTrueIn, decide_eq_false (by simp : ¬ SmtTerm.not u = .Boolean true)]
  cases z <;> cases K.contains (u, false) <;> cases K.contains (.not u, true) <;> simp

mutual
/-- `dTrueC`, with the clauses, the steps and the literals in tables. -/
def dTrueM (T : StepTab) (K : KTab) (prem : SmtTerm) :
    Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, u =>
    (K.isTrue prem u ||
      T.has u ||
      (match u with
       | .not a => dFalseM T K prem n a
       | .or a b => dTrueM T K prem n a || dTrueM T K prem n b
       | .and a b => dTrueM T K prem n a && dTrueM T K prem n b
       | .imp a b => dFalseM T K prem n a || dTrueM T K prem n b
       | .eq a b => sameM T K prem [] [] n a b
       | _ => false) ||
      (T.at u).any fun st =>
        match st with
        | .root c => decide (c = u)
        | .define c rhs =>
          decide (c = u) && dTrueM T K prem n (rhs)
        | .defineGuarded c g rhs =>
          let g' := g
          let rhs' := rhs
          decide (c = u) &&
            decide (__smtx_typeof g' = SmtType.Bool) &&
            (dFalseM T K prem n g' ||
              dTrueM T K prem n rhs' ||
              dTrueM T (K.add (g', true)) prem n rhs')
        | .defineGuardedR c g rhs =>
          decide (c = u) &&
            dTrueM T K prem n (g) &&
            dTrueM T K prem n (rhs)
        | .enables c bs =>
          decide (c = u) &&
            bs.any fun b => dTrueM T K prem n (b)
        | _ => false) &&
    decide (__smtx_typeof u = SmtType.Bool)

/-- `dFalseC`, with the clauses, the steps and the literals in tables. -/
def dFalseM (T : StepTab) (K : KTab) (prem : SmtTerm) :
    Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, u =>
    (decide (u = .Boolean false) ||
      (K.isFalse u || decide (.not u = prem)) ||
      (match u with
       | .not a => dTrueM T K prem n a
       | .and a b => dFalseM T K prem n a || dFalseM T K prem n b
       | .or a b => dFalseM T K prem n a && dFalseM T K prem n b
       | .imp a b => dTrueM T K prem n a && dFalseM T K prem n b
       | _ => false) ||
      (T.at u).any fun st =>
        match st with
        | .define c rhs =>
          decide (c = u) && dFalseM T K prem n (rhs)
        | .defineGuarded c g rhs =>
          decide (c = u) &&
            dTrueM T K prem n (g) &&
            dFalseM T K prem n (rhs)
        | .defineGuardedR c g rhs =>
          decide (c = u) &&
            dTrueM T K prem n (g) &&
            dFalseM T K prem n (rhs)
        | _ => false) &&
    decide (__smtx_typeof u = SmtType.Bool)

/-- `sameC`, with the clauses, the steps and the literals in tables. -/
def sameM (T : StepTab) (K : KTab) (prem : SmtTerm)
    (sa sb : List SmtTerm) : Nat → SmtTerm → SmtTerm → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    (K.equal a b ||
      (T.has (.eq a b) || T.has (.eq b a)) ||
      (T.at a ++ T.at b).any fun st =>
        match st with
        | .define c rhs =>
          let c' := c
          let rhs' := rhs
          (decide (c' = a) || decide (rhs' = a) || decide (c' = b) || decide (rhs' = b)) &&
          ((decide (c' = a) && (sb.isEmpty && !sa.contains rhs') && sameM T K prem (a :: sa) sb n rhs' b) ||
           (decide (rhs' = a) && (sb.isEmpty && !sa.contains c') && sameM T K prem (a :: sa) sb n c' b) ||
           (decide (c' = b) && ((!sb.isEmpty || inEqC T.B K.K a) && !sb.contains rhs') &&
             sameM T K prem sa (b :: sb) n a rhs') ||
           (decide (rhs' = b) && ((!sb.isEmpty || inEqC T.B K.K a) && !sb.contains c') &&
             sameM T K prem sa (b :: sb) n a c')) &&
          (nonRegTerm c' && nonRegTerm rhs')
        | .defineGuarded c g rhs =>
          let c' := c
          let rhs' := rhs
          (decide (c' = a) || decide (rhs' = a) || decide (c' = b) || decide (rhs' = b)) &&
          dTrueM T K prem n (g) &&
          ((decide (c' = a) && (sb.isEmpty && !sa.contains rhs') && sameM T K prem (a :: sa) sb n rhs' b) ||
           (decide (rhs' = a) && (sb.isEmpty && !sa.contains c') && sameM T K prem (a :: sa) sb n c' b) ||
           (decide (c' = b) && ((!sb.isEmpty || inEqC T.B K.K a) && !sb.contains rhs') &&
             sameM T K prem sa (b :: sb) n a rhs') ||
           (decide (rhs' = b) && ((!sb.isEmpty || inEqC T.B K.K a) && !sb.contains c') &&
             sameM T K prem sa (b :: sb) n a c')) &&
          (nonRegTerm c' && nonRegTerm rhs')
        | .defineGuardedR c g rhs =>
          let c' := c
          let rhs' := rhs
          (decide (c' = a) || decide (rhs' = a) || decide (c' = b) || decide (rhs' = b)) &&
          dTrueM T K prem n (g) &&
          ((decide (c' = a) && (sb.isEmpty && !sa.contains rhs') && sameM T K prem (a :: sa) sb n rhs' b) ||
           (decide (rhs' = a) && (sb.isEmpty && !sa.contains c') && sameM T K prem (a :: sa) sb n c' b) ||
           (decide (c' = b) && ((!sb.isEmpty || inEqC T.B K.K a) && !sb.contains rhs') &&
             sameM T K prem sa (b :: sb) n a rhs') ||
           (decide (rhs' = b) && ((!sb.isEmpty || inEqC T.B K.K a) && !sb.contains c') &&
             sameM T K prem sa (b :: sb) n a c')) &&
          (nonRegTerm c' && nonRegTerm rhs')
        | _ => false) &&
    (nonRegTerm a && nonRegTerm b && decide (__smtx_typeof a = __smtx_typeof b))

end

/-- `sameTermC`, with the clauses, the steps and the literals in tables. -/
def sameTermM (T : StepTab) (K : KTab) (prem : SmtTerm) (n : Nat)
    (a b : SmtTerm) : Bool :=
  sameM T K prem [] [] n a b

/-- `contraC`, with the clauses, the steps and the literals in tables. -/
def contraM (T : StepTab) (K : KTab) (prem : SmtTerm) (fuel : Nat) : Bool :=
  K.isTrue prem (.Boolean false) ||
  dFalseM T K prem fuel prem ||
  K.K.any (fun p =>
    (p.2 && dFalseM T K prem fuel p.1) ||
    (!p.2 && dTrueM T K prem fuel p.1) ||
    match asNeqLit? p with
    | some (x, y) => sameTermM T K prem fuel x y
    | none => false) ||
  T.B.any (fun b => dFalseM T K prem fuel (b))

/-- `sameNeqC`, with the clauses, the steps and the literals in tables. -/
def sameNeqM (T : StepTab) (K : KTab) (prem : SmtTerm) (fuel : Nat)
    (x y : SmtTerm) : Bool :=
  dTrueM T K prem fuel (.not (.eq x y)) ||
  dTrueM T K prem fuel (.not (.eq y x)) ||
  (K.K.any (fun p => match asNeqLit? p with
    | some (a, b) =>
      (sameTermM T K prem fuel x a && sameTermM T K prem fuel y b) ||
      (sameTermM T K prem fuel x b && sameTermM T K prem fuel y a)
    | none => false)) ||
  (conjuncts prem).any fun q => match asNeqLit? (q, true) with
    | some (a, b) =>
      (sameTermM T K prem fuel x a && sameTermM T K prem fuel y b) ||
      (sameTermM T K prem fuel x b && sameTermM T K prem fuel y a)
    | none => false

/-- `boolFromTermC`, with the clauses, the steps and the literals in tables. -/
def boolFromTermM (T : StepTab) (K : KTab) (prem : SmtTerm) (fuel : Nat)
    (q : SmtTerm) : Bool :=
  dTrueM T K prem fuel q ||
  (match asEq q with
   | some (x, y) => sameTermM T K prem fuel x y
   | none => false) ||
  (match asNeqLit? (q, true) with
   | some (x, y) => decide (__smtx_typeof q = SmtType.Bool) && sameNeqM T K prem fuel x y
   | none => false)

/-- `witConcC`, with the clauses, the steps and the literals in tables. -/
def witConcM (T : StepTab) (K : KTab) (prem : SmtTerm) (fuel : Nat)
    (wcConc concl : SmtTerm) : Bool :=
  decide (__smtx_typeof concl = SmtType.Bool) &&
  (disjuncts wcConc).all fun d1 =>
    let Kd := ((conjuncts d1).map (·, true)).foldr (fun p K => K.add p) K
    dTrueM T Kd prem fuel concl ||
    contraM T Kd prem fuel ||
    (disjuncts concl).any fun d2 =>
      (conjuncts d2).all fun c2 => boolFromTermM T Kd prem fuel c2

theorem and_left {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true_iff.mp h).1

theorem mem_keys {c d a b : SmtTerm}
    (h : (decide (c = a) || decide (d = a) || decide (c = b) || decide (d = b)) = true) :
    a ∈ [c, d] ∨ b ∈ [c, d] := by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> simp

/-- The sorts are asked last. -/
theorem sorts_last (p g q t s : Bool) : (p && q && (t && s)) = (p && t && s && q) ∧
    (p && g && q && (t && s)) = (p && t && s && g && q) := by
  cases p <;> cases g <;> cases q <;> cases t <;> cases s <;> decide

theorem dM_eq {T : StepTab} {B : List SmtTerm} {F : List CStep} (h : T.Ok B F) (prem : SmtTerm) : ∀ n,
    (∀ K u, dTrueM T (kTab K) prem n u = dTrueC B F K prem n u) ∧
    (∀ K u, dFalseM T (kTab K) prem n u = dFalseC B F K prem n u) ∧
    (∀ K sa sb a b, sameM T (kTab K) prem sa sb n a b = sameC B F K prem sa sb n a b)
  | 0 => ⟨fun _ _ => by simp [dTrueM, dTrueC], fun _ _ => by simp [dFalseM, dFalseC],
      fun _ _ _ _ _ => by simp [sameM, sameC]⟩
  | n + 1 => by
    obtain ⟨ihT, ihF, ihS⟩ := dM_eq h prem n
    have hk : ∀ {c u : SmtTerm} (l : List SmtTerm), decide (c = u) = true → u ∈ c :: l := fun l e =>
      of_decide_eq_true e ▸ List.mem_cons_self
    refine ⟨fun K u => ?_, fun K u => ?_, fun K sa sb a b => ?_⟩
    · simp only [dTrueM, dTrueC, kTab_add, ihT, ihF, ihS, h.has, kTab_isTrue]
      rw [h.any_at]
      · exact Bool.and_comm _ _
      · intro st hs
        cases st with
        | define c d => exact hk _ (and_left hs)
        | defineGuarded c g d => exact hk _ (and_left (and_left hs))
        | defineGuardedR c g d => exact hk _ (and_left (and_left hs))
        | root c => exact hk _ hs
        | enables c bs => exact hk _ (and_left hs)
        | other => cases hs
    · simp only [dFalseM, dFalseC, ihT, ihF, kTab_false]
      rw [h.any_at]
      · exact Bool.and_comm _ _
      · intro st hs
        cases st with
        | define c d => exact hk _ (and_left hs)
        | defineGuarded c g d => exact hk _ (and_left (and_left hs))
        | defineGuardedR c g d => exact hk _ (and_left (and_left hs))
        | root c => cases hs
        | enables c bs => cases hs
        | other => cases hs
    · simp only [sameM, sameC, ihT, ihS, h.hasEq, h.base, kTab_equal, kTab_K]
      rw [h.any_at₂]
      · refine (Bool.and_comm _ _).trans (congrArg _ (congrArg _ (congrArg (List.any F) (funext fun st => ?_))))
        cases st with
        | define c d => exact (sorts_last _ true _ _ _).1
        | defineGuarded c g d => exact (sorts_last _ _ _ _ _).2
        | defineGuardedR c g d => exact (sorts_last _ _ _ _ _).2
        | _ => rfl
      · intro st hs
        cases st with
        | define c d => exact mem_keys (and_left (and_left hs))
        | defineGuarded c g d => exact mem_keys (and_left (and_left (and_left hs)))
        | defineGuardedR c g d => exact mem_keys (and_left (and_left (and_left hs)))
        | root c => cases hs
        | enables c bs => cases hs
        | other => cases hs

section
variable {T : StepTab} {B : List SmtTerm} {F : List CStep} (h : T.Ok B F) (K : List (SmtTerm × Bool))
  (prem : SmtTerm) (n : Nat)
include h

theorem dTrueM_eq (u : SmtTerm) : dTrueM T (kTab K) prem n u = dTrueC B F K prem n u :=
  (dM_eq h prem n).1 K u

theorem dFalseM_eq (u : SmtTerm) : dFalseM T (kTab K) prem n u = dFalseC B F K prem n u :=
  (dM_eq h prem n).2.1 K u

theorem sameTermM_eq (a b : SmtTerm) : sameTermM T (kTab K) prem n a b = sameTermC B F K prem n a b :=
  (dM_eq h prem n).2.2 K [] [] a b

theorem contraM_eq : contraM T (kTab K) prem n = contraC B F K prem n := by
  simp only [contraM, contraC, dTrueM_eq h, dFalseM_eq h, sameTermM_eq h, h.base, kTab_isTrue, kTab_K]
  rfl

theorem sameNeqM_eq (x y : SmtTerm) : sameNeqM T (kTab K) prem n x y = sameNeqC B F K prem n x y := by
  simp only [sameNeqM, sameNeqC, dTrueM_eq h, sameTermM_eq h, kTab_K]
  rfl

theorem boolFromTermM_eq : boolFromTermM T (kTab K) prem n = boolFromTermC B F K prem n := by
  funext q
  simp only [boolFromTermM, boolFromTermC, dTrueM_eq h, sameTermM_eq h, sameNeqM_eq h]
  rfl

theorem witConcM_eq (w c : SmtTerm) : witConcM T (kTab K) prem n w c = witConcC B F K prem n w c := by
  simp only [witConcM, witConcC, kTab_append, dTrueM_eq h, contraM_eq h, boolFromTermM_eq h]

end

/-- `dispatchedBP`, with the clauses and the steps in tables. -/
def dispatchedBM (T : StepTab) (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asNot prem, asNot conc with
    | some rest, some b =>
      let K := kTab (c.p.under prem)
      let fuel := r.fresh.length + 4
      dTrueM T K prem fuel rest ||
      dFalseM T K prem fuel b ||
      contraM T K prem fuel
    | _, _ => false
  | none => false

/-- `sameLambdaBP`, with the clauses and the steps in tables. -/
def sameLambdaBM (T : StepTab) (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asEq conc with
    | some (lhs, rhs) =>
      let K := kTab (c.p.under prem)
      let fuel := r.fresh.length + 4
      contraM T K prem fuel || sameTermM T K prem fuel lhs rhs
    | none => false
  | none =>
    match asEq φ with
    | some (lhs, rhs) =>
      let prem := SmtTerm.Boolean true
      let K := kTab (c.p.under prem)
      let fuel := r.fresh.length + 4
      contraM T K prem fuel || sameTermM T K prem fuel lhs rhs
    | none => false

/-- `witnessBP`, with the clauses and the steps in tables. -/
def witnessBM (T : StepTab) (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  let (prem, concl) := match asImp φ with
    | some pc => pc
    | none => (SmtTerm.Boolean true, φ)
  let K := kTab (c.p.under prem)
  let fuel := r.fresh.length + 4
  contraM T K prem fuel ||
  dTrueM T K prem fuel concl ||
  c.X.any fun wc =>
    match asImp wc with
    | some (wcPrem, wcConc) =>
      decide (__smtx_typeof wcPrem = SmtType.Bool) &&
      (conjuncts wcPrem).all (boolFromTermM T K prem fuel) &&
      witConcM T K prem fuel wcConc concl
    | none => witConcM T K prem fuel wc concl

theorem dispatchedBM_eq (c : RuleCtx) (r : TermSteps) (t : Term) :
    dispatchedBM (stepTab c.B c.F) c r t = dispatchedBP c r t := by
  have h := stepTab_ok c.B c.F
  simp only [dispatchedBP, dispatchedBM, dTrueM_eq h, dFalseM_eq h, contraM_eq h]
  rfl

theorem sameLambdaBM_eq (c : RuleCtx) (r : TermSteps) (t : Term) :
    sameLambdaBM (stepTab c.B c.F) c r t = sameLambdaBP c r t := by
  have h := stepTab_ok c.B c.F
  simp only [sameLambdaBP, sameLambdaBM, contraM_eq h, sameTermM_eq h]
  rfl

theorem witnessBM_eq (c : RuleCtx) (r : TermSteps) (t : Term) :
    witnessBM (stepTab c.B c.F) c r t = witnessBP c r t := by
  have h := stepTab_ok c.B c.F
  simp only [witnessBP, witnessBM, dTrueM_eq h, contraM_eq h, boolFromTermM_eq h, witConcM_eq h]
  rfl

/-! ## The clauses of a witness, many at a time

`witnessBM` tries each clause of the query with the literals that it gives. What follows from some literals follows from
more (`KTab.Le`), so that where nothing does from those of many clauses at once, none of them needs a try. -/

/-- That the literals of `K` are among those of `K'`. -/
structure KTab.Le (K K' : KTab) : Prop where
  lits : ∀ p ∈ K.K, p ∈ K'.K
  holds : ∀ u, K.holds.contains u = true → K'.holds.contains u = true
  fails : ∀ u, K.fails.contains u = true → K'.fails.contains u = true

theorem KTab.Le.refl (K : KTab) : K.Le K := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem TermSet.insert_mono {s s' : TermSet} (h : ∀ u, s.contains u = true → s'.contains u = true) (a u : SmtTerm)
    (hu : (s.insert a).contains u = true) : (s'.insert a).contains u = true := by
  rw [TermSet.contains_insert, Bool.or_eq_true] at hu ⊢
  exact hu.imp_right (h u)

theorem TermSet.contains_insert_of {s : TermSet} (a u : SmtTerm) (hu : s.contains u = true) :
    (s.insert a).contains u = true := by
  rw [TermSet.contains_insert, hu, Bool.or_true]

theorem KTab.Le.add {K K' : KTab} (h : K.Le K') (p : SmtTerm × Bool) : (K.add p).Le (K'.add p) where
  lits q hq := by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.lits q hq)
  holds u hu := by
    simp only [KTab.add] at hu ⊢
    cases hp : p.2 <;> simp only [hp, ite_true, Bool.false_eq_true, ite_false] at hu ⊢
    · exact h.holds u hu
    · exact TermSet.insert_mono h.holds _ _ hu
  fails u hu := by
    simp only [KTab.add] at hu ⊢
    split at hu
    · exact TermSet.insert_mono h.fails _ _ hu
    · exact h.fails u hu
    · exact TermSet.insert_mono h.fails _ _ hu

theorem KTab.le_add (K : KTab) (p : SmtTerm × Bool) : K.Le (K.add p) where
  lits _ hq := List.mem_cons_of_mem _ hq
  holds u hu := by
    simp only [KTab.add]
    split
    · exact TermSet.contains_insert_of _ _ hu
    · exact hu
  fails u hu := by
    simp only [KTab.add]
    split
    · exact TermSet.contains_insert_of _ _ hu
    · exact hu
    · exact TermSet.contains_insert_of _ _ hu

theorem KTab.Le.trans {K K' K'' : KTab} (h : K.Le K') (h' : K'.Le K'') : K.Le K'' :=
  ⟨fun p hp => h'.lits p (h.lits p hp), fun u hu => h'.holds u (h.holds u hu),
    fun u hu => h'.fails u (h.fails u hu)⟩

/-- `K` with the literals `L`. -/
def KTab.adds (K : KTab) (L : List (SmtTerm × Bool)) : KTab := L.foldr (fun p K => K.add p) K

theorem KTab.le_adds (K : KTab) : ∀ L, K.Le (K.adds L)
  | [] => .refl K
  | p :: L => (K.le_adds L).trans (KTab.le_add _ p)

theorem KTab.Le.adds {K K' : KTab} (h : K.Le K') : ∀ L, (K.adds L).Le (K'.adds L)
  | [] => h
  | p :: L => (h.adds L).add p

theorem KTab.adds_append (K : KTab) (L L' : List (SmtTerm × Bool)) : K.adds (L ++ L') = (K.adds L').adds L :=
  List.foldr_append

/-- The literals of one of the lists are among those of all. -/
theorem KTab.adds_le_flatten (K : KTab) {l : List (SmtTerm × Bool)} : ∀ {L : List (List (SmtTerm × Bool))}, l ∈ L →
    (K.adds l).Le (K.adds L.flatten)
  | l' :: L, h => by
    rw [List.flatten_cons, KTab.adds_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact (K.le_adds _).adds _
    · exact (K.adds_le_flatten h).trans (KTab.le_adds _ _)

section Mono

private theorem or_mono {a a' b b' : Bool} (ha : a = true → a' = true) (hb : b = true → b' = true) :
    (a || b) = true → (a' || b') = true := by
  rw [Bool.or_eq_true, Bool.or_eq_true]; exact Or.imp ha hb

private theorem and_mono {a a' b b' : Bool} (ha : a = true → a' = true) (hb : b = true → b' = true) :
    (a && b) = true → (a' && b') = true := by
  rw [Bool.and_eq_true, Bool.and_eq_true]; exact And.imp ha hb

private theorem any_mono {α : Type} {xs xs' : List α} {f f' : α → Bool} (hx : ∀ x ∈ xs, x ∈ xs')
    (hf : ∀ x, f x = true → f' x = true) : xs.any f = true → xs'.any f' = true := by
  rw [List.any_eq_true, List.any_eq_true]
  exact fun ⟨x, h, h'⟩ => ⟨x, hx x h, hf x h'⟩

private theorem all_mono {α : Type} {xs : List α} {f f' : α → Bool} (hf : ∀ x, f x = true → f' x = true) :
    xs.all f = true → xs.all f' = true := by
  rw [List.all_eq_true, List.all_eq_true]
  exact fun h x hx => hf x (h x hx)

variable {T : StepTab} {prem : SmtTerm} {K K' : KTab}

theorem KTab.Le.isTrue (h : K.Le K') (u : SmtTerm) : K.isTrue prem u = true → K'.isTrue prem u = true :=
  or_mono id (h.holds u)

theorem KTab.Le.equal (h : K.Le K') (a b : SmtTerm) : K.equal a b = true → K'.equal a b = true :=
  or_mono (or_mono id (h.holds _)) (h.holds _)

theorem KTab.Le.inEq (h : K.Le K') {B : List SmtTerm} (a : SmtTerm) : inEqC B K.K a = true → inEqC B K'.K a = true :=
  or_mono (any_mono h.lits fun _ h => h) id

theorem dM_mono (T : StepTab) (prem : SmtTerm) : ∀ (n : Nat) {K K' : KTab}, K.Le K' →
    (∀ u, dTrueM T K prem n u = true → dTrueM T K' prem n u = true) ∧
    (∀ u, dFalseM T K prem n u = true → dFalseM T K' prem n u = true) ∧
    (∀ sa sb a b, sameM T K prem sa sb n a b = true → sameM T K' prem sa sb n a b = true)
  | 0, _, _, _ => ⟨fun _ => by simp [dTrueM], fun _ => by simp [dFalseM], fun _ _ _ _ => by simp [sameM]⟩
  | n + 1, K, K', h => by
    obtain ⟨iT, iF, iS⟩ := dM_mono T prem n h
    refine ⟨fun u => ?_, fun u => ?_, fun sa sb a b => ?_⟩
    · unfold dTrueM
      refine and_mono (or_mono (or_mono (or_mono (h.isTrue u) id) ?_) (any_mono (fun _ h => h) fun st => ?_)) id
      · split
        · exact iF _
        · exact or_mono (iT _) (iT _)
        · exact and_mono (iT _) (iT _)
        · exact or_mono (iF _) (iT _)
        · exact iS _ _ _ _
        · exact id
      · split
        · exact id
        · exact and_mono id (iT _)
        · exact and_mono id (or_mono (or_mono (iF _) (iT _)) ((dM_mono T prem n (h.add _)).1 _))
        · exact and_mono (and_mono id (iT _)) (iT _)
        · exact and_mono id (any_mono (fun _ h => h) fun b => iT _)
        · exact id
    · unfold dFalseM
      refine and_mono (or_mono (or_mono (or_mono id (or_mono (h.fails u) id)) ?_) (any_mono (fun _ h => h) fun st => ?_)) id
      · split
        · exact iT _
        · exact or_mono (iF _) (iF _)
        · exact and_mono (iF _) (iF _)
        · exact and_mono (iT _) (iF _)
        · exact id
      · split
        · exact and_mono id (iF _)
        · exact and_mono (and_mono id (iT _)) (iF _)
        · exact and_mono (and_mono id (iT _)) (iF _)
        · exact id
    · unfold sameM
      have hs : ∀ (c rhs : SmtTerm), _ := fun c rhs =>
        or_mono (or_mono (or_mono (and_mono (b := sameM T K prem (a :: sa) sb n rhs b)
            (a := decide (c = a) && (sb.isEmpty && !sa.contains rhs)) id (iS _ _ _ _))
          (and_mono (b := sameM T K prem (a :: sa) sb n c b)
            (a := decide (rhs = a) && (sb.isEmpty && !sa.contains c)) id (iS _ _ _ _)))
          (and_mono (b := sameM T K prem sa (b :: sb) n a rhs)
            (and_mono (a := decide (c = b)) id (and_mono (b := !sb.contains rhs) (or_mono (a := !sb.isEmpty) id
              (h.inEq (B := T.B) a)) id)) (iS _ _ _ _)))
          (and_mono (b := sameM T K prem sa (b :: sb) n a c)
            (and_mono (a := decide (rhs = b)) id (and_mono (b := !sb.contains c) (or_mono (a := !sb.isEmpty) id
              (h.inEq (B := T.B) a)) id)) (iS _ _ _ _))
      refine and_mono (or_mono (or_mono (h.equal a b) id) (any_mono (fun _ h => h) fun st => ?_)) id
      split
      · exact and_mono (and_mono id (hs _ _)) id
      · exact and_mono (and_mono (and_mono id (iT _)) (hs _ _)) id
      · exact and_mono (and_mono (and_mono id (iT _)) (hs _ _)) id
      · exact id

theorem contraM_mono (h : K.Le K') {n : Nat} : contraM T K prem n = true → contraM T K' prem n = true := by
  obtain ⟨iT, iF, iS⟩ := dM_mono T prem n h
  refine or_mono (or_mono (or_mono (h.isTrue _) (iF _)) (any_mono h.lits fun p => or_mono (or_mono
    (and_mono id (iF _)) (and_mono id (iT _))) ?_)) (any_mono (fun _ h => h) fun _ => iF _)
  split
  · exact iS _ _ _ _
  · exact id

theorem sameNeqM_mono (h : K.Le K') {n : Nat} (x y : SmtTerm) :
    sameNeqM T K prem n x y = true → sameNeqM T K' prem n x y = true := by
  obtain ⟨iT, -, iS⟩ := dM_mono T prem n h
  refine or_mono (or_mono (or_mono (iT _) (iT _)) (any_mono h.lits fun p => ?_)) (any_mono (fun _ h => h) fun _ => ?_)
  all_goals
    split
    · exact or_mono (and_mono (iS _ _ _ _) (iS _ _ _ _)) (and_mono (iS _ _ _ _) (iS _ _ _ _))
    · exact id

theorem boolFromTermM_mono (h : K.Le K') {n : Nat} (q : SmtTerm) :
    boolFromTermM T K prem n q = true → boolFromTermM T K' prem n q = true := by
  obtain ⟨iT, -, iS⟩ := dM_mono T prem n h
  refine or_mono (or_mono (iT _) ?_) ?_
  · split
    · exact iS _ _ _ _
    · exact id
  · split
    · exact and_mono id (sameNeqM_mono h _ _)
    · exact id

end Mono

/-- What `witConcM` asks of the literals `K`, which a disjunct of a clause gives. -/
def witLits (T : StepTab) (prem : SmtTerm) (fuel : Nat) (concl : SmtTerm) (K : KTab) : Bool :=
  dTrueM T K prem fuel concl || contraM T K prem fuel ||
    (disjuncts concl).any fun d2 => (conjuncts d2).all fun c2 => boolFromTermM T K prem fuel c2

theorem witLits_mono {T : StepTab} {prem : SmtTerm} {fuel : Nat} {concl : SmtTerm} {K K' : KTab} (h : K.Le K') :
    witLits T prem fuel concl K = true → witLits T prem fuel concl K' = true :=
  or_mono (or_mono ((dM_mono T prem fuel h).1 _) (contraM_mono h))
    (any_mono (fun _ h => h) fun _ => all_mono fun _ => boolFromTermM_mono h _)

/-- Whether `witLits` holds with one of the lists of literals `L`, asking first of those of up to 512 lists at once. -/
def witAny (T : StepTab) (prem : SmtTerm) (fuel : Nat) (concl : SmtTerm) (K : KTab) :
    Nat → List (List (SmtTerm × Bool)) → Bool
  | 0, L => L.any fun l => witLits T prem fuel concl (K.adds l)
  | _ + 1, [] => false
  | _ + 1, [l] => witLits T prem fuel concl (K.adds l)
  | n + 1, L =>
    let m := L.length
    (decide (512 < m) || witLits T prem fuel concl (K.adds L.flatten)) &&
      (witAny T prem fuel concl K n (L.take (m / 2)) || witAny T prem fuel concl K n (L.drop (m / 2)))

theorem witAny_eq (T : StepTab) (prem : SmtTerm) (fuel : Nat) (concl : SmtTerm) (K : KTab) (n : Nat)
    (L : List (List (SmtTerm × Bool))) :
    witAny T prem fuel concl K n L = L.any fun l => witLits T prem fuel concl (K.adds l) := by
  fun_induction witAny T prem fuel concl K n L with
  | case1 => rfl
  | case2 => rfl
  | case3 => simp
  | case4 n L _ _ m ih1 ih2 =>
    rw [ih1, ih2, ← List.any_append, List.take_append_drop]
    cases h : L.any fun l => witLits T prem fuel concl (K.adds l) with
    | false => simp
    | true =>
      obtain ⟨l, hl, h⟩ := List.any_eq_true.mp h
      simp [witLits_mono (K.adds_le_flatten hl) h]

/-- The literals that the clause `wc` gives, where it has no hypotheses and no cases. -/
def factLits (wc : SmtTerm) : Option (List (SmtTerm × Bool)) := match asImp wc, disjuncts wc with
  | none, [d] => some ((conjuncts d).map (·, true))
  | _, _ => none

theorem witConcM_factLits {T : StepTab} {K : KTab} {prem : SmtTerm} {fuel : Nat} {wc concl : SmtTerm}
    {l : List (SmtTerm × Bool)} (h : factLits wc = some l) : asImp wc = none ∧ witConcM T K prem fuel wc concl =
      (decide (__smtx_typeof concl = SmtType.Bool) && witLits T prem fuel concl (K.adds l)) := by
  unfold factLits at h
  split at h
  · next d h1 h2 =>
    cases h
    refine ⟨h1, ?_⟩
    simp only [witConcM, h2, List.all_cons, List.all_nil, Bool.and_true]
    rfl
  · cases h

/-- `witnessBM`, which tries the clauses without hypotheses and cases many at a time. -/
def witnessBG (T : StepTab) (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  let (prem, concl) := match asImp φ with
    | some pc => pc
    | none => (SmtTerm.Boolean true, φ)
  let K := kTab (c.p.under prem)
  let fuel := r.fresh.length + 4
  contraM T K prem fuel ||
  dTrueM T K prem fuel concl ||
  (decide (__smtx_typeof concl = SmtType.Bool) &&
    let L := c.X.filterMap factLits
    witAny T prem fuel concl K L.length L) ||
  c.X.any fun wc => (factLits wc).isNone &&
    match asImp wc with
    | some (wcPrem, wcConc) =>
      decide (__smtx_typeof wcPrem = SmtType.Bool) &&
      (conjuncts wcPrem).all (boolFromTermM T K prem fuel) &&
      witConcM T K prem fuel wcConc concl
    | none => witConcM T K prem fuel wc concl

@[csimp] theorem witnessBM_eq_many : @witnessBM = @witnessBG := by
  funext T c r t
  unfold witnessBM witnessBG
  dsimp only
  congr 1
  generalize (match asImp (__eo_to_smt t) with
    | some pc => pc
    | none => (SmtTerm.Boolean true, __eo_to_smt t)) = pc
  obtain ⟨prem, concl⟩ := pc
  dsimp only
  rw [Bool.or_assoc (_ || _)]
  congr 1
  rw [witAny_eq, List.any_filterMap]
  generalize kTab (c.p.under prem) = K
  generalize r.fresh.length + 4 = fuel
  induction c.X with
  | nil => simp
  | cons wc X ih =>
    rw [List.any_cons, ih, List.any_cons, List.any_cons]
    cases h : factLits wc with
    | none => simp [Bool.or_left_comm]
    | some l =>
      obtain ⟨h1, h2⟩ := witConcM_factLits (T := T) (K := K) (prem := prem) (fuel := fuel) (concl := concl) h
      simp [h1, h2, Bool.and_or_distrib_left, Bool.or_assoc]

end Inox.Rules
