/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Check
import Inox.Bridge.Props
import Inox.PropRead
import Inox.FnEq

/-!
# The lowering of the propositions of the input

Where the input compares functions by their values, its constraints are propositions
(`Inox.PropRead`): extensional equalities of function values (`ExtEquals`) under the
propositional connectives, over Boolean expressions. The query compares the function values by
the integers of the model (`QH`, `Inox/Bridge/Props.lean`). `plowP` checks that a proposition is
lowered to an expression of the query that holds in that reading where the proposition holds,
and `plowN` that it is lowered to one that doesn't hold where the proposition doesn't: an
extensional equality of two variables of kinds of function values is lowered to the equality of
the expressions that the variables are lowered to, the connectives to the Boolean connectives,
and the Boolean expressions as `lowersCheck` lowers them. `plow_sound` shows it, given that the
lowering of Boolean expressions is sound (`LowOk`) and that the integers of the lowered function
values are equal exactly where the function values are extensionally equal (`ExtOk`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge
open Inox.PropRead (isPropE)

set_option linter.unusedSectionVars false

/-- The kinds of function values. -/
def fnKind : LK → Bool
  | .fn _ _ => true
  | .code _ => true
  | _ => false

/-- The kind of function values that `a` is lowered to as `a'`: that of the variable `a`, or of
the closures of the lambda `a` that the query names by the constant `a'`, or of the codes of
its closures. -/
def fnKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Expr → Option LK
  | .Variable x, _ => (Γ x).map Prod.snd
  | .Lambda _ _, .FunctionInvocation c _ _ | .Lambda _ _, .Variable c => match S.lams c with
    | some (_, _, h, m, _) => some (.fn h m)
    | none => (S.lcode c).map .code
  | _, _ => none

/-- Whether the extensional equality of `a` and `b` is lowered to the equality of `a'` and `b'`:
both are lowered at the same kind of function values. -/
def extLow (S : LSig) (Γ : Id → Option (Expr × LK)) (Fk : Expr → Expr → LK → Bool) (a b a' b' : Expr) :
    Bool :=
  match fnKindOf S Γ a a', fnKindOf S Γ b b' with
  | some k, some k' =>
    Fk a a' k && Fk b b' k && LK.eqB k k'
  | _, _ => false

/-- Kinds of function values whose integers can be compared: closures of distinct functions, or
codes of the same dispatcher. -/
def extCompat : LK → LK → Bool
  | .fn _ _, .fn _ _ => true
  | k, k' => LK.eqB k k'

/-- Whether the extensional equality of `a` and `b`, where it doesn't hold, is lowered to the
equality of `a'` and `b'`: each is lowered at a kind of function values of its own. Function values
of distinct kinds call distinct functions, so their integers differ. -/
def extLowN (S : LSig) (Γ : Id → Option (Expr × LK)) (Fk : Expr → Expr → LK → Bool) (a b a' b' : Expr) :
    Bool :=
  match fnKindOf S Γ a a', fnKindOf S Γ b b' with
  | some k, some k' =>
    Fk a a' k && Fk b b' k' && extCompat k k'
  | _, _ => false

/-- The expressions of the query that a proposition is lowered to whose values follow from the
reading `QH` where they have no equality of function values: negations, conjunctions where they
are positive, and the other expressions. -/
def evalShape : Bool → Expr → Bool
  | pos, .Not a => evalShape (!pos) a
  | false, .And es => es.attach.all fun ⟨e, _⟩ => evalShape false e && evalShape true e
  | pos, .And es => pos && es.attach.all fun ⟨e, _⟩ => evalShape pos e
  | false, .Or es => es.attach.all fun ⟨e, _⟩ => evalShape false e
  | pos, .Implies (.BooleanLiteral true) b => evalShape pos b
  | _, .Implies _ _ => false
  | _, _ => true

mutual
/-- Whether the proposition `p` is lowered to `p'`, which holds where `p` holds. -/
def plowP (S : LSig) (Γ : Id → Option (Expr × LK)) (H HF : Expr → Expr → Bool) (Bl : Expr → Bool)
    (FkP FkN : Expr → Expr → LK → Bool) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, .ExtEquals a b, .Equals a' b' => extLow S Γ FkP a b a' b'
  -- a negation, or what `H` says of it where it isn't lowered as a proposition (the negation of a
  -- quantifier that a variable of the query witnesses)
  | n + 1, .PropNot p, .Not p' => plowN S Γ H HF Bl FkP FkN n p p' || H (.PropNot p) (.Not p') ||
    -- the negation of an expression whose values are Booleans (`Bl`), as its Boolean negation
    Bl p && H (.Not p) (.Not p')
  | n + 1, .PropAnd ps, .And ps' => plowPs S Γ H HF Bl FkP FkN n ps ps'
  | n + 1, .PropImplies l r, .Implies l' r' => plowN S Γ H HF Bl FkP FkN n l l' && plowP S Γ H HF Bl FkP FkN n r r'
  -- the negation of an implication, as the conjunction of its premise and of the negation of its
  -- conclusion, a proposition or an equality
  | n + 1, .PropNot (.PropImplies l r), .And [l', r'] =>
    plowP S Γ H HF Bl FkP FkN n l l' &&
      (plowP S Γ H HF Bl FkP FkN n (.PropNot r) r' || (r matches .Equals _ _) && H (.Not r) r')
  -- a disjunction that holds: an operand holds, after operands that don't
  | n + 1, .PropOr ps, .Or ps' =>
    plowPs S Γ H HF Bl FkP FkN n ps ps' && plowNs S Γ H HF Bl FkP FkN n ps.dropLast ps'.dropLast &&
      ps'.all (fun e => evalShape true e && evalShape false e) || H (.PropOr ps) (.Or ps')
  | n + 1, .PropOr ps, .Implies (.BooleanLiteral true) (.Or ps') =>
    plowPs S Γ H HF Bl FkP FkN n ps ps' && plowNs S Γ H HF Bl FkP FkN n ps.dropLast ps'.dropLast &&
      ps'.all (fun e => evalShape true e && evalShape false e) ||
      H (.PropOr ps) (.Implies (.BooleanLiteral true) (.Or ps'))
  | _ + 1, e, e' => H e e'
/-- `plowP` of each proposition. -/
def plowPs (S : LSig) (Γ : Id → Option (Expr × LK)) (H HF : Expr → Expr → Bool) (Bl : Expr → Bool)
    (FkP FkN : Expr → Expr → LK → Bool) : Nat → List Expr → List Expr → Bool
  | n, p :: ps, p' :: ps' => plowP S Γ H HF Bl FkP FkN n p p' && plowPs S Γ H HF Bl FkP FkN n ps ps'
  | _, [], [] => true
  | _, _, _ => false
/-- Whether the proposition `p` is lowered to `p'`, which doesn't hold where `p` doesn't. -/
def plowN (S : LSig) (Γ : Id → Option (Expr × LK)) (H HF : Expr → Expr → Bool) (Bl : Expr → Bool)
    (FkP FkN : Expr → Expr → LK → Bool) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, .ExtEquals a b, .Equals a' b' => extLowN S Γ FkN a b a' b'
  | n + 1, .PropNot p, .Not p' => plowP S Γ H HF Bl FkP FkN n p p'
  -- a conjunction that doesn't hold: an operand doesn't, after operands that do, where its value
  -- is read
  | n + 1, .PropAnd ps, .And ps' => plowNs S Γ H HF Bl FkP FkN n ps ps' &&
    (!evalShape false (.And ps') || plowPs S Γ H HF Bl FkP FkN n ps.dropLast ps'.dropLast)
  -- an implication that doesn't hold, as a disjunction of the negation of its premise and of its
  -- conclusion, neither of which holds
  | n + 1, .PropImplies l r, .Implies (.BooleanLiteral true) (.Or [l', r']) =>
    plowN S Γ H HF Bl FkP FkN n (.PropNot l) l' && plowN S Γ H HF Bl FkP FkN n r r'
  | n + 1, .PropImplies l r, .Or [l', r'] =>
    evalShape false l' && evalShape false r' &&
      plowN S Γ H HF Bl FkP FkN n (.PropNot l) l' && plowN S Γ H HF Bl FkP FkN n r r'
  -- a disjunction that doesn't hold, none of whose operands holds
  | n + 1, .PropOr ps, .Or ps' => plowNs S Γ H HF Bl FkP FkN n ps ps'
  | n + 1, .PropOr ps, .Implies (.BooleanLiteral true) (.Or ps') => plowNs S Γ H HF Bl FkP FkN n ps ps'
  | _ + 1, e, e' => HF e e'
/-- `plowN` of each proposition. -/
def plowNs (S : LSig) (Γ : Id → Option (Expr × LK)) (H HF : Expr → Expr → Bool) (Bl : Expr → Bool)
    (FkP FkN : Expr → Expr → LK → Bool) : Nat → List Expr → List Expr → Bool
  | n, p :: ps, p' :: ps' => plowN S Γ H HF Bl FkP FkN n p p' && plowNs S Γ H HF Bl FkP FkN n ps ps'
  | _, [], [] => true
  | _, _, _ => false
end



/-- The cases of `plowP` at positive fuel. -/
theorem plowP_succ {S : LSig} {Γ : Id → Option (Expr × LK)} {H HF : Expr → Expr → Bool} {Bl : Expr → Bool} {FkP FkN : Expr → Expr → LK → Bool} {n : Nat}
    {p p' : Expr} (h : plowP S Γ H HF Bl FkP FkN (n + 1) p p' = true) :
    (∃ a b a' b', p = .ExtEquals a b ∧ p' = .Equals a' b' ∧ extLow S Γ FkP a b a' b' = true) ∨
    (∃ a a', p = .PropNot a ∧ p' = .Not a' ∧ plowN S Γ H HF Bl FkP FkN n a a' = true) ∨
    (∃ ps ps', p = .PropAnd ps ∧ p' = .And ps' ∧ plowPs S Γ H HF Bl FkP FkN n ps ps' = true) ∨
    (∃ l r l' r', p = .PropImplies l r ∧ p' = .Implies l' r' ∧ plowN S Γ H HF Bl FkP FkN n l l' = true ∧
      plowP S Γ H HF Bl FkP FkN n r r' = true) ∨
    (∃ l r l' r', p = .PropNot (.PropImplies l r) ∧ p' = .And [l', r'] ∧
      plowP S Γ H HF Bl FkP FkN n l l' = true ∧
      (plowP S Γ H HF Bl FkP FkN n (.PropNot r) r' = true ∨
        (∃ a b, r = .Equals a b) ∧ H (.Not r) r' = true)) ∨
    (∃ a a', p = .PropNot a ∧ p' = .Not a' ∧ Bl a = true ∧ H (.Not a) (.Not a') = true) ∨
    (∃ ps ps', p = .PropOr ps ∧ (p' = .Or ps' ∨ p' = .Implies (.BooleanLiteral true) (.Or ps')) ∧
      plowPs S Γ H HF Bl FkP FkN n ps ps' = true ∧
      plowNs S Γ H HF Bl FkP FkN n ps.dropLast ps'.dropLast = true ∧
      ∀ e ∈ ps', evalShape true e = true ∧ evalShape false e = true) ∨
    H p p' = true := by
  unfold plowP at h
  split at h
  all_goals (try (obtain rfl : _ = _ := Nat.succ.inj ‹n + 1 = Nat.succ _›))
  · cases h
  · exact .inl ⟨_, _, _, _, rfl, rfl, h⟩
  · next a a' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨hb, h⟩
    · exact .inr (.inl ⟨_, _, rfl, rfl, h⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl, rfl, hb, h⟩)))))
  · exact .inr (.inr (.inl ⟨_, _, rfl, rfl, h⟩))
  · simp only [Bool.and_eq_true] at h
    exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h.1, h.2⟩)))
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    refine .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, hl, ?_⟩))))
    rcases hr with hr | ⟨hm, hr⟩
    · exact .inl hr
    · refine .inr ⟨?_, hr⟩
      split at hm <;> simp_all
  · simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl, .inl rfl, h1, h2, h3⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
  · simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl, .inr rfl, h1, h2, h3⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

/-- The cases of `plowN` at positive fuel. -/
theorem plowN_succ {S : LSig} {Γ : Id → Option (Expr × LK)} {H HF : Expr → Expr → Bool} {Bl : Expr → Bool} {FkP FkN : Expr → Expr → LK → Bool} {n : Nat}
    {p p' : Expr} (h : plowN S Γ H HF Bl FkP FkN (n + 1) p p' = true) :
    (∃ a b a' b', p = .ExtEquals a b ∧ p' = .Equals a' b' ∧ extLowN S Γ FkN a b a' b' = true) ∨
    (∃ a a', p = .PropNot a ∧ p' = .Not a' ∧ plowP S Γ H HF Bl FkP FkN n a a' = true) ∨
    (∃ ps ps', p = .PropAnd ps ∧ p' = .And ps' ∧ plowNs S Γ H HF Bl FkP FkN n ps ps' = true ∧
      (evalShape false (.And ps') = true →
        plowPs S Γ H HF Bl FkP FkN n ps.dropLast ps'.dropLast = true)) ∨
    (∃ l r l' r', p = .PropImplies l r ∧ p' = .Implies (.BooleanLiteral true) (.Or [l', r']) ∧
      plowN S Γ H HF Bl FkP FkN n (.PropNot l) l' = true ∧ plowN S Γ H HF Bl FkP FkN n r r' = true) ∨
    (∃ l r l' r', p = .PropImplies l r ∧ p' = .Or [l', r'] ∧ evalShape false l' = true ∧
      evalShape false r' = true ∧
      plowN S Γ H HF Bl FkP FkN n (.PropNot l) l' = true ∧ plowN S Γ H HF Bl FkP FkN n r r' = true) ∨
    (∃ ps ps', p = .PropOr ps ∧ (p' = .Or ps' ∨ p' = .Implies (.BooleanLiteral true) (.Or ps')) ∧
      plowNs S Γ H HF Bl FkP FkN n ps ps' = true) ∨
    HF p p' = true := by
  unfold plowN at h
  split at h <;> simp_all
  all_goals exact .inl fun ha => h.2.resolve_left (by simp [ha])

section Plow
open Inox.Bridge (QH QF arrowTyB hasFnEq)
variable [FunTyping] [FunCodes]

theorem hasFnEq_or {D : List Data} {Sq : List Sig} {Γq : List (Id × Ty)} {es : List Expr}
    (h : hasFnEq D Sq Γq (.Or es) = false) : ∀ e ∈ es, hasFnEq D Sq Γq e = false := by
  intro e he
  simp only [hasFnEq, List.any_eq_false] at h
  exact Bool.eq_false_iff.mpr (h ⟨e, he⟩ (List.mem_attach _ _))

theorem hasFnEq_and {D : List Data} {Sq : List Sig} {Γq : List (Id × Ty)} {es : List Expr}
    (h : hasFnEq D Sq Γq (.And es) = false) : ∀ e ∈ es, hasFnEq D Sq Γq e = false := by
  intro e he
  simp only [hasFnEq, List.any_eq_false] at h
  exact Bool.eq_false_iff.mpr (h ⟨e, he⟩ (List.mem_attach _ _))

theorem evalShape_or {es : List Expr} (h : evalShape false (.Or es) = true) :
    ∀ e ∈ es, evalShape false e = true := by
  intro e he
  simp only [evalShape, List.all_eq_true] at h
  exact h ⟨e, he⟩ (List.mem_attach _ _)

theorem evalShape_implies {pos : Bool} {l r : Expr} (h : evalShape pos (.Implies l r) = true) :
    l = .BooleanLiteral true ∧ evalShape pos r = true := by
  cases l <;> try simp [evalShape] at h
  case BooleanLiteral b => cases b <;> simp_all [evalShape]

theorem evalShape_and {es : List Expr} (h : evalShape true (.And es) = true) :
    ∀ e ∈ es, evalShape true e = true := by
  intro e he
  simp only [evalShape, Bool.true_and, List.all_eq_true] at h
  exact h ⟨e, he⟩ (List.mem_attach _ _)

theorem feval_not_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} {a : Expr}
    {b : Bool} (h : feval G O P m env a = .Ok (.BoolV b)) :
    feval G O P m env (.Not a) = .Ok (.BoolV (!b)) := by
  rw [fevalA]; simp only [feval_boolA, h]

/-- An equality that doesn't hold, as `ftruth` says, is false, so its negation holds. -/
theorem ftruth_not_equals {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {a b : Expr} (h : ftruthA A G O P f env (.Equals a b) = .Ok false) :
    ftruthA A G O P f env (.Not (.Equals a b)) = .Ok true := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at h
  cases he : fevalA A G O P f env (.Equals a b) with
  | Ok v =>
    rw [he] at h
    have hv : ∃ c, v = .BoolV c := by
      rw [fevalA] at he
      repeat' split at he
      all_goals first | (cases he; exact ⟨_, rfl⟩) | cases he
    obtain ⟨c, rfl⟩ := hv
    simp only [Inox.FMono.leafT, Result.Ok.injEq] at h
    subst h
    apply Inox.FMono.ftruth_of_bool
    rw [fevalA, feval_boolA, he]
    rfl
  | Stuck => rw [he] at h; simp [Inox.FMono.leafT] at h
  | OutOfFuel => rw [he] at h; simp [Inox.FMono.leafT] at h

theorem feval_and_all {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval G O P fuel env e = .Ok (.BoolV true)) →
      feval_and G O P fuel env es = .Ok (.BoolV true)
  | [], _ => by rw [feval_andA]
  | e :: es, h => by
    rw [feval_andA]
    simp only [feval_boolA, h e List.mem_cons_self, dite_true]
    exact feval_and_all fun e' he => h e' (List.mem_cons_of_mem _ he)

theorem feval_or2_false {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} (ha : feval G O P fuel env a = .Ok (.BoolV false))
    (hb : feval G O P fuel env b = .Ok (.BoolV false)) :
    feval G O P fuel env (.Or [a, b]) = .Ok (.BoolV false) := by
  rw [fevalA, feval_orA]
  simp only [feval_boolA, ha, Bool.false_eq_true, dite_false]
  rw [feval_orA]
  simp only [feval_boolA, hb, Bool.false_eq_true, dite_false]
  rw [feval_orA]

/-- A disjunction none of whose operands holds doesn't hold. -/
theorem feval_or_false {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval G O P fuel env e = .Ok (.BoolV false)) →
      feval_or G O P fuel env es = .Ok (.BoolV false)
  | [], _ => by rw [feval_orA]
  | e :: es, h => by
    rw [feval_orA]
    simp only [feval_boolA, h e List.mem_cons_self, Bool.false_eq_true, dite_false]
    exact feval_or_false fun e' he' => h e' (List.mem_cons_of_mem _ he')

/-- A disjunction of propositions that doesn't hold has no operand that holds. -/
theorem ftruth_or_false {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ {ps : List Expr}, ftruth_anyA A G O P f env ps = .Ok false →
      ∀ p ∈ ps, ftruthA A G O P f env p = .Ok false
  | [], _ => by simp
  | p :: ps, h => by
    rw [ftruth_anyA] at h
    split at h
    · next b hb =>
      cases b
      · simp only [Bool.false_eq_true, dite_false] at h
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hb
        · exact ftruth_or_false h q hq
      · simp at h
    · cases h
    · cases h

/-- An implication from `true` evaluates as its conclusion. -/
theorem feval_implies_true {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {b : Expr} {c : Bool} (h : feval G O P fuel env b = .Ok (.BoolV c)) :
    feval G O P fuel env (.Implies (.BooleanLiteral true) b) = .Ok (.BoolV c) := by
  rw [fevalA]
  simp only [feval_boolA, h]
  rw [fevalA]
  simp

/-- An implication that doesn't hold has a premise that holds and a conclusion that doesn't. -/
theorem ftruth_implies_false {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int}
    {env : Env} {l r : Expr} (h : ftruthA A G O P f env (.PropImplies l r) = .Ok false) :
    ftruthA A G O P f env (.PropNot l) = .Ok false ∧ ftruthA A G O P f env r = .Ok false := by
  rw [ftruthA] at h
  split at h
  · next b hb =>
    cases b
    · simp at h
    · simp only [dite_true] at h
      exact ⟨by rw [ftruthA, hb]; rfl, h⟩
  · cases h
  · cases h

variable {O : Oracle} {P : Program} {env : Env} {G : Graph} {Pq : Program} {D : List Data}
  {Sq : List Sig} {Γq : List (Id × Ty)} {env' : Env}
  {S : LSig} {Γ : Id → Option (Expr × LK)} {H HF : Expr → Expr → Bool} {Bl : Expr → Bool} {FkP FkN : Expr → Expr → LK → Bool}
  {Rel : LK → Value → Value → Prop}

variable (G O Pq D Sq Γq env') in
/-- The expression `p'` of the query holds at the fuel `m`, and is true where it has no equality
of function values and its value follows from the reading. -/
def PH (m : Int) (p' : Expr) : Prop :=
  QH G O Pq D Sq m Γq env' p' ∧ (hasFnEq D Sq Γq p' = false → evalShape true p' = true →
    feval G O Pq m env' p' = .Ok (.BoolV true))

variable (G O Pq D Sq Γq env') in
/-- The expression `p'` of the query doesn't hold, as `PH`. -/
def NF (m : Int) (p' : Expr) : Prop :=
  QF G O Pq D Sq m Γq env' p' ∧ (hasFnEq D Sq Γq p' = false → evalShape false p' = true →
    feval G O Pq m env' p' = .Ok (.BoolV false))

/-- An extensional equality that `ftruth` decides: its operands evaluate, and it holds as the
oracle's answer of their values. -/
theorem ftruth_extEquals {A : Asm} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {a b : Expr} {r : Bool}
    (h : ftruthA A noGraph O P f env (.ExtEquals a b) = .Ok r) :
    ∃ x y, fevalA A noGraph O P f env a = .Ok x ∧ fevalA A noGraph O P f env b = .Ok y ∧
      O.ext_equal P x y = r := by
  rw [ftruthA] at h
  split at h
  · next x hx =>
    split at h
    · next y hy =>
      split at h
      · cases h; exact ⟨x, y, hx, hy, rfl⟩
      · cases h
    · cases h
    · cases h
  · cases h
  · cases h

variable {A : Asm} {f : Int}
  -- the lowering of function values relates their values
  (hL : ∀ e e' k, (FkP e e' k = true ∨ FkN e e' k = true) →
    ∀ v, fevalA A noGraph O P f env e = .Ok v →
      ∃ v', Rel k v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
  -- Boolean expressions that hold are lowered to expressions that are true
  (hB : ∀ e e', H e e' = true →
    ftruthA A noGraph O P f env e = .Ok true →
      ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok (.BoolV true))
  -- function values of one kind that are extensionally equal are lowered to an equality that
  -- holds
  (hEqP : ∀ k v w v' w' a b a' b' m, FkP a a' k = true → FkP b b' k = true → Rel k v v' → Rel k w w' →
    O.ext_equal P v w = true → feval G O Pq m env' a' = .Ok v' →
    feval G O Pq m env' b' = .Ok w' → PH O G Pq D Sq Γq env' m (.Equals a' b'))
  -- function values that are not are lowered to one that doesn't
  (hEqN : ∀ k k' v w v' w' a b a' b' m, FkN a a' k = true → FkN b b' k' = true →
    extCompat k k' = true →
    Rel k v v' → Rel k' w w' → O.ext_equal P v w = false → feval G O Pq m env' a' = .Ok v' →
    feval G O Pq m env' b' = .Ok w' → NF O G Pq D Sq Γq env' m (.Equals a' b'))
  -- the expressions of `Bl` evaluate to Booleans
  (hBl : ∀ e, Bl e = true → ∀ v, fevalA A noGraph O P f env e = .Ok v → ∃ c, v = .BoolV c)
  -- what doesn't hold otherwise is lowered to what doesn't hold
  (hHF : ∀ e e', HF e e' = true → ftruthA A noGraph O P f env e = .Ok false →
    ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m e')
include hL hB hEqP hEqN hBl hHF

/-- The lowering of propositions is sound: where `ftruth` says that a proposition holds, the
expression of the query that `plowP` lowers it to holds in the reading `QH`, and where it says
that it doesn't, the one that `plowN` lowers it to doesn't. -/
theorem plow_sound : ∀ n,
    (∀ p p', plowP S Γ H HF Bl FkP FkN n p p' = true → ftruthA A noGraph O P f env p = .Ok true →
      ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m p') ∧
    (∀ p p', plowN S Γ H HF Bl FkP FkN n p p' = true → ftruthA A noGraph O P f env p = .Ok false →
      ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m p') ∧
    (∀ ps ps', plowPs S Γ H HF Bl FkP FkN n ps ps' = true → ftruth_allA A noGraph O P f env ps = .Ok true →
      ∃ N, ∀ m, N ≤ m → ∀ e ∈ ps', PH O G Pq D Sq Γq env' m e) ∧
    (∀ ps ps', plowNs S Γ H HF Bl FkP FkN n ps ps' = true → ftruth_allA A noGraph O P f env ps = .Ok false →
      ∃ N, ∀ m, N ≤ m → ∃ e ∈ ps', NF O G Pq D Sq Γq env' m e) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun p p' h => by simp [plowP] at h, fun p p' h => by simp [plowN] at h,
      fun ps ps' h hh => ?_, fun ps ps' h hh => ?_⟩
    · induction ps generalizing ps' with
      | nil => cases ps' <;> simp [plowPs] at h ⊢
      | cons p ps _ => cases ps' <;> simp [plowPs, plowP] at h
    · induction ps generalizing ps' with
      | nil => cases ps' <;> simp [plowNs] at h; rw [ftruth_allA] at hh; cases hh
      | cons p ps _ => cases ps' <;> simp [plowNs, plowN] at h
  | succ n ih =>
    obtain ⟨ihP, ihN, ihPs, ihNs⟩ := ih
    -- a disjunction that holds has an operand that holds, after operands that don't
    have hOr : ∀ ps ps', plowPs S Γ H HF Bl FkP FkN n ps ps' = true →
        plowNs S Γ H HF Bl FkP FkN n ps.dropLast ps'.dropLast = true →
        ftruth_anyA A noGraph O P f env ps = .Ok true →
        ∃ N, ∀ m, N ≤ m → (∃ e ∈ ps', PH O G Pq D Sq Γq env' m e) ∧
          ((∀ e ∈ ps', hasFnEq D Sq Γq e = false ∧ evalShape true e = true ∧
            evalShape false e = true) → feval_or G O Pq m env' ps' = .Ok (.BoolV true)) := by
      intro ps
      induction ps with
      | nil => intro ps' _ _ hh; rw [ftruth_anyA] at hh; cases hh
      | cons p ps ihl =>
        intro ps' hP0 hN0 hh
        cases ps' with
        | nil => simp [plowPs] at hP0
        | cons p' ps' =>
          simp only [plowPs, Bool.and_eq_true] at hP0
          rw [ftruth_anyA] at hh
          split at hh
          · next b hb =>
            cases b
            · simp only [Bool.false_eq_true, dite_false] at hh
              cases ps with
              | nil => rw [ftruth_anyA] at hh; cases hh
              | cons q qs =>
                cases ps' with
                | nil => simp [plowPs] at hP0
                | cons q' qs' =>
                  simp only [List.dropLast_cons₂, plowNs, Bool.and_eq_true] at hN0
                  obtain ⟨N1, h1⟩ := ihN p p' hN0.1 hb
                  obtain ⟨N2, h2⟩ := ihl (q' :: qs') hP0.2 hN0.2 hh
                  refine ⟨max N1 N2, fun m hm => ⟨?_, fun hs => ?_⟩⟩
                  · obtain ⟨e, he, h3⟩ := (h2 m (le_trans (le_max_right _ _) hm)).1
                    exact ⟨e, List.mem_cons_of_mem _ he, h3⟩
                  · have h4 := (h1 m (le_trans (le_max_left _ _) hm)).2
                      (hs p' List.mem_cons_self).1 (hs p' List.mem_cons_self).2.2
                    rw [feval_orA]
                    simp only [feval_boolA, h4, Bool.false_eq_true, dite_false]
                    exact (h2 m (le_trans (le_max_right _ _) hm)).2
                      fun e he => hs e (List.mem_cons_of_mem _ he)
            · obtain ⟨N1, h1⟩ := ihP p p' hP0.1 hb
              refine ⟨N1, fun m hm => ⟨⟨p', List.mem_cons_self, h1 m hm⟩, fun hs => ?_⟩⟩
              have h4 := (h1 m hm).2 (hs p' List.mem_cons_self).1 (hs p' List.mem_cons_self).2.1
              rw [feval_orA]
              simp only [feval_boolA, h4, dite_true]
          · cases hh
          · cases hh
    -- a conjunction that doesn't hold has an operand that doesn't, after operands that do
    have hAnd : ∀ ps ps', plowNs S Γ H HF Bl FkP FkN n ps ps' = true →
        plowPs S Γ H HF Bl FkP FkN n ps.dropLast ps'.dropLast = true →
        ftruth_allA A noGraph O P f env ps = .Ok false →
        ∃ N, ∀ m, N ≤ m →
          ((∀ e ∈ ps', hasFnEq D Sq Γq e = false ∧ evalShape false e = true ∧
            evalShape true e = true) → feval_and G O Pq m env' ps' = .Ok (.BoolV false)) := by
      intro ps
      induction ps with
      | nil => intro ps' _ _ hh; rw [ftruth_allA] at hh; cases hh
      | cons p ps ihl =>
        intro ps' hN0 hP0 hh
        cases ps' with
        | nil => simp [plowNs] at hN0
        | cons p' ps' =>
          simp only [plowNs, Bool.and_eq_true] at hN0
          rw [ftruth_allA] at hh
          split at hh
          · next b hb =>
            cases b
            · obtain ⟨N1, h1⟩ := ihN p p' hN0.1 hb
              refine ⟨N1, fun m hm hs => ?_⟩
              have h4 := (h1 m hm).2 (hs p' List.mem_cons_self).1 (hs p' List.mem_cons_self).2.1
              rw [feval_andA]
              simp only [feval_boolA, h4, Bool.false_eq_true, dite_false]
            · simp only [dite_true] at hh
              cases ps with
              | nil => rw [ftruth_allA] at hh; cases hh
              | cons q qs =>
                cases ps' with
                | nil => simp [plowNs] at hN0
                | cons q' qs' =>
                  simp only [List.dropLast_cons₂, plowPs, Bool.and_eq_true] at hP0
                  obtain ⟨N1, h1⟩ := ihP p p' hP0.1 hb
                  obtain ⟨N2, h2⟩ := ihl (q' :: qs') hN0.2 hP0.2 hh
                  refine ⟨max N1 N2, fun m hm hs => ?_⟩
                  have h4 := (h1 m (le_trans (le_max_left _ _) hm)).2
                    (hs p' List.mem_cons_self).1 (hs p' List.mem_cons_self).2.2
                  rw [feval_andA]
                  simp only [feval_boolA, h4, dite_true]
                  exact h2 m (le_trans (le_max_right _ _) hm)
                    fun e he => hs e (List.mem_cons_of_mem _ he)
          · cases hh
          · cases hh
    have hPs : (∀ p p', plowP S Γ H HF Bl FkP FkN (n + 1) p p' = true →
        ftruthA A noGraph O P f env p = .Ok true →
        ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m p') →
        ∀ ps ps', plowPs S Γ H HF Bl FkP FkN (n + 1) ps ps' = true →
          ftruth_allA A noGraph O P f env ps = .Ok true →
          ∃ N, ∀ m, N ≤ m → ∀ e ∈ ps', PH O G Pq D Sq Γq env' m e := by
      intro hp ps
      induction ps with
      | nil => intro ps' h _; cases ps' <;> simp [plowPs] at h ⊢
      | cons p ps ihl =>
        intro ps' h hh
        cases ps' with
        | nil => simp [plowPs] at h
        | cons p' ps' =>
          simp only [plowPs, Bool.and_eq_true] at h
          rw [ftruth_allA] at hh
          split at hh
          · next b hb =>
            cases b
            · simp at hh
            · simp only [dite_true] at hh
              obtain ⟨N1, h1⟩ := hp p p' h.1 hb
              obtain ⟨N2, h2⟩ := ihl ps' h.2 hh
              refine ⟨max N1 N2, fun m hm e he => ?_⟩
              rcases List.mem_cons.mp he with rfl | he
              · exact h1 m (le_trans (le_max_left _ _) hm)
              · exact h2 m (le_trans (le_max_right _ _) hm) e he
          · cases hh
          · cases hh
    have hNs : (∀ p p', plowN S Γ H HF Bl FkP FkN (n + 1) p p' = true →
        ftruthA A noGraph O P f env p = .Ok false →
        ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m p') →
        ∀ ps ps', plowNs S Γ H HF Bl FkP FkN (n + 1) ps ps' = true →
          ftruth_allA A noGraph O P f env ps = .Ok false →
          ∃ N, ∀ m, N ≤ m → ∃ e ∈ ps', NF O G Pq D Sq Γq env' m e := by
      intro hp ps
      induction ps with
      | nil => intro ps' h hh; rw [ftruth_allA] at hh; cases hh
      | cons p ps ihl =>
        intro ps' h hh
        cases ps' with
        | nil => simp [plowNs] at h
        | cons p' ps' =>
          simp only [plowNs, Bool.and_eq_true] at h
          rw [ftruth_allA] at hh
          split at hh
          · next b hb =>
            cases b
            · obtain ⟨N1, h1⟩ := hp p p' h.1 hb
              exact ⟨N1, fun m hm => ⟨p', List.mem_cons_self, h1 m hm⟩⟩
            · simp only [dite_true] at hh
              obtain ⟨N2, h2⟩ := ihl ps' h.2 hh
              exact ⟨N2, fun m hm => by
                obtain ⟨e, he, h3⟩ := h2 m hm
                exact ⟨e, List.mem_cons_of_mem _ he, h3⟩⟩
          · cases hh
          · cases hh
    have hP : ∀ p p', plowP S Γ H HF Bl FkP FkN (n + 1) p p' = true →
        ftruthA A noGraph O P f env p = .Ok true →
        ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m p' := by
      intro p p' h hh
      rcases plowP_succ h with ⟨a, b, a', b', rfl, rfl, hq⟩ | ⟨a, a', rfl, rfl, hq⟩ |
        ⟨ps, ps', rfl, rfl, hq⟩ | ⟨l, r, l', r', rfl, rfl, hl, hr⟩ |
        ⟨l, r, l', r', rfl, rfl, hl, hr⟩ | ⟨a, a', rfl, rfl, hbl, hq⟩ |
        ⟨ps, ps', rfl, hp', hP0, hN0, hsh⟩ | hq
      · -- an extensional equality that holds
        unfold extLow at hq
        split at hq
        · next k k' hk hk' =>
          simp only [Bool.and_eq_true] at hq
          obtain ⟨⟨hf, hf'⟩, _⟩ := hq
          obtain ⟨x, y, hx, hy, hxy⟩ := ftruth_extEquals hh
          obtain ⟨x', hx', N1, h1⟩ := hL a a' k (.inl hf) x hx
          obtain ⟨y', hy', N2, h2⟩ := hL b b' k (.inl hf') y hy
          exact ⟨max N1 N2, fun m hm => hEqP k x y x' y' a b a' b' m hf hf' hx' hy' hxy
            (h1 m (le_trans (le_max_left _ _) hm)) (h2 m (le_trans (le_max_right _ _) hm))⟩
        · cases hq
      · -- a negation
        rw [ftruthA] at hh
        split at hh
        · next b hb =>
          cases b
          · obtain ⟨N, hN⟩ := ihN a a' hq hb
            refine ⟨N, fun m hm => ⟨.not (hN m hm).1, fun h1 h2 => ?_⟩⟩
            simp only [hasFnEq] at h1
            simp only [evalShape, Bool.not_true] at h2
            simpa using feval_not_ok ((hN m hm).2 h1 h2)
          · cases hh
        · cases hh
        · cases hh
      · -- a conjunction
        rw [ftruthA] at hh
        obtain ⟨N, hN⟩ := ihPs ps ps' hq hh
        refine ⟨N, fun m hm => ⟨.and fun e he => (hN m hm e he).1, fun h1 h2 => ?_⟩⟩
        rw [fevalA]
        exact feval_and_all fun e he =>
          (hN m hm e he).2 (hasFnEq_and h1 e he) (evalShape_and h2 e he)
      · -- an implication
        rw [ftruthA] at hh
        split at hh
        · next b hb =>
          cases b
          · obtain ⟨N, hN⟩ := ihN l l' hl hb
            refine ⟨N, fun m hm => ⟨.impL (hN m hm).1, fun _ h2 => ?_⟩⟩
            obtain ⟨rfl, -⟩ := evalShape_implies h2
            have h3 := (hN m hm).2 (by simp [hasFnEq]) (by simp [evalShape])
            rw [fevalA] at h3
            cases h3
          · simp only [dite_true] at hh
            obtain ⟨N, hN⟩ := ihP r r' hr hh
            refine ⟨N, fun m hm => ⟨.impR (hN m hm).1, fun h1 h2 => ?_⟩⟩
            obtain ⟨rfl, h3⟩ := evalShape_implies h2
            simp only [hasFnEq, Bool.false_or] at h1
            exact feval_implies_true ((hN m hm).2 h1 h3)
        · cases hh
        · cases hh
      · -- the negation of an implication: its premise holds and its conclusion doesn't
        rw [ftruthA] at hh
        split at hh
        · next b hb =>
          cases b
          · rw [ftruthA] at hb
            split at hb
            · next c hc =>
              cases c
              · simp at hb
              · simp only [dite_true] at hb
                obtain ⟨N1, h1⟩ := ihP l l' hl hc
                have h2 : ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m r' := by
                  rcases hr with hr | ⟨⟨a, b, rfl⟩, hr⟩
                  · exact ihP _ r' hr (by rw [ftruthA, hb]; rfl)
                  · obtain ⟨N, hN⟩ := hB _ _ hr (ftruth_not_equals hb)
                    exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
                obtain ⟨N2, h2⟩ := h2
                have hall : ∀ m, max N1 N2 ≤ m → ∀ e ∈ [l', r'], PH O G Pq D Sq Γq env' m e := by
                  intro m hm e he
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl
                  · exact h1 m (le_trans (le_max_left _ _) hm)
                  · exact h2 m (le_trans (le_max_right _ _) hm)
                refine ⟨max N1 N2, fun m hm => ⟨.and fun e he => (hall m hm e he).1,
                  fun h1 h2 => ?_⟩⟩
                rw [fevalA]
                exact feval_and_all fun e he =>
                  (hall m hm e he).2 (hasFnEq_and h1 e he) (evalShape_and h2 e he)
            · cases hb
            · cases hb
          · cases hh
        · cases hh
        · cases hh
      · -- the negation of an expression whose values are Booleans
        rw [ftruthA] at hh
        split at hh
        · next b hb =>
          cases b
          · have ha := Inox.FMono.ftruth_bool hb (hBl a hbl)
            have hna : fevalA A noGraph O P f env (.Not a) = .Ok (.BoolV true) := by
              rw [fevalA]; simp only [feval_boolA, ha]; rfl
            obtain ⟨N, hN⟩ := hB _ _ hq (Inox.FMono.ftruth_of_bool hna)
            exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
          · cases hh
        · cases hh
        · cases hh
      · -- a disjunction that holds
        rw [ftruthA] at hh
        obtain ⟨N, hN⟩ := hOr ps ps' hP0 hN0 hh
        have hor : ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m (.Or ps') := fun m hm => by
          obtain ⟨e, he, h3⟩ := (hN m hm).1
          refine ⟨.or he h3.1, fun hf _ => ?_⟩
          rw [fevalA]
          exact (hN m hm).2 fun e he =>
            ⟨hasFnEq_or hf e he, (hsh e he).1, (hsh e he).2⟩
        rcases hp' with rfl | rfl
        · exact ⟨N, hor⟩
        · refine ⟨N, fun m hm => ⟨.impR (hor m hm).1, fun hf _ => ?_⟩⟩
          exact feval_implies_true ((hor m hm).2 (by simpa [hasFnEq] using hf) (by simp [evalShape]))
      · -- a Boolean expression
        obtain ⟨N, hN⟩ := hB _ _ hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
    have hN : ∀ p p', plowN S Γ H HF Bl FkP FkN (n + 1) p p' = true →
        ftruthA A noGraph O P f env p = .Ok false →
        ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m p' := by
      intro p p' h hh
      rcases plowN_succ h with ⟨a, b, a', b', rfl, rfl, hq⟩ | ⟨a, a', rfl, rfl, hq⟩ |
        ⟨ps, ps', rfl, rfl, hq⟩ | ⟨l, r, l', r', rfl, rfl, hl, hr⟩ |
        ⟨l, r, l', r', rfl, rfl, hsl, hsr, hl, hr⟩ | ⟨ps, ps', rfl, hp', hq⟩ | hq
      rotate_left 3
      · -- an implication that doesn't hold, lowered from `true` to a disjunction
        obtain ⟨hl0, hr0⟩ := ftruth_implies_false hh
        obtain ⟨N1, h1⟩ := ihN _ l' hl hl0
        obtain ⟨N2, h2⟩ := ihN r r' hr hr0
        refine ⟨max N1 N2, fun m hm => ⟨.imp (.bool (by rw [fevalA])) (.or fun e he => ?_),
          fun hf hs => ?_⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact (h1 m (le_trans (le_max_left _ _) hm)).1
          · exact (h2 m (le_trans (le_max_right _ _) hm)).1
        · obtain ⟨-, hs⟩ := evalShape_implies hs
          simp only [evalShape, List.all_eq_true] at hs
          have hf' := hasFnEq_and (es := [l', r']) (by simpa [hasFnEq] using hf)
          exact feval_implies_true (feval_or2_false
            ((h1 m (le_trans (le_max_left _ _) hm)).2 (hf' l' (by simp)) (hs ⟨l', by simp⟩ (by simp)))
            ((h2 m (le_trans (le_max_right _ _) hm)).2 (hf' r' (by simp)) (hs ⟨r', by simp⟩ (by simp))))
      · -- an implication that doesn't hold, lowered to a disjunction
        obtain ⟨hl0, hr0⟩ := ftruth_implies_false hh
        obtain ⟨N1, h1⟩ := ihN _ l' hl hl0
        obtain ⟨N2, h2⟩ := ihN r r' hr hr0
        refine ⟨max N1 N2, fun m hm => ⟨.or fun e he => ?_, fun hf _ => ?_⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact (h1 m (le_trans (le_max_left _ _) hm)).1
          · exact (h2 m (le_trans (le_max_right _ _) hm)).1
        · have hf' := hasFnEq_and (es := [l', r']) (by simpa [hasFnEq] using hf)
          exact feval_or2_false ((h1 m (le_trans (le_max_left _ _) hm)).2 (hf' l' (by simp)) hsl)
            ((h2 m (le_trans (le_max_right _ _) hm)).2 (hf' r' (by simp)) hsr)
      · -- a disjunction that doesn't hold: none of its operands holds
        rw [ftruthA] at hh
        have hall : ∀ ps ps', plowNs S Γ H HF Bl FkP FkN n ps ps' = true →
            (∀ p ∈ ps, ftruthA A noGraph O P f env p = .Ok false) →
            ∃ N, ∀ m, N ≤ m → ∀ e ∈ ps', NF O G Pq D Sq Γq env' m e := by
          intro ps
          induction ps with
          | nil => intro ps' h _; cases ps' <;> simp [plowNs] at h ⊢
          | cons p ps ihl =>
            intro ps' h hf
            cases ps' with
            | nil => simp [plowNs] at h
            | cons p' ps' =>
              simp only [plowNs, Bool.and_eq_true] at h
              obtain ⟨N1, h1⟩ := ihN p p' h.1 (hf p List.mem_cons_self)
              obtain ⟨N2, h2⟩ := ihl ps' h.2 fun q hq => hf q (List.mem_cons_of_mem _ hq)
              refine ⟨max N1 N2, fun m hm e he => ?_⟩
              rcases List.mem_cons.mp he with rfl | he
              · exact h1 m (le_trans (le_max_left _ _) hm)
              · exact h2 m (le_trans (le_max_right _ _) hm) e he
        obtain ⟨N, hN⟩ := hall ps ps' hq (ftruth_or_false hh)
        have hor : ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m (.Or ps') := fun m hm =>
          ⟨.or fun e he => (hN m hm e he).1, fun hf hs => by
            rw [fevalA]
            exact feval_or_false fun e he =>
              (hN m hm e he).2 (hasFnEq_or hf e he) (evalShape_or hs e he)⟩
        rcases hp' with rfl | rfl
        · exact ⟨N, hor⟩
        · refine ⟨N, fun m hm => ⟨.imp (.bool (by rw [fevalA])) (hor m hm).1, fun hf hs => ?_⟩⟩
          exact feval_implies_true ((hor m hm).2 (by simpa [hasFnEq] using hf)
            (evalShape_implies hs).2)
      · -- what the base check lowers
        exact hHF _ _ hq hh
      · -- an extensional equality that doesn't hold
        unfold extLowN at hq
        split at hq
        · next k k' hk hk' =>
          simp only [Bool.and_eq_true] at hq
          obtain ⟨⟨hf, hf'⟩, hc⟩ := hq
          obtain ⟨x, y, hx, hy, hxy⟩ := ftruth_extEquals hh
          obtain ⟨x', hx', N1, h1⟩ := hL a a' k (.inr hf) x hx
          obtain ⟨y', hy', N2, h2⟩ := hL b b' k' (.inr hf') y hy
          exact ⟨max N1 N2, fun m hm => hEqN k k' x y x' y' a b a' b' m hf hf' hc hx' hy' hxy
            (h1 m (le_trans (le_max_left _ _) hm)) (h2 m (le_trans (le_max_right _ _) hm))⟩
        · cases hq
      · -- a negation
        rw [ftruthA] at hh
        split at hh
        · next b hb =>
          cases b
          · cases hh
          · obtain ⟨N, hN⟩ := ihP a a' hq hb
            refine ⟨N, fun m hm => ⟨.not (hN m hm).1, fun h1 h2 => ?_⟩⟩
            simp only [hasFnEq] at h1
            simp only [evalShape, Bool.not_false] at h2
            simpa using feval_not_ok ((hN m hm).2 h1 h2)
        · cases hh
        · cases hh
      · -- a conjunction
        rw [ftruthA] at hh
        obtain ⟨hq, hq'⟩ := hq
        obtain ⟨N, hN⟩ := ihNs ps ps' hq hh
        by_cases hs : evalShape false (.And ps') = true
        · obtain ⟨N', hN'⟩ := hAnd ps ps' hq (hq' hs) hh
          refine ⟨max N N', fun m hm => ?_⟩
          obtain ⟨e, he, h3⟩ := hN m (le_trans (le_max_left _ _) hm)
          refine ⟨.and he h3.1, fun hf _ => ?_⟩
          rw [fevalA]
          simp only [evalShape, List.all_eq_true, Bool.and_eq_true] at hs
          exact hN' m (le_trans (le_max_right _ _) hm) fun e he =>
            ⟨hasFnEq_and hf e he, (hs ⟨e, he⟩ (List.mem_attach _ _)).1,
              (hs ⟨e, he⟩ (List.mem_attach _ _)).2⟩
        · exact ⟨N, fun m hm => by
            obtain ⟨e, he, h3⟩ := hN m hm
            exact ⟨.and he h3.1, fun _ h2 => absurd h2 hs⟩⟩
    exact ⟨hP, hN, hPs hP, hNs hN⟩

end Plow

end Inox.Joined
