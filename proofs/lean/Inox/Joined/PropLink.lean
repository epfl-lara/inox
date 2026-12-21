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

/-- The dispatcher of the code kind of elements of a set expression lowered from `s` to `s'`. -/
def extSetCodeOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Expr → Option Id
  | .FiniteSet (e :: _) _, .FiniteSet (e' :: _) _ => match fnKindOf S Γ e e' with
    | some (.code g) => some g
    | _ => none
  | .SetAdd (.FiniteSet [] _) e, .FiniteSet [e'] _ => match fnKindOf S Γ e e' with
    | some (.code g) => some g
    | _ => none
  | .FiniteSet [e] _, .SetAdd (.FiniteSet [] _) e' => match fnKindOf S Γ e e' with
    | some (.code g) => some g
    | _ => none
  | .SetAdd s e, .SetAdd s' e' => match fnKindOf S Γ e e' with
    | some (.code g) => some g
    | _ => extSetCodeOf S Γ s s'
  | .SetUnion s1 s2, .SetUnion s1' s2' => extSetCodeOf S Γ s1 s1' <|> extSetCodeOf S Γ s2 s2'
  | .SetIntersection s1 s2, .SetIntersection s1' s2' =>
    extSetCodeOf S Γ s1 s1' <|> extSetCodeOf S Γ s2 s2'
  | .SetDifference s1 s2, .SetDifference s1' s2' =>
    extSetCodeOf S Γ s1 s1' <|> extSetCodeOf S Γ s2 s2'
  | .IfExpr _ s1 s2, .IfExpr _ s1' s2' =>
    extSetCodeOf S Γ s1 s1' <|> extSetCodeOf S Γ s2 s2'
  | _, _ => none

/-- Whether every expression in `es` is lowered to the corresponding expression in `es'` at the
code kind `.code g`. -/
def extSetListLow (Fk : Expr → Expr → LK → Bool) (g : Id) : List Expr → List Expr → Bool
  | [], [] => true
  | e :: es, e' :: es' => Fk e e' (.code g) && extSetListLow Fk g es es'
  | _, _ => false

/-- Whether the set expression `s` of function values of the code kind `.code g` is lowered to
the set expression `s'` of their integer codes. -/
def extSetLow (H : Expr → Expr → Bool) (Fk : Expr → Expr → LK → Bool) (g : Id) :
    Expr → Expr → Bool
  | .FiniteSet es _, .FiniteSet es' _ => extSetListLow Fk g es es'
  | .SetAdd (.FiniteSet [] _) e, .FiniteSet [e'] _ => Fk e e' (.code g)
  | .FiniteSet [e] _, .SetAdd (.FiniteSet [] _) e' => Fk e e' (.code g)
  | .SetAdd s e, .SetAdd s' e' => extSetLow H Fk g s s' && Fk e e' (.code g)
  | .SetUnion s1 s2, .SetUnion s1' s2' => extSetLow H Fk g s1 s1' && extSetLow H Fk g s2 s2'
  | .SetIntersection s1 s2, .SetIntersection s1' s2' =>
    extSetLow H Fk g s1 s1' && extSetLow H Fk g s2 s2'
  | .SetDifference s1 s2, .SetDifference s1' s2' =>
    extSetLow H Fk g s1 s1' && extSetLow H Fk g s2 s2'
  | .IfExpr c s1 s2, .IfExpr c' s1' s2' =>
    H c c' && H (.Not c) (.Not c') && extSetLow H Fk g s1 s1' && extSetLow H Fk g s2 s2'
  | _, _ => false

/-- Whether the extensional membership `a ∈ s` is lowered to the membership `a' ∈ s'` of their
integer codes at a common code kind. -/
def extMemLow (S : LSig) (Γ : Id → Option (Expr × LK)) (H : Expr → Expr → Bool)
    (Fk : Expr → Expr → LK → Bool) (a s a' s' : Expr) : Bool :=
  match fnKindOf S Γ a a' with
  | some (.code g) => Fk a a' (.code g) && extSetLow H Fk g s s'
  | _ => false

/-- Whether the extensional inclusion `s1 ⊆ s2` is lowered to the inclusion `s1' ⊆ s2'` of sets
of their integer codes at a common code kind. -/
def extSubLow (S : LSig) (Γ : Id → Option (Expr × LK)) (H : Expr → Expr → Bool)
    (Fk : Expr → Expr → LK → Bool) (s1 s2 s1' s2' : Expr) : Bool :=
  let g := (extSetCodeOf S Γ s1 s1' <|> extSetCodeOf S Γ s2 s2').getD ""
  extSetLow H Fk g s1 s1' && extSetLow H Fk g s2 s2'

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
  | _n + 1, .ExtEquals a b, .Equals a' b' => extLow S Γ FkP a b a' b'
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
  | _ + 1, .ExtElementOfSet a s, .ElementOfSet a' s' => extMemLow S Γ H FkP a s a' s'
  | _ + 1, .ExtSubsetOf s1 s2, .SubsetOf s1' s2' => extSubLow S Γ H FkP s1 s2 s1' s2'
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
  | _n + 1, .ExtEquals a b, .Equals a' b' => extLowN S Γ FkN a b a' b'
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
  | _ + 1, .ExtElementOfSet a s, .ElementOfSet a' s' => extMemLow S Γ H FkN a s a' s'
  | _ + 1, .ExtSubsetOf s1 s2, .SubsetOf s1' s2' => extSubLow S Γ H FkN s1 s2 s1' s2'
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
    (∃ a s a' s', p = .ExtElementOfSet a s ∧ p' = .ElementOfSet a' s' ∧ extMemLow S Γ H FkP a s a' s' = true) ∨
    (∃ s1 s2 s1' s2', p = .ExtSubsetOf s1 s2 ∧ p' = .SubsetOf s1' s2' ∧ extSubLow S Γ H FkP s1 s2 s1' s2' = true) ∨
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
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))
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
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))
  · simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl, .inr rfl, h1, h2, h3⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))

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
    (∃ a s a' s', p = .ExtElementOfSet a s ∧ p' = .ElementOfSet a' s' ∧ extMemLow S Γ H FkN a s a' s' = true) ∨
    (∃ s1 s2 s1' s2', p = .ExtSubsetOf s1 s2 ∧ p' = .SubsetOf s1' s2' ∧ extSubLow S Γ H FkN s1 s2 s1' s2' = true) ∨
    HF p p' = true := by
  unfold plowN at h
  split at h <;> simp_all
  exact .inl fun ha => h.2.resolve_left (by simp [ha])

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

/-- Inserting closures into a set list prepends them in reverse order without deduplicating. -/
theorem set_insert_all_closures {O : Oracle} {P : Program} {f : Int} :
    ∀ {xs vs : List Value}, (∀ v ∈ vs, has_closure v = true) →
      set_insert_all O P f xs vs = .Ok (vs.reverse ++ xs)
  | xs, [], _ => by simp [set_insert_all]
  | xs, v :: vs, hvs => by
    have hv : has_closure v = true := hvs v List.mem_cons_self
    have ih : set_insert_all O P f (v :: xs) vs = .Ok (vs.reverse ++ v :: xs) :=
      set_insert_all_closures fun w hw => hvs w (List.mem_cons_of_mem _ hw)
    simp only [set_insert_all, set_insert, hv, dite_true, ih, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]

/-- Whether an integer value is contained in a list of integer values. -/
theorem set_contains_ints {O : Oracle} (hO : O.Sound) {Q : Program} {m : Int} :
    ∀ (is : List Int) (i : Int),
      O.set_contains Q m (is.map Value.IntV) (.IntV i) = .Ok (decide (i ∈ is))
  | [], i => by
    rw [hO.set_contains]
    simp
  | j :: is, i => by
    rw [hO.set_contains]
    simp only [List.map_cons, hO.value_eq]
    by_cases hij : j = i
    · subst hij
      simp
    · have hij' : ¬ Value.IntV j = Value.IntV i := fun h => hij (Value.IntV.inj h)
      have hne : i ≠ j := fun h => hij h.symm
      simp [hij', hne, set_contains_ints hO is i]

/-- Inserting an integer into a list of integers produces a list with the union of elements. -/
theorem set_insert_ints {O : Oracle} (hO : O.Sound) (is : List Int) (i : Int) :
    ∃ ks : List Int, (∀ k, k ∈ ks ↔ k = i ∨ k ∈ is) ∧
      ∀ Q m, set_insert O Q m (is.map Value.IntV) (.IntV i) = .Ok (ks.map Value.IntV) := by
  by_cases hi : i ∈ is
  · refine ⟨is, fun k => ⟨.inr, fun hk => hk.elim (fun h => h ▸ hi) id⟩, fun Q m => ?_⟩
    simp only [set_insert, has_closure, reduceCtorEq, dite_false, set_contains_ints hO is i, hi,
      decide_true, dite_true]
  · refine ⟨i :: is, fun _ => List.mem_cons, fun Q m => ?_⟩
    simp only [set_insert, has_closure, dite_false, set_contains_ints hO is i, hi,
      decide_false, Bool.false_eq_true, dite_false, List.map_cons]

/-- Inserting a list of integers into another produces a list with the union of elements. -/
theorem set_insert_all_ints {O : Oracle} (hO : O.Sound) :
    ∀ (is js : List Int), ∃ ks : List Int, (∀ k, k ∈ ks ↔ k ∈ is ∨ k ∈ js) ∧
      ∀ Q m, set_insert_all O Q m (is.map Value.IntV) (js.map Value.IntV) = .Ok (ks.map Value.IntV)
  | is, [] => ⟨is, fun k => by simp, fun Q m => by simp [set_insert_all]⟩
  | is, j :: js => by
    obtain ⟨ms, hm, hmi⟩ := set_insert_ints hO is j
    obtain ⟨ks, hk, hki⟩ := set_insert_all_ints hO ms js
    refine ⟨ks, fun k => ?_, fun Q m => ?_⟩
    · rw [hk, hm]
      simp [or_left_comm, or_assoc]
    · simp only [List.map_cons, set_insert_all, hmi Q m, hki Q m]

/-- The subset oracle test on integer lists computes pointwise membership. -/
theorem subset_ints {O : Oracle} (hO : O.Sound) {Q : Program} {m : Int} :
    ∀ (is js : List Int),
      O.subset Q m (is.map Value.IntV) (js.map Value.IntV) = .Ok (is.all fun i => decide (i ∈ js))
  | [], _ => by rw [hO.subset]; rfl
  | i :: is, js => by
    rw [hO.subset]
    simp only [List.map_cons, set_contains_ints hO js i, List.all_cons]
    by_cases hi : i ∈ js
    · simp [hi, subset_ints hO is js]
    · simp [hi]

theorem ext_member_eq_true {O : Oracle} {P : Program} {xs : List Value} {v : Value} :
    ext_member O P xs v = true ↔ ∃ w ∈ xs, O.ext_equal P v w = true := by
  induction xs with
  | nil => simp [ext_member]
  | cons x rest ih =>
    simp only [ext_member, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]

theorem ext_subset_eq_true {O : Oracle} {P : Program} {xs ys : List Value} :
    ext_subset O P xs ys = true ↔ ∀ v ∈ xs, ext_member O P ys v = true := by
  induction xs with
  | nil => simp [ext_subset]
  | cons x rest ih =>
    simp only [ext_subset, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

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

/-- An extensional set membership that `ftruth` decides evaluates its element and set. -/
theorem ftruth_extElementOfSet {A : Asm} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {a s : Expr} {r : Bool}
    (h : ftruthA A noGraph O P f env (.ExtElementOfSet a s) = .Ok r) :
    ∃ v base xs, fevalA A noGraph O P f env a = .Ok v ∧
      fevalA A noGraph O P f env s = .Ok (.SetV base xs) ∧ ext_member O P xs v = r := by
  rw [ftruthA] at h
  split at h
  · next v hv =>
    split at h
    · next base xs hs =>
      split at h
      · cases h; exact ⟨v, base, xs, hv, hs, rfl⟩
      · cases h
    · cases h
    · cases h
    · cases h
  · cases h
  · cases h

/-- An extensional set inclusion that `ftruth` decides evaluates both sets. -/
theorem ftruth_extSubsetOf {A : Asm} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {s1 s2 : Expr} {r : Bool}
    (h : ftruthA A noGraph O P f env (.ExtSubsetOf s1 s2) = .Ok r) :
    ∃ b1 xs b2 ys, fevalA A noGraph O P f env s1 = .Ok (.SetV b1 xs) ∧
      fevalA A noGraph O P f env s2 = .Ok (.SetV b2 ys) ∧ ext_subset O P xs ys = r := by
  rw [ftruthA] at h
  split at h
  · next b1 xs hs1 =>
    split at h
    · next b2 ys hs2 =>
      split at h
      · cases h; exact ⟨b1, xs, b2, ys, hs1, hs2, rfl⟩
      · cases h
    · cases h
    · cases h
    · cases h
  · cases h
  · cases h
  · cases h

theorem feval_setA_eq {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {s : Value} (h : feval_setA A G O P fuel env e = .Ok s) :
    ∃ base xs, s = .SetV base xs ∧ fevalA A G O P fuel env e = .Ok (.SetV base xs) := by
  rw [feval_setA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact ⟨_, _, rfl, hv⟩
    · cases h
  · cases h
  · cases h

theorem feval_setA_of_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {base : Ty} {xs : List Value}
    (h : fevalA A G O P fuel env e = .Ok (.SetV base xs)) :
    feval_setA A G O P fuel env e = .Ok (.SetV base xs) := by
  rw [feval_setA, h]

theorem feval_setA_empty {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {b : Ty} :
    feval_setA A G O P fuel env (.FiniteSet [] b) =
      .Ok (.SetV (O.resolve (env_types env) b) []) := by
  rw [feval_setA, fevalA]
  unfold feval_listA
  unfold set_insert_all
  rfl

/-- Bidirectional element-wise relation between source closure elements and lowered integer codes. -/
def SetRel (Rel : LK → Value → Value → Prop) (g : Id) (xs : List Value) (is : List Int) : Prop :=
  (∀ v ∈ xs, ∃ i ∈ is, Rel (.code g) v (.IntV i)) ∧
  (∀ i ∈ is, ∃ v ∈ xs, Rel (.code g) v (.IntV i))

theorem extSetListLow_sound {A : Asm} {f : Int} {Fk : Expr → Expr → LK → Bool} {g : Id}
    (hL : ∀ e e', Fk e e' (.code g) = true → ∀ v, fevalA A noGraph O P f env e = .Ok v →
      ∃ v', Rel (.code g) v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
    (hCode : ∀ v v', Rel (.code g) v v' → has_closure v = true ∧ ∃ i : Int, v' = .IntV i) :
    ∀ {es es' : List Expr} {vs : List Value},
      extSetListLow Fk g es es' = true → feval_listA A noGraph O P f env es = .Ok vs →
      ∃ is : List Int, SetRel Rel g vs is ∧ (∀ v ∈ vs, has_closure v = true) ∧
        (vs ≠ [] → ∃ a a', Fk a a' (.code g) = true) ∧
        ∃ N, ∀ m, N ≤ m → feval_list G O Pq m env' es' = .Ok (is.map Value.IntV)
  | [], es', vs, h, hv => by
    cases es' with
    | nil =>
      unfold feval_listA at hv
      cases hv
      exact ⟨[], ⟨fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h)⟩,
        fun _ h => False.elim (List.not_mem_nil h),
        fun h => absurd rfl h, 0, fun _ _ => by unfold feval_listA; rfl⟩
    | cons _ _ => simp [extSetListLow] at h
  | e :: es, es', vs, h, hv => by
    cases es' with
    | nil => simp [extSetListLow] at h
    | cons e' es' =>
      simp only [extSetListLow, Bool.and_eq_true] at h
      obtain ⟨hfk, hrest⟩ := h
      unfold feval_listA at hv
      split at hv
      · next v hve =>
        split at hv
        · next vs' hvs =>
          cases hv
          obtain ⟨v', hr, N1, h1⟩ := hL e e' hfk v hve
          obtain ⟨hc, i, rfl⟩ := hCode v v' hr
          obtain ⟨is, hsr, hcs, _, N2, h2⟩ := extSetListLow_sound hL hCode hrest hvs
          refine ⟨i :: is, ⟨fun w hw => ?_, fun j hj => ?_⟩, fun w hw => ?_, fun _ => ⟨e, e', hfk⟩,
            max N1 N2, fun m hm => ?_⟩
          · rcases List.mem_cons.mp hw with rfl | hw
            · exact ⟨i, List.mem_cons_self, hr⟩
            · obtain ⟨j, hj, hr'⟩ := hsr.1 w hw
              exact ⟨j, List.mem_cons_of_mem _ hj, hr'⟩
          · rcases List.mem_cons.mp hj with rfl | hj
            · exact ⟨v, List.mem_cons_self, hr⟩
            · obtain ⟨w, hw, hr'⟩ := hsr.2 j hj
              exact ⟨w, List.mem_cons_of_mem _ hw, hr'⟩
          · rcases List.mem_cons.mp hw with rfl | hw
            · exact hc
            · exact hcs w hw
          · unfold feval_listA
            rw [h1 m (le_trans (le_max_left _ _) hm), h2 m (le_trans (le_max_right _ _) hm)]
            rfl
        · cases hv
        · cases hv
      · cases hv
      · cases hv

theorem feval_boolA_eq {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {b : Bool} (h : feval_boolA A G O P fuel env e = .Ok b) :
    fevalA A G O P fuel env e = .Ok (.BoolV b) := by
  rw [feval_boolA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem feval_not_true_inv {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} {a : Expr}
    (h : feval G O P m env (.Not a) = .Ok (.BoolV true)) :
    feval G O P m env a = .Ok (.BoolV false) := by
  rw [fevalA] at h
  split at h
  · next b hb =>
    cases b
    · exact feval_boolA_eq hb
    · simp at h
  · cases h
  · cases h

/-- Filtering a list against the empty set keeps nothing when `keep = true` and keeps every
element when `keep = false`. -/
theorem set_filter_nil_right {O : Oracle} (hO : O.Sound) {P : Program} {f : Int} {keep : Bool} :
    ∀ (xs : List Value), set_filter O P f xs [] keep = .Ok (if keep then [] else xs)
  | [] => by cases keep <;> simp [set_filter]
  | x :: xs => by
    rw [set_filter, hO.set_contains, set_filter_nil_right hO xs]
    cases keep <;> simp

/-- Filtering against a non-empty list of closures gets stuck because `value_eq` is stuck on
closures; hence a successful `set_filter` implies either the left or the right set is empty. -/
theorem set_filter_closures_empty {O : Oracle} (hO : O.Sound) {P : Program} {f : Int}
    {xs ys zs : List Value} {keep : Bool}
    (hy : ∀ y ∈ ys, ∃ ps b e, y = .ClosureV ps b e)
    (h : set_filter O P f xs ys keep = .Ok zs) :
    (xs = [] ∧ zs = []) ∨ (ys = [] ∧ zs = if keep then [] else xs) := by
  cases xs with
  | nil =>
    simp only [set_filter, Result.Ok.injEq] at h
    exact .inl ⟨rfl, h.symm⟩
  | cons x rest =>
    cases ys with
    | nil =>
      rw [set_filter_nil_right hO (x :: rest)] at h
      exact .inr ⟨rfl, (Result.Ok.inj h).symm⟩
    | cons y yr =>
      obtain ⟨ps, b, e, rfl⟩ := hy y List.mem_cons_self
      rw [set_filter, hO.set_contains] at h
      dsimp only at h
      rw [hO.value_eq] at h
      cases h

theorem extSetLow_cases {H : Expr → Expr → Bool} {Fk : Expr → Expr → LK → Bool} {g : Id}
    {s s' : Expr} (h : extSetLow H Fk g s s' = true) :
    (∃ es b es' b', s = .FiniteSet es b ∧ s' = .FiniteSet es' b' ∧ extSetListLow Fk g es es' = true) ∨
    (∃ b0 e e' b', s = .SetAdd (.FiniteSet [] b0) e ∧ s' = .FiniteSet [e'] b' ∧ Fk e e' (.code g) = true) ∨
    (∃ e b0 b1 e', s = .FiniteSet [e] b0 ∧ s' = .SetAdd (.FiniteSet [] b1) e' ∧ Fk e e' (.code g) = true) ∨
    (∃ s0 e s0' e', s = .SetAdd s0 e ∧ s' = .SetAdd s0' e' ∧ extSetLow H Fk g s0 s0' = true ∧ Fk e e' (.code g) = true) ∨
    (∃ s1 s2 s1' s2', s = .SetUnion s1 s2 ∧ s' = .SetUnion s1' s2' ∧ extSetLow H Fk g s1 s1' = true ∧ extSetLow H Fk g s2 s2' = true) ∨
    (∃ s1 s2 s1' s2', s = .SetIntersection s1 s2 ∧ s' = .SetIntersection s1' s2' ∧ extSetLow H Fk g s1 s1' = true ∧ extSetLow H Fk g s2 s2' = true) ∨
    (∃ s1 s2 s1' s2', s = .SetDifference s1 s2 ∧ s' = .SetDifference s1' s2' ∧ extSetLow H Fk g s1 s1' = true ∧ extSetLow H Fk g s2 s2' = true) ∨
    (∃ c s1 s2 c' s1' s2', s = .IfExpr c s1 s2 ∧ s' = .IfExpr c' s1' s2' ∧
      H c c' = true ∧ H (.Not c) (.Not c') = true ∧
      extSetLow H Fk g s1 s1' = true ∧ extSetLow H Fk g s2 s2' = true) := by
  unfold extSetLow at h
  split at h
  · exact .inl ⟨_, _, _, _, rfl, rfl, h⟩
  · exact .inr (.inl ⟨_, _, _, _, rfl, rfl, h⟩)
  · exact .inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h⟩))
  · simp only [Bool.and_eq_true] at h
    exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h.1, h.2⟩)))
  · simp only [Bool.and_eq_true] at h
    exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h.1, h.2⟩))))
  · simp only [Bool.and_eq_true] at h
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h.1, h.2⟩)))))
  · simp only [Bool.and_eq_true] at h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h.1, h.2⟩))))))
  · simp only [Bool.and_eq_true] at h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩))))))
  · cases h

theorem extSetLow_sound (hO : O.Sound) {A : Asm} {f : Int}
    {H : Expr → Expr → Bool} {Fk : Expr → Expr → LK → Bool} {g : Id}
    (hB : ∀ e e', H e e' = true →
      ftruthA A noGraph O P f env e = .Ok true →
        ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok (.BoolV true))
    (hL : ∀ e e', Fk e e' (.code g) = true → ∀ v, fevalA A noGraph O P f env e = .Ok v →
      ∃ v', Rel (.code g) v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
    (hCode : ∀ v v', Rel (.code g) v v' → (∃ ps b e, v = .ClosureV ps b e) ∧ ∃ i : Int, v' = .IntV i)
    (s s' : Expr) {base : Ty} {xs : List Value}
    (h : extSetLow H Fk g s s' = true) (hs : fevalA A noGraph O P f env s = .Ok (.SetV base xs)) :
    ∃ is : List Int, SetRel Rel g xs is ∧ (xs ≠ [] → ∃ a a', Fk a a' (.code g) = true) ∧
      ∃ N, ∀ m, N ≤ m → ∃ base', feval G O Pq m env' s' = .Ok (.SetV base' (is.map Value.IntV)) := by
  have hCodeClo : ∀ v v', Rel (.code g) v v' → has_closure v = true ∧ ∃ i : Int, v' = .IntV i :=
    fun v v' hr =>
      let ⟨⟨_, _, _, hv⟩, hi⟩ := hCode v v' hr
      ⟨hv ▸ rfl, hi⟩
  rcases extSetLow_cases h with ⟨es, b, es', b', rfl, rfl, h⟩ |
    ⟨b0, e, e', b', rfl, rfl, h⟩ | ⟨e, b0, b1, e', rfl, rfl, h⟩ |
    ⟨s0, e, s0', e', heqs, rfl, hsLow, hfk⟩ | ⟨s1, s2, s1', s2', heqs, rfl, hsLow1, hsLow2⟩ |
    ⟨s1, s2, s1', s2', heqs, rfl, hsLow1, hsLow2⟩ | ⟨s1, s2, s1', s2', heqs, rfl, hsLow1, hsLow2⟩ |
    ⟨c, s1, s2, c', s1', s2', heqs, rfl, hcPos, hcNeg, hsLow1, hsLow2⟩
  · rw [fevalA] at hs
    cases hvl : feval_listA A noGraph O P f env es with
    | Stuck => simp [hvl] at hs
    | OutOfFuel => simp [hvl] at hs
    | Ok vs =>
      obtain ⟨is, hsr, hcs, hne, N, hN⟩ := extSetListLow_sound hL hCodeClo h hvl
      rw [hvl] at hs; dsimp only at hs
      rw [set_insert_all_closures (xs := []) hcs] at hs
      simp only [Result.Ok.injEq, Value.SetV.injEq] at hs
      obtain ⟨_, rfl⟩ := hs
      obtain ⟨ks, hks, hksi⟩ := set_insert_all_ints hO [] is
      refine ⟨ks, ⟨fun v hv => ?_, fun k hk => ?_⟩, fun hxne => ?_, N, fun m hm => ?_⟩
      · have hv' : v ∈ vs := by simpa using hv
        obtain ⟨i, hi, hri⟩ := hsr.1 v hv'
        exact ⟨i, (hks i).2 (.inr hi), hri⟩
      · have hk' : k ∈ is := by simpa using (hks k).1 hk
        obtain ⟨v, hv, hrv⟩ := hsr.2 k hk'
        exact ⟨v, by simpa using hv, hrv⟩
      · refine hne fun hv => hxne ?_
        simp [hv]
      · refine ⟨O.resolve (env_types env') b', ?_⟩
        rw [fevalA, hN m hm]; dsimp only
        rw [show ([] : List Value) = ([] : List Int).map Value.IntV from rfl, hksi]
  · rw [fevalA, feval_setA_empty] at hs
    dsimp only [set_elems] at hs
    cases hve : fevalA A noGraph O P f env e with
    | Stuck => simp [hve] at hs
    | OutOfFuel => simp [hve] at hs
    | Ok v =>
      obtain ⟨v', hr, N, hN⟩ := hL e e' h v hve
      obtain ⟨hcv, i, rfl⟩ := hCodeClo v v' hr
      have hsi : set_insert O P f [] v = .Ok [v] := by simp [set_insert, hcv]
      rw [hve] at hs; dsimp only at hs
      rw [hsi] at hs
      simp only [set_with, Result.Ok.injEq, Value.SetV.injEq] at hs
      obtain ⟨_, rfl⟩ := hs
      obtain ⟨ks, hks, hksi⟩ := set_insert_all_ints hO [] [i]
      refine ⟨ks, ⟨fun w hw => ?_, fun k hk => ?_⟩, fun _ => ⟨e, e', h⟩, N, fun m hm => ?_⟩
      · simp only [List.mem_singleton] at hw; subst hw
        exact ⟨i, (hks i).2 (.inr (by simp)), hr⟩
      · have hki : k = i := by simpa using (hks k).1 hk
        subst hki
        exact ⟨v, by simp, hr⟩
      · refine ⟨O.resolve (env_types env') b', ?_⟩
        have hvl : feval_list G O Pq m env' [e'] = .Ok ([i].map Value.IntV) := by
          unfold feval_listA
          rw [hN m hm]
          unfold feval_listA
          rfl
        rw [fevalA, hvl]; dsimp only
        rw [show ([] : List Value) = ([] : List Int).map Value.IntV from rfl, hksi]
  · rw [fevalA] at hs
    cases hve : fevalA A noGraph O P f env e with
    | Stuck =>
      have hvl : feval_listA A noGraph O P f env [e] = .Stuck := by unfold feval_listA; rw [hve]
      simp [hvl] at hs
    | OutOfFuel =>
      have hvl : feval_listA A noGraph O P f env [e] = .OutOfFuel := by unfold feval_listA; rw [hve]
      simp [hvl] at hs
    | Ok v =>
      obtain ⟨v', hr, N, hN⟩ := hL e e' h v hve
      obtain ⟨hcv, i, rfl⟩ := hCodeClo v v' hr
      have hvl : feval_listA A noGraph O P f env [e] = .Ok [v] := by
        unfold feval_listA; rw [hve]; unfold feval_listA; rfl
      have hsi : set_insert_all O P f [] [v] = .Ok [v] := by
        simp [set_insert_all, set_insert, hcv]
      rw [hvl] at hs; dsimp only at hs
      rw [hsi] at hs
      simp only [Result.Ok.injEq, Value.SetV.injEq] at hs
      obtain ⟨_, rfl⟩ := hs
      obtain ⟨ks, hks, hki⟩ := set_insert_ints hO [] i
      refine ⟨ks, ⟨fun w hw => ?_, fun k hk => ?_⟩, fun _ => ⟨e, e', h⟩, N, fun m hm => ?_⟩
      · simp only [List.mem_singleton] at hw; subst hw
        exact ⟨i, (hks i).2 (.inl rfl), hr⟩
      · have hki' : k = i := by simpa using (hks k).1 hk
        subst hki'
        exact ⟨v, by simp, hr⟩
      · refine ⟨O.resolve (env_types env') b1, ?_⟩
        rw [fevalA, feval_setA_empty]; dsimp only [set_elems, set_with]
        rw [hN m hm]; dsimp only
        rw [show ([] : List Value) = ([] : List Int).map Value.IntV from rfl, hki]
  · have hwf : sizeOf s0 < sizeOf s := by rw [heqs]; simp +arith
    rw [heqs] at hs
    rw [fevalA] at hs
    cases hs0 : feval_setA A noGraph O P f env s0 with
    | Stuck => simp [hs0] at hs
    | OutOfFuel => simp [hs0] at hs
    | Ok sv =>
      obtain ⟨b0, xs0, rfl, hsv⟩ := feval_setA_eq hs0
      rw [hs0] at hs; dsimp only [set_elems] at hs
      cases hve : fevalA A noGraph O P f env e with
      | Stuck => simp [hve] at hs
      | OutOfFuel => simp [hve] at hs
      | Ok v =>
        obtain ⟨is, hsr, _, N1, h1⟩ := extSetLow_sound hO hB hL hCode s0 s0' hsLow hsv
        obtain ⟨v', hr, N2, h2⟩ := hL e e' hfk v hve
        obtain ⟨hcv, i, rfl⟩ := hCodeClo v v' hr
        have hsi : set_insert O P f xs0 v = .Ok (v :: xs0) := by simp [set_insert, hcv]
        rw [hve] at hs; dsimp only at hs
        rw [hsi] at hs
        simp only [set_with, Result.Ok.injEq, Value.SetV.injEq] at hs
        obtain ⟨_, rfl⟩ := hs
        obtain ⟨ks, hks, hki⟩ := set_insert_ints hO is i
        refine ⟨ks, ⟨fun w hw => ?_, fun k hk => ?_⟩, fun _ => ⟨e, e', hfk⟩,
          max N1 N2, fun m hm => ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨i, (hks i).2 (.inl rfl), hr⟩
          · obtain ⟨j, hj, hrj⟩ := hsr.1 w hw
            exact ⟨j, (hks j).2 (.inr hj), hrj⟩
        · rcases (hks k).1 hk with rfl | hk
          · exact ⟨v, List.mem_cons_self, hr⟩
          · obtain ⟨w, hw, hrw⟩ := hsr.2 k hk
            exact ⟨w, List.mem_cons_of_mem _ hw, hrw⟩
        · obtain ⟨b', hb'⟩ := h1 m (le_trans (le_max_left _ _) hm)
          refine ⟨b', ?_⟩
          rw [fevalA, feval_setA_of_ok hb']; dsimp only [set_elems, set_with]
          rw [h2 m (le_trans (le_max_right _ _) hm)]; dsimp only
          rw [hki]
  · have hwf1 : sizeOf s1 < sizeOf s := by rw [heqs]; simp +arith
    have hwf2 : sizeOf s2 < sizeOf s := by rw [heqs]; simp +arith
    rw [heqs] at hs
    rw [fevalA] at hs
    cases hs1 : feval_setA A noGraph O P f env s1 with
    | Stuck => simp [hs1] at hs
    | OutOfFuel => simp [hs1] at hs
    | Ok sv1 =>
      cases hs2 : feval_setA A noGraph O P f env s2 with
      | Stuck => simp [hs1, hs2] at hs
      | OutOfFuel => simp [hs1, hs2] at hs
      | Ok sv2 =>
        obtain ⟨b1, xs1, rfl, hsv1⟩ := feval_setA_eq hs1
        obtain ⟨b2, xs2, rfl, hsv2⟩ := feval_setA_eq hs2
        obtain ⟨is1, hr1, hne1, N1, h1⟩ := extSetLow_sound hO hB hL hCode s1 s1' hsLow1 hsv1
        obtain ⟨is2, hr2, hne2, N2, h2⟩ := extSetLow_sound hO hB hL hCode s2 s2' hsLow2 hsv2
        have hclo2 : ∀ v ∈ xs2, has_closure v = true := by
          intro v hv
          obtain ⟨j, _, hj⟩ := hr2.1 v hv
          exact (hCodeClo v (.IntV j) hj).1
        rw [hs1, hs2] at hs; dsimp only [set_elems] at hs
        rw [set_insert_all_closures (xs := xs1) hclo2] at hs
        simp only [set_with, Result.Ok.injEq, Value.SetV.injEq] at hs
        obtain ⟨_, rfl⟩ := hs
        obtain ⟨ks, hks, hksi⟩ := set_insert_all_ints hO is1 is2
        refine ⟨ks, ⟨fun w hw => ?_, fun k hk => ?_⟩, fun hxne => ?_,
          max N1 N2, fun m hm => ?_⟩
        · rcases List.mem_append.mp hw with hw | hw
          · obtain ⟨j, hj, hrj⟩ := hr2.1 w (List.mem_reverse.mp hw)
            exact ⟨j, (hks j).2 (.inr hj), hrj⟩
          · obtain ⟨j, hj, hrj⟩ := hr1.1 w hw
            exact ⟨j, (hks j).2 (.inl hj), hrj⟩
        · rcases (hks k).1 hk with hk | hk
          · obtain ⟨w, hw, hrw⟩ := hr1.2 k hk
            exact ⟨w, List.mem_append_right _ hw, hrw⟩
          · obtain ⟨w, hw, hrw⟩ := hr2.2 k hk
            exact ⟨w, List.mem_append_left _ (List.mem_reverse.mpr hw), hrw⟩
        · by_cases hx2 : xs2 = []
          · simp only [hx2, List.reverse_nil, List.nil_append] at hxne
            exact hne1 hxne
          · exact hne2 hx2
        · obtain ⟨b1', hb1'⟩ := h1 m (le_trans (le_max_left _ _) hm)
          obtain ⟨b2', hb2'⟩ := h2 m (le_trans (le_max_right _ _) hm)
          refine ⟨b1', ?_⟩
          rw [fevalA, feval_setA_of_ok hb1', feval_setA_of_ok hb2']; dsimp only [set_elems, set_with]
          rw [hksi]
  · have hwf1 : sizeOf s1 < sizeOf s := by rw [heqs]; simp +arith
    have hwf2 : sizeOf s2 < sizeOf s := by rw [heqs]; simp +arith
    rw [heqs] at hs
    rw [fevalA] at hs
    cases hs1 : feval_setA A noGraph O P f env s1 with
    | Stuck => simp [hs1] at hs
    | OutOfFuel => simp [hs1] at hs
    | Ok sv1 =>
      cases hs2 : feval_setA A noGraph O P f env s2 with
      | Stuck => simp [hs1, hs2] at hs
      | OutOfFuel => simp [hs1, hs2] at hs
      | Ok sv2 =>
        obtain ⟨b1, xs1, rfl, hsv1⟩ := feval_setA_eq hs1
        obtain ⟨b2, xs2, rfl, hsv2⟩ := feval_setA_eq hs2
        obtain ⟨is1, hr1, _, N1, h1⟩ := extSetLow_sound hO hB hL hCode s1 s1' hsLow1 hsv1
        obtain ⟨is2, hr2, _, N2, h2⟩ := extSetLow_sound hO hB hL hCode s2 s2' hsLow2 hsv2
        have hclo2 : ∀ v ∈ xs2, ∃ ps b e, v = .ClosureV ps b e := by
          intro v hv
          obtain ⟨j, _, hj⟩ := hr2.1 v hv
          exact (hCode v (.IntV j) hj).1
        rw [hs1, hs2] at hs; dsimp only [set_elems] at hs
        cases hsf : set_filter O P f xs1 xs2 true with
        | Stuck => simp [hsf] at hs
        | OutOfFuel => simp [hsf] at hs
        | Ok zs =>
          rw [hsf] at hs
          simp only [set_with, Result.Ok.injEq, Value.SetV.injEq] at hs
          obtain ⟨_, rfl⟩ := hs
          rcases set_filter_closures_empty hO hclo2 hsf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have his1 : is1 = [] := by
              cases is1 with
              | nil => rfl
              | cons i _ => obtain ⟨_, hv, _⟩ := hr1.2 i List.mem_cons_self; cases hv
            refine ⟨[], ⟨fun _ h => False.elim (List.not_mem_nil h),
              fun _ h => False.elim (List.not_mem_nil h)⟩,
              fun h => absurd rfl h, max N1 N2, fun m hm => ?_⟩
            obtain ⟨b1', hb1'⟩ := h1 m (le_trans (le_max_left _ _) hm)
            obtain ⟨b2', hb2'⟩ := h2 m (le_trans (le_max_right _ _) hm)
            refine ⟨b1', ?_⟩
            rw [fevalA, feval_setA_of_ok hb1', feval_setA_of_ok hb2']
            simp [his1, set_elems, set_with, set_filter]
          · have his2 : is2 = [] := by
              cases is2 with
              | nil => rfl
              | cons i _ => obtain ⟨_, hv, _⟩ := hr2.2 i List.mem_cons_self; cases hv
            refine ⟨[], ⟨fun _ h => False.elim (List.not_mem_nil h),
              fun _ h => False.elim (List.not_mem_nil h)⟩,
              fun h => absurd rfl h, max N1 N2, fun m hm => ?_⟩
            obtain ⟨b1', hb1'⟩ := h1 m (le_trans (le_max_left _ _) hm)
            obtain ⟨b2', hb2'⟩ := h2 m (le_trans (le_max_right _ _) hm)
            refine ⟨b1', ?_⟩
            rw [fevalA, feval_setA_of_ok hb1', feval_setA_of_ok hb2']
            simp [his2, set_elems, set_with, set_filter_nil_right hO]
  · have hwf1 : sizeOf s1 < sizeOf s := by rw [heqs]; simp +arith
    have hwf2 : sizeOf s2 < sizeOf s := by rw [heqs]; simp +arith
    rw [heqs] at hs
    rw [fevalA] at hs
    cases hs1 : feval_setA A noGraph O P f env s1 with
    | Stuck => simp [hs1] at hs
    | OutOfFuel => simp [hs1] at hs
    | Ok sv1 =>
      cases hs2 : feval_setA A noGraph O P f env s2 with
      | Stuck => simp [hs1, hs2] at hs
      | OutOfFuel => simp [hs1, hs2] at hs
      | Ok sv2 =>
        obtain ⟨b1, xs1, rfl, hsv1⟩ := feval_setA_eq hs1
        obtain ⟨b2, xs2, rfl, hsv2⟩ := feval_setA_eq hs2
        obtain ⟨is1, hr1, hne1, N1, h1⟩ := extSetLow_sound hO hB hL hCode s1 s1' hsLow1 hsv1
        obtain ⟨is2, hr2, _, N2, h2⟩ := extSetLow_sound hO hB hL hCode s2 s2' hsLow2 hsv2
        have hclo2 : ∀ v ∈ xs2, ∃ ps b e, v = .ClosureV ps b e := by
          intro v hv
          obtain ⟨j, _, hj⟩ := hr2.1 v hv
          exact (hCode v (.IntV j) hj).1
        rw [hs1, hs2] at hs; dsimp only [set_elems] at hs
        cases hsf : set_filter O P f xs1 xs2 false with
        | Stuck => simp [hsf] at hs
        | OutOfFuel => simp [hsf] at hs
        | Ok zs =>
          rw [hsf] at hs
          simp only [set_with, Result.Ok.injEq, Value.SetV.injEq] at hs
          obtain ⟨_, rfl⟩ := hs
          rcases set_filter_closures_empty hO hclo2 hsf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have his1 : is1 = [] := by
              cases is1 with
              | nil => rfl
              | cons i _ => obtain ⟨_, hv, _⟩ := hr1.2 i List.mem_cons_self; cases hv
            refine ⟨[], ⟨fun _ h => False.elim (List.not_mem_nil h),
              fun _ h => False.elim (List.not_mem_nil h)⟩,
              fun h => absurd rfl h, max N1 N2, fun m hm => ?_⟩
            obtain ⟨b1', hb1'⟩ := h1 m (le_trans (le_max_left _ _) hm)
            obtain ⟨b2', hb2'⟩ := h2 m (le_trans (le_max_right _ _) hm)
            refine ⟨b1', ?_⟩
            rw [fevalA, feval_setA_of_ok hb1', feval_setA_of_ok hb2']
            simp [his1, set_elems, set_with, set_filter]
          · have his2 : is2 = [] := by
              cases is2 with
              | nil => rfl
              | cons i _ => obtain ⟨_, hv, _⟩ := hr2.2 i List.mem_cons_self; cases hv
            refine ⟨is1, hr1, hne1, max N1 N2, fun m hm => ?_⟩
            obtain ⟨b1', hb1'⟩ := h1 m (le_trans (le_max_left _ _) hm)
            obtain ⟨b2', hb2'⟩ := h2 m (le_trans (le_max_right _ _) hm)
            refine ⟨b1', ?_⟩
            rw [fevalA, feval_setA_of_ok hb1', feval_setA_of_ok hb2']
            simp [his2, set_elems, set_with, set_filter_nil_right hO]
  · have hwf1 : sizeOf s1 < sizeOf s := by rw [heqs]; simp +arith
    have hwf2 : sizeOf s2 < sizeOf s := by rw [heqs]; simp +arith
    rw [heqs] at hs
    rw [fevalA] at hs
    cases hcb : feval_boolA A noGraph O P f env c with
    | Stuck => simp [hcb] at hs
    | OutOfFuel => simp [hcb] at hs
    | Ok b =>
      cases b with
      | true =>
        simp only [hcb, dite_true] at hs
        have hvc : fevalA A noGraph O P f env c = .Ok (.BoolV true) := feval_boolA_eq hcb
        obtain ⟨Nc, hNc⟩ := hB c c' hcPos (Inox.FMono.ftruth_of_bool hvc)
        obtain ⟨is, hsr, hne, N1, h1⟩ := extSetLow_sound hO hB hL hCode s1 s1' hsLow1 hs
        refine ⟨is, hsr, hne, max Nc N1, fun m hm => ?_⟩
        obtain ⟨b', hb'⟩ := h1 m (le_trans (le_max_right _ _) hm)
        refine ⟨b', ?_⟩
        have hc' : feval_bool G O Pq m env' c' = .Ok true := by
          simp [feval_boolA, hNc m (le_trans (le_max_left _ _) hm)]
        rw [fevalA, hc']
        simpa using hb'
      | false =>
        simp only [hcb, Bool.false_eq_true, dite_false] at hs
        have hvc : fevalA A noGraph O P f env c = .Ok (.BoolV false) := feval_boolA_eq hcb
        have hnc : fevalA A noGraph O P f env (.Not c) = .Ok (.BoolV true) := by
          rw [fevalA]; simp [feval_boolA, hvc]
        obtain ⟨Nc, hNc⟩ := hB (.Not c) (.Not c') hcNeg (Inox.FMono.ftruth_of_bool hnc)
        obtain ⟨is, hsr, hne, N2, h2⟩ := extSetLow_sound hO hB hL hCode s2 s2' hsLow2 hs
        refine ⟨is, hsr, hne, max Nc N2, fun m hm => ?_⟩
        obtain ⟨b', hb'⟩ := h2 m (le_trans (le_max_right _ _) hm)
        refine ⟨b', ?_⟩
        have hcf := feval_not_true_inv (hNc m (le_trans (le_max_left _ _) hm))
        have hc' : feval_bool G O Pq m env' c' = .Ok false := by
          simp [feval_boolA, hcf]
        rw [fevalA, hc']
        simpa using hb'
termination_by sizeOf s
decreasing_by all_goals assumption

theorem extMemLow_eval (hO : O.Sound) {A : Asm} {f : Int}
    {H : Expr → Expr → Bool} {Fk : Expr → Expr → LK → Bool}
    (hB : ∀ e e', H e e' = true →
      ftruthA A noGraph O P f env e = .Ok true →
        ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok (.BoolV true))
    (hLF : ∀ e e' g, Fk e e' (.code g) = true → ∀ v, fevalA A noGraph O P f env e = .Ok v →
      ∃ v', Rel (.code g) v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
    (hCode : ∀ g v v', Rel (.code g) v v' → (∃ ps b e, v = .ClosureV ps b e) ∧ ∃ i : Int, v' = .IntV i)
    (hCodeEq : ∀ g a a' v w i j, Fk a a' (.code g) = true →
      Rel (.code g) v (.IntV i) → Rel (.code g) w (.IntV j) → (O.ext_equal P v w = true ↔ i = j))
    {a s a' s' : Expr} {r : Bool} (hq : extMemLow S Γ H Fk a s a' s' = true)
    (hh : ftruthA A noGraph O P f env (.ExtElementOfSet a s) = .Ok r) :
    ∃ N, ∀ m, N ≤ m → feval G O Pq m env' (.ElementOfSet a' s') = .Ok (.BoolV r) := by
  unfold extMemLow at hq
  cases hk : fnKindOf S Γ a a' with
  | none => simp [hk] at hq
  | some k =>
    cases k with
    | code g =>
      simp only [hk, Bool.and_eq_true] at hq
      obtain ⟨hfk, hset⟩ := hq
      obtain ⟨v, base, xs, hva, hvs, hex⟩ := ftruth_extElementOfSet hh
      obtain ⟨v', hrel, N1, h1⟩ := hLF a a' g hfk v hva
      obtain ⟨_, i, rfl⟩ := hCode g v v' hrel
      obtain ⟨is, hsr, _, N2, h2⟩ := extSetLow_sound hO hB (fun e e' he => hLF e e' g he)
        (fun w w' hw => hCode g w w' hw) s s' hset hvs
      have hiff : ext_member O P xs v = true ↔ decide (i ∈ is) = true := by
        rw [ext_member_eq_true, decide_eq_true_iff]
        constructor
        · rintro ⟨w, hw, hvw⟩
          obtain ⟨j, hj, hwj⟩ := hsr.1 w hw
          have hij := (hCodeEq g a a' v w i j hfk hrel hwj).1 hvw
          exact hij ▸ hj
        · intro hi
          obtain ⟨w, hw, hwi⟩ := hsr.2 i hi
          exact ⟨w, hw, (hCodeEq g a a' v w i i hfk hrel hwi).2 rfl⟩
      have hdec : decide (i ∈ is) = r := by
        cases hr : r <;> cases hd : decide (i ∈ is) <;> simp_all
      refine ⟨max N1 N2, fun m hm => ?_⟩
      obtain ⟨base', hb'⟩ := h2 m (le_trans (le_max_right _ _) hm)
      rw [fevalA, h1 m (le_trans (le_max_left _ _) hm), feval_setA_of_ok hb']
      dsimp only [set_elems]
      rw [set_contains_ints hO is i, hdec]
    | _ => simp [hk] at hq

theorem extSubLow_eval (hO : O.Sound) {A : Asm} {f : Int}
    {H : Expr → Expr → Bool} {Fk : Expr → Expr → LK → Bool}
    (hB : ∀ e e', H e e' = true →
      ftruthA A noGraph O P f env e = .Ok true →
        ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok (.BoolV true))
    (hLF : ∀ e e' g, Fk e e' (.code g) = true → ∀ v, fevalA A noGraph O P f env e = .Ok v →
      ∃ v', Rel (.code g) v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
    (hCode : ∀ g v v', Rel (.code g) v v' → (∃ ps b e, v = .ClosureV ps b e) ∧ ∃ i : Int, v' = .IntV i)
    (hCodeEq : ∀ g a a' v w i j, Fk a a' (.code g) = true →
      Rel (.code g) v (.IntV i) → Rel (.code g) w (.IntV j) → (O.ext_equal P v w = true ↔ i = j))
    {s1 s2 s1' s2' : Expr} {r : Bool} (hq : extSubLow S Γ H Fk s1 s2 s1' s2' = true)
    (hh : ftruthA A noGraph O P f env (.ExtSubsetOf s1 s2) = .Ok r) :
    ∃ N, ∀ m, N ≤ m → feval G O Pq m env' (.SubsetOf s1' s2') = .Ok (.BoolV r) := by
  unfold extSubLow at hq
  simp only [Bool.and_eq_true] at hq
  obtain ⟨h1, h2⟩ := hq
  obtain ⟨b1, xs, b2, ys, hs1, hs2, hsub⟩ := ftruth_extSubsetOf hh
  set g := (extSetCodeOf S Γ s1 s1' <|> extSetCodeOf S Γ s2 s2').getD ""
  obtain ⟨is, hr1, hne1, N1, hN1⟩ := extSetLow_sound hO hB (fun e e' he => hLF e e' g he)
    (fun w w' hw => hCode g w w' hw) s1 s1' h1 hs1
  obtain ⟨js, hr2, _, N2, hN2⟩ := extSetLow_sound hO hB (fun e e' he => hLF e e' g he)
    (fun w w' hw => hCode g w w' hw) s2 s2' h2 hs2
  have hiff : ext_subset O P xs ys = true ↔ (is.all fun i => decide (i ∈ js)) = true := by
    rw [ext_subset_eq_true, List.all_eq_true]
    constructor
    · intro hs i hi
      obtain ⟨v, hv, hvi⟩ := hr1.2 i hi
      obtain ⟨wa, wa', hwa⟩ := hne1 (List.ne_nil_of_mem hv)
      obtain ⟨w, hw, hvw⟩ := ext_member_eq_true.mp (hs v hv)
      obtain ⟨j, hj, hwj⟩ := hr2.1 w hw
      have hij := (hCodeEq g wa wa' v w i j hwa hvi hwj).1 hvw
      exact decide_eq_true (hij ▸ hj)
    · intro hall v hv
      obtain ⟨wa, wa', hwa⟩ := hne1 (List.ne_nil_of_mem hv)
      obtain ⟨i, hi, hvi⟩ := hr1.1 v hv
      have hij : i ∈ js := decide_eq_true_iff.mp (hall i hi)
      obtain ⟨w, hw, hwi⟩ := hr2.2 i hij
      exact ext_member_eq_true.mpr ⟨w, hw, (hCodeEq g wa wa' v w i i hwa hvi hwi).2 rfl⟩
  have hall : (is.all fun i => decide (i ∈ js)) = r := by
    cases hr : r <;> cases hd : (is.all fun i => decide (i ∈ js)) <;> simp_all
  refine ⟨max N1 N2, fun m hm => ?_⟩
  obtain ⟨b1', hb1'⟩ := hN1 m (le_trans (le_max_left _ _) hm)
  obtain ⟨b2', hb2'⟩ := hN2 m (le_trans (le_max_right _ _) hm)
  rw [fevalA, feval_setA_of_ok hb1', feval_setA_of_ok hb2']
  dsimp only [set_elems]
  rw [subset_ints hO is js, hall]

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
  (hO : O.Sound)
  (hCode : ∀ g v v', Rel (.code g) v v' → (∃ ps b e, v = .ClosureV ps b e) ∧ ∃ i : Int, v' = .IntV i)
  (hCodeEq : ∀ g a a' v w i j, (FkP a a' (.code g) = true ∨ FkN a a' (.code g) = true) →
    Rel (.code g) v (.IntV i) → Rel (.code g) w (.IntV j) → (O.ext_equal P v w = true ↔ i = j))
include hL hB hEqP hEqN hBl hHF hO hCode hCodeEq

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
                  simp only [List.dropLast_cons_cons, plowNs, Bool.and_eq_true] at hN0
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
                  simp only [List.dropLast_cons_cons, plowPs, Bool.and_eq_true] at hP0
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
        ⟨ps, ps', rfl, hp', hP0, hN0, hsh⟩ | ⟨a, s, a', s', rfl, rfl, hq⟩ |
        ⟨s1, s2, s1', s2', rfl, rfl, hq⟩ | hq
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
      · -- an extensional membership that holds
        obtain ⟨N, hN⟩ := extMemLow_eval hO hB (fun e e' g h => hL e e' (.code g) (.inl h)) hCode
          (fun g a a' v w i j h => hCodeEq g a a' v w i j (.inl h)) hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
      · -- an extensional inclusion that holds
        obtain ⟨N, hN⟩ := extSubLow_eval hO hB (fun e e' g h => hL e e' (.code g) (.inl h)) hCode
          (fun g a a' v w i j h => hCodeEq g a a' v w i j (.inl h)) hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
      · -- a Boolean expression
        obtain ⟨N, hN⟩ := hB _ _ hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
    have hN : ∀ p p', plowN S Γ H HF Bl FkP FkN (n + 1) p p' = true →
        ftruthA A noGraph O P f env p = .Ok false →
        ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m p' := by
      intro p p' h hh
      rcases plowN_succ h with ⟨a, b, a', b', rfl, rfl, hq⟩ | ⟨a, a', rfl, rfl, hq⟩ |
        ⟨ps, ps', rfl, rfl, hq⟩ | ⟨l, r, l', r', rfl, rfl, hl, hr⟩ |
        ⟨l, r, l', r', rfl, rfl, hsl, hsr, hl, hr⟩ | ⟨ps, ps', rfl, hp', hq⟩ |
        ⟨a, s, a', s', rfl, rfl, hq⟩ | ⟨s1, s2, s1', s2', rfl, rfl, hq⟩ | hq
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
      · -- an extensional membership that doesn't hold
        obtain ⟨N, hN⟩ := extMemLow_eval hO hB (fun e e' g h => hL e e' (.code g) (.inr h)) hCode
          (fun g a a' v w i j h => hCodeEq g a a' v w i j (.inr h)) hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
      · -- an extensional inclusion that doesn't hold
        obtain ⟨N, hN⟩ := extSubLow_eval hO hB (fun e e' g h => hL e e' (.code g) (.inr h)) hCode
          (fun g a a' v w i j h => hCodeEq g a a' v w i j (.inr h)) hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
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
