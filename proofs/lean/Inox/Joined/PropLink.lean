/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Truth
public import Inox.Lowered.Check
public import Inox.Lowered.Lower
public import Inox.Bridge.Props
public import Inox.PropRead
public import Inox.FnEq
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

variable {Gs : Graph}
open Inox.PropRead (isPropE)

set_option linter.unusedSectionVars false

/-- The kinds of function values. -/
def fnKind : LK → Bool
  | .fn _ _ => true
  | .code _ => true
  | _ => false

/-- The kind of function values that `a` is lowered to as `a'`: that of the variable `a`, or of
the closures of the lambda `a` that the query names by the constant `a'`, or of the codes of
its closures, or the one at which `lower` lowers another expression. -/
def fnKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Expr → Option LK
  | .Variable x, _ => (Γ x).map Prod.snd
  | .Lambda _ _, .FunctionInvocation c _ _ | .Lambda _ _, .Variable c => (S.lams c).map (·.2.2)
  | e, _ => (lower S (fun _ _ => none) 1000 Γ e).map Prod.snd

/-- Kinds of function values whose integers can be compared: closures of distinct functions, or
codes of the same dispatcher. -/
def extCompat : LK → LK → Bool
  | .fn _ _, .fn _ _ => true
  | k, k' => LK.eqB k k'

/-- The kind of the elements of a set expression that is lowered from `s` to `s'`: that of its first
element of a kind that `fnKindOf` tells, or that of the elements of the kind of a set that is no
construction, such as a variable. -/
def extElKind (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Expr → Option LK
  | .FiniteSet (e :: _) _, .FiniteSet (e' :: _) _ => fnKindOf S Γ e e'
  | .SetAdd (.FiniteSet [] _) e, .FiniteSet [e'] _ => fnKindOf S Γ e e'
  | .FiniteSet [e] _, .SetAdd (.FiniteSet [] _) e' => fnKindOf S Γ e e'
  | .SetAdd s e, .SetAdd s' e' => fnKindOf S Γ e e' <|> extElKind S Γ s s'
  | .SetUnion s1 s2, .SetUnion s1' s2' | .SetIntersection s1 s2, .SetIntersection s1' s2'
  | .SetDifference s1 s2, .SetDifference s1' s2' | .IfExpr _ s1 s2, .IfExpr _ s1' s2' =>
    extElKind S Γ s1 s1' <|> extElKind S Γ s2 s2'
  | s, s' => match fnKindOf S Γ s s' with
    | some (.mset _ e) => some e
    | _ => none

/-- The kinds at which the operands of an extensional equality that is lowered to one of `a'` and `b'`
may be lowered: those that `fnKindOf` tells of either, and sets of the kinds that `extElKind` tells of
the elements of either. -/
def extKinds (S : LSig) (Γ : Id → Option (Expr × LK)) (a b a' b' : Expr) : List LK :=
  ((fnKindOf S Γ a a').toList ++ (fnKindOf S Γ b b').toList) ++
    ((extElKind S Γ a a').toList ++ (extElKind S Γ b b').toList).map (LK.mset none)

/-- Whether the extensional equality of `a` and `b` is lowered to the equality of `a'` and `b'`:
both are lowered at one of the kinds that either tells. -/
def extLow (S : LSig) (Γ : Id → Option (Expr × LK)) (Fk : Expr → Expr → LK → Bool) (a b a' b' : Expr) :
    Bool :=
  (extKinds S Γ a b a' b').any fun k => Fk a a' k && Fk b b' k

/-- Whether the extensional equality of `a` and `b`, where it doesn't hold, is lowered to the
equality of `a'` and `b'`: both at one of the kinds that either tells, whose values can be compared,
or each at a kind of function values of its own. Function values of distinct kinds call distinct
functions, so their integers differ. -/
def extLowN (S : LSig) (Γ : Id → Option (Expr × LK)) (Fk : Expr → Expr → LK → Bool) (a b a' b' : Expr) :
    Bool :=
  (extKinds S Γ a b a' b').any (fun k => Fk a a' k && Fk b b' k && extCompat k k) ||
  match fnKindOf S Γ a a', fnKindOf S Γ b b' with
  | some k, some k' =>
    Fk a a' k && Fk b b' k' && extCompat k k'
  | _, _ => false

/-- Whether the extensional membership of `a` in `s` is lowered to that of `a'` in `s'`: at the kind
`k` of `a`, or of the elements of `s`, `a` is lowered to `a'`, and `s` to `s'` as a set of elements of
this kind. -/
def extMemLow (S : LSig) (Γ : Id → Option (Expr × LK)) (Fk : Expr → Expr → LK → Bool)
    (a s a' s' : Expr) : Bool :=
  let at_ (k : LK) := Fk a a' k && Fk s s' (.mset none k)
  (fnKindOf S Γ a a').any at_ || (extElKind S Γ s s').any at_

/-- Whether the extensional inclusion of `s1` in `s2` is lowered to that of `s1'` in `s2'`: both are
lowered as sets of elements of the kind of those of `s1`, or of `s2`. -/
def extSubLow (S : LSig) (Γ : Id → Option (Expr × LK)) (Fk : Expr → Expr → LK → Bool)
    (s1 s2 s1' s2' : Expr) : Bool :=
  let at_ (k : LK) := Fk s1 s1' (.mset none k) && Fk s2 s2' (.mset none k)
  (extElKind S Γ s1 s1').any at_ || (extElKind S Γ s2 s2').any at_

/-- The expressions of the query that a proposition is lowered to whose values follow from the
reading `QH` where they have no equality of function values: negations, conjunctions where they
are positive, implications where they are negative, whose premises hold, and the other
expressions. -/
def evalShape : Bool → Expr → Bool
  | pos, .Not a => evalShape (!pos) a
  | false, .And es => es.attach.all fun ⟨e, _⟩ => evalShape false e && evalShape true e
  | pos, .And es => pos && es.attach.all fun ⟨e, _⟩ => evalShape pos e
  | false, .Or es => es.attach.all fun ⟨e, _⟩ => evalShape false e
  | pos, .Implies (.BooleanLiteral true) b => evalShape pos b
  | false, .Implies _ b => evalShape false b
  | true, .Implies _ _ => false
  | _, _ => true

/-- The contexts in which `plowP` reads propositions: the lowering of the variables in scope (`Γ`),
the context under a binding of a variable to a value (`ext`), if there is one, and the expressions
of the query that are of the type of the Booleans (`bq`). -/
structure PCtx (C : Type) where
  Γ : C → Id → Option (Expr × LK)
  ext : C → Id → Expr → Option C
  bq : Expr → Bool := Inox.Bridge.boolQ

/-- The contexts that are the lowerings of the variables, with no binding. -/
def PCtx.plain : PCtx (Id → Option (Expr × LK)) := { Γ := id, ext := fun _ _ _ => none }

/-- A condition of the query that holds: `true`, or one that `Gd` says holds. -/
def gdT (Gd : Expr → Bool) : Expr → Bool
  | .BooleanLiteral true => true
  | g' => Gd g'

/-- Whether the proposition `e`, under an assumption, a binding or a conditional, or an
equivalence, is lowered to `e'`, which holds where `e` holds (`pos`) or doesn't hold where `e`
doesn't (`!pos`), given what `recP` and `recN` say of its parts in the context `γ` (`plowP` and `plowN` with less
fuel):
- an assumption of the query whose condition holds (`Gd`), or is what the condition of an
  assumption of the input is lowered to (`H`), over what the proposition is lowered to;
- the same of an assumption of a proposition of the query (`PropAssume`), whose condition holds
  where the assumption of `true` under it does;
- an implication of the query whose premise holds (`gdT`), to what the proposition is lowered
  to;
- the body of an assumption of the input, of a Boolean (`Assume`) or of a proposition
  (`PropAssume`), or of a binding whose variable it doesn't read, or in the context `ext` gives
  where the variable is bound to the value (`PCtx.ext`);
- a conditional of the input, on a Boolean (`IfExpr`) or on a proposition (`PropIf`), as a
  conditional of the query whose condition and branches are lowered from its own;
- an equivalence of propositions, as an equality of the Booleans that they are lowered to.

Where the query evaluates these forms, `evalShape` of their parts says that their values follow
from what they are lowered from. -/
def wrapLow {C : Type} (bq : Expr → Bool) (H : Expr → Expr → Bool) (Gd : Expr → Bool)
    (recP recN : C → Expr → Expr → Bool) (ext : Id → Expr → Option C) (γ : C)
    (pos : Bool) (e e' : Expr) : Bool :=
  let rec' := if pos then recP else recN
  (match e' with
    | .Assume g' b' => evalShape pos b' && (Gd g' && rec' γ e b' ||
        match e with
        | .Assume q b => H q g' && rec' γ b b'
        | _ => false)
    | .Implies g' b' => evalShape pos b' && gdT Gd g' && rec' γ e b'
    | .PropAssume g' b' => evalShape pos b' &&
        (Gd (.PropAssume g' (.BooleanLiteral true)) && rec' γ e b' ||
          match e with
          | .PropAssume q b => H q (.PropAssume g' (.BooleanLiteral true)) && rec' γ b b'
          | _ => false)
    | _ => false) ||
  match e with
  | .Assume _ b | .PropAssume _ b => rec' γ b e'
  | .Let x v b => !occurs_free x b && rec' γ b e' || match ext x v with
    | some γ' => rec' γ' b e'
    | none => false
  | .IfExpr c a b | .PropIf c a b => match e' with
    | .IfExpr c' a' b' => recP γ c c' && recN γ c c' && rec' γ a a' && rec' γ b b' &&
        evalShape true c' && evalShape false c' && evalShape pos a' && evalShape pos b'
    | _ => false
  | .PropEquals a b => match e' with
    | .Equals a' b' => bq a' && recP γ a a' && recN γ a a' && recP γ b b' && recN γ b b' &&
        evalShape true a' && evalShape false a' && evalShape true b' && evalShape false b'
    | _ => false
  | _ => false

mutual
/-- Whether the proposition `p` is lowered to `p'`, which holds where `p` holds. -/
def plowP {C : Type} (S : LSig) (X : PCtx C) (H HF : C → Expr → Expr → Bool) (Bl Gd : Expr → Bool)
    (FkP FkN : C → Expr → Expr → LK → Bool) : Nat → C → Expr → Expr → Bool
  | 0, _, _, _ => false
  | _n + 1, γ, .ExtEquals a b, .Equals a' b' => extLow S (X.Γ γ) (FkP γ) a b a' b'
  -- a negation, or what `H` says of it where it isn't lowered as a proposition (the negation of a
  -- quantifier that a variable of the query witnesses)
  | n + 1, γ, .PropNot p, .Not p' => plowN S X H HF Bl Gd FkP FkN n γ p p' || H γ (.PropNot p) (.Not p') ||
    -- the negation of an expression whose values are Booleans (`Bl`), as its Boolean negation
    Bl p && H γ (.Not p) (.Not p')
  | n + 1, γ, .PropAnd ps, .And ps' => plowPs S X H HF Bl Gd FkP FkN n γ ps ps'
  | n + 1, γ, .PropImplies l r, .Implies l' r' =>
    plowN S X H HF Bl Gd FkP FkN n γ l l' && plowP S X H HF Bl Gd FkP FkN n γ r r' ||
      match l', r' with
      | .BooleanLiteral true, .Or ps' =>
        plowPs S X H HF Bl Gd FkP FkN n γ [.PropNot l, r] ps' &&
          plowNs S X H HF Bl Gd FkP FkN n γ [.PropNot l] ps'.dropLast &&
          ps'.all (fun e => evalShape true e && evalShape false e)
      | _, _ => false
  -- an implication that holds, as the disjunction of the negation of its premise and of its
  -- conclusion
  | n + 1, γ, .PropImplies l r, .Or ps' =>
    plowPs S X H HF Bl Gd FkP FkN n γ [.PropNot l, r] ps' &&
      plowNs S X H HF Bl Gd FkP FkN n γ [.PropNot l] ps'.dropLast &&
      ps'.all (fun e => evalShape true e && evalShape false e) || H γ (.PropImplies l r) (.Or ps')
  -- the negation of an implication, as the conjunction of its premise and of the negation of its
  -- conclusion, a proposition or an equality
  | n + 1, γ, .PropNot (.PropImplies l r), .And [l', r'] =>
    plowP S X H HF Bl Gd FkP FkN n γ l l' &&
      (plowP S X H HF Bl Gd FkP FkN n γ (.PropNot r) r' || (r matches .Equals _ _) && H γ (.Not r) r')
  -- a disjunction that holds: an operand holds, after operands that don't
  | n + 1, γ, .PropOr ps, .Or ps' =>
    plowPs S X H HF Bl Gd FkP FkN n γ ps ps' && plowNs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast &&
      ps'.all (fun e => evalShape true e && evalShape false e) || H γ (.PropOr ps) (.Or ps')
  | n + 1, γ, .PropOr ps, .Implies (.BooleanLiteral true) (.Or ps') =>
    plowPs S X H HF Bl Gd FkP FkN n γ ps ps' && plowNs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast &&
      ps'.all (fun e => evalShape true e && evalShape false e) ||
      H γ (.PropOr ps) (.Implies (.BooleanLiteral true) (.Or ps'))
  | _ + 1, γ, .ExtElementOfSet a s, .ElementOfSet a' s' => extMemLow S (X.Γ γ) (FkP γ) a s a' s'
  | _ + 1, γ, .ExtSubsetOf s1 s2, .SubsetOf s1' s2' => extSubLow S (X.Γ γ) (FkP γ) s1 s2 s1' s2'
  -- `true`, which holds whatever the proposition: the query weakens it, such as a quantifier
  -- that the solver drops
  | n + 1, γ, e, e' => (e' matches .BooleanLiteral true) || H γ e e' ||
    wrapLow X.bq (H γ) Gd (plowP S X H HF Bl Gd FkP FkN n) (plowN S X H HF Bl Gd FkP FkN n) (X.ext γ) γ true e e' ||
    -- the negation of an expression whose values are Booleans (`Bl`), as what its Boolean
    -- negation is lowered to
    match e with
    | .PropNot p => Bl p && H γ (.Not p) e'
    | _ => false
/-- `plowP` of each proposition. -/
def plowPs {C : Type} (S : LSig) (X : PCtx C) (H HF : C → Expr → Expr → Bool) (Bl Gd : Expr → Bool)
    (FkP FkN : C → Expr → Expr → LK → Bool) : Nat → C → List Expr → List Expr → Bool
  | n, γ, p :: ps, p' :: ps' => plowP S X H HF Bl Gd FkP FkN n γ p p' && plowPs S X H HF Bl Gd FkP FkN n γ ps ps'
  | _, _, [], [] => true
  | _, _, _, _ => false
/-- Whether the proposition `p` is lowered to `p'`, which doesn't hold where `p` doesn't. -/
def plowN {C : Type} (S : LSig) (X : PCtx C) (H HF : C → Expr → Expr → Bool) (Bl Gd : Expr → Bool)
    (FkP FkN : C → Expr → Expr → LK → Bool) : Nat → C → Expr → Expr → Bool
  | 0, _, _, _ => false
  | _n + 1, γ, .ExtEquals a b, .Equals a' b' => extLowN S (X.Γ γ) (FkN γ) a b a' b'
  | n + 1, γ, .PropNot p, .Not p' => plowP S X H HF Bl Gd FkP FkN n γ p p'
  -- a conjunction that doesn't hold: an operand doesn't, after operands that do, where its value
  -- is read
  | n + 1, γ, .PropAnd ps, .And ps' => plowNs S X H HF Bl Gd FkP FkN n γ ps ps' &&
    (!evalShape false (.And ps') || plowPs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast)
  -- an implication that doesn't hold, as a disjunction of the negation of its premise and of its
  -- conclusion, neither of which holds
  | n + 1, γ, .PropImplies l r, .Implies (.BooleanLiteral true) (.Or [l', r']) =>
    plowN S X H HF Bl Gd FkP FkN n γ (.PropNot l) l' && plowN S X H HF Bl Gd FkP FkN n γ r r'
  | n + 1, γ, .PropImplies l r, .Or [l', r'] =>
    evalShape false l' && evalShape false r' &&
      plowN S X H HF Bl Gd FkP FkN n γ (.PropNot l) l' && plowN S X H HF Bl Gd FkP FkN n γ r r'
  -- a disjunction that doesn't hold, none of whose operands holds
  | n + 1, γ, .PropOr ps, .Or ps' => plowNs S X H HF Bl Gd FkP FkN n γ ps ps'
  | n + 1, γ, .PropOr ps, .Implies (.BooleanLiteral true) (.Or ps') => plowNs S X H HF Bl Gd FkP FkN n γ ps ps'
  | _ + 1, γ, .ExtElementOfSet a s, .ElementOfSet a' s' => extMemLow S (X.Γ γ) (FkN γ) a s a' s'
  | _ + 1, γ, .ExtSubsetOf s1 s2, .SubsetOf s1' s2' => extSubLow S (X.Γ γ) (FkN γ) s1 s2 s1' s2'
  | n + 1, γ, e, e' => HF γ e e' ||
    wrapLow X.bq (H γ) Gd (plowP S X H HF Bl Gd FkP FkN n) (plowN S X H HF Bl Gd FkP FkN n) (X.ext γ) γ false e e' ||
    match e with
    | .PropNot p => Bl p && HF γ (.Not p) e'
    | _ => false
/-- `plowN` of each proposition. -/
def plowNs {C : Type} (S : LSig) (X : PCtx C) (H HF : C → Expr → Expr → Bool) (Bl Gd : Expr → Bool)
    (FkP FkN : C → Expr → Expr → LK → Bool) : Nat → C → List Expr → List Expr → Bool
  | n, γ, p :: ps, p' :: ps' => plowN S X H HF Bl Gd FkP FkN n γ p p' && plowNs S X H HF Bl Gd FkP FkN n γ ps ps'
  | _, _, [], [] => true
  | _, _, _, _ => false
end



/-- The cases of `plowP` at positive fuel. -/
theorem plowP_succ {S : LSig} {C : Type} {X : PCtx C} {γ : C} {H HF : C → Expr → Expr → Bool} {Bl Gd : Expr → Bool}
    {FkP FkN : C → Expr → Expr → LK → Bool} {n : Nat}
    {p p' : Expr} (h : plowP S X H HF Bl Gd FkP FkN (n + 1) γ p p' = true) :
    (∃ a b a' b', p = .ExtEquals a b ∧ p' = .Equals a' b' ∧ extLow S (X.Γ γ) (FkP γ) a b a' b' = true) ∨
    (∃ a a', p = .PropNot a ∧ p' = .Not a' ∧ plowN S X H HF Bl Gd FkP FkN n γ a a' = true) ∨
    (∃ ps ps', p = .PropAnd ps ∧ p' = .And ps' ∧ plowPs S X H HF Bl Gd FkP FkN n γ ps ps' = true) ∨
    (∃ l r l' r', p = .PropImplies l r ∧ p' = .Implies l' r' ∧ plowN S X H HF Bl Gd FkP FkN n γ l l' = true ∧
      plowP S X H HF Bl Gd FkP FkN n γ r r' = true) ∨
    (∃ l r l' r', p = .PropNot (.PropImplies l r) ∧ p' = .And [l', r'] ∧
      plowP S X H HF Bl Gd FkP FkN n γ l l' = true ∧
      (plowP S X H HF Bl Gd FkP FkN n γ (.PropNot r) r' = true ∨
        (∃ a b, r = .Equals a b) ∧ H γ (.Not r) r' = true)) ∨
    (∃ a, p = .PropNot a ∧ Bl a = true ∧ H γ (.Not a) p' = true) ∨
    (∃ ps ps', (p = .PropOr ps ∨ ∃ l r, p = .PropImplies l r ∧ ps = [.PropNot l, r]) ∧ (p' = .Or ps' ∨ p' = .Implies (.BooleanLiteral true) (.Or ps')) ∧
      plowPs S X H HF Bl Gd FkP FkN n γ ps ps' = true ∧
      plowNs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast = true ∧
      ∀ e ∈ ps', evalShape true e = true ∧ evalShape false e = true) ∨
    (∃ a s a' s', p = .ExtElementOfSet a s ∧ p' = .ElementOfSet a' s' ∧ extMemLow S (X.Γ γ) (FkP γ) a s a' s' = true) ∨
    (∃ s1 s2 s1' s2', p = .ExtSubsetOf s1 s2 ∧ p' = .SubsetOf s1' s2' ∧ extSubLow S (X.Γ γ) (FkP γ) s1 s2 s1' s2' = true) ∨
    p' = .BooleanLiteral true ∨ H γ p p' = true ∨
    wrapLow X.bq (H γ) Gd (plowP S X H HF Bl Gd FkP FkN n) (plowN S X H HF Bl Gd FkP FkN n) (X.ext γ) γ
      true p p' = true := by
  unfold plowP at h
  split at h
  all_goals (try (obtain rfl : _ = _ := Nat.succ.inj ‹n + 1 = Nat.succ _›))
  · cases h
  · exact .inl ⟨_, _, _, _, rfl, rfl, h⟩
  · next a a' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨hb, h⟩
    · exact .inr (.inl ⟨_, _, rfl, rfl, h⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, hb, h⟩)))))
  · exact .inr (.inr (.inl ⟨_, _, rfl, rfl, h⟩))
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · simp only [Bool.and_eq_true] at h
      exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h.1, h.2⟩)))
    · split at h
      · simp only [Bool.and_eq_true, List.all_eq_true] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨_, _, .inr ⟨_, _, rfl, rfl⟩, .inr rfl, h1, h2, h3⟩))))))
      · cases h
  · simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨_, _, .inr ⟨_, _, rfl, rfl⟩, .inl rfl, h1, h2, h3⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    refine .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, hl, ?_⟩))))
    rcases hr with hr | ⟨hm, hr⟩
    · exact .inl hr
    · refine .inr ⟨?_, hr⟩
      split at hm <;> simp_all
  · simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, .inl rfl, .inl rfl, h1, h2, h3⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  · simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, .inl rfl, .inr rfl, h1, h2, h3⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h⟩))))))))
  · simp only [Bool.or_eq_true] at h
    rcases h with ((hl | h) | h) | h
    · split at hl
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
      · cases hl
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, h.1, h.2⟩)))))
      · cases h

/-- The cases of `plowN` at positive fuel. -/
theorem plowN_succ {S : LSig} {C : Type} {X : PCtx C} {γ : C} {H HF : C → Expr → Expr → Bool} {Bl Gd : Expr → Bool}
    {FkP FkN : C → Expr → Expr → LK → Bool} {n : Nat}
    {p p' : Expr} (h : plowN S X H HF Bl Gd FkP FkN (n + 1) γ p p' = true) :
    (∃ a b a' b', p = .ExtEquals a b ∧ p' = .Equals a' b' ∧ extLowN S (X.Γ γ) (FkN γ) a b a' b' = true) ∨
    (∃ a a', p = .PropNot a ∧ p' = .Not a' ∧ plowP S X H HF Bl Gd FkP FkN n γ a a' = true) ∨
    (∃ ps ps', p = .PropAnd ps ∧ p' = .And ps' ∧ plowNs S X H HF Bl Gd FkP FkN n γ ps ps' = true ∧
      (evalShape false (.And ps') = true →
        plowPs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast = true)) ∨
    (∃ l r l' r', p = .PropImplies l r ∧ p' = .Implies (.BooleanLiteral true) (.Or [l', r']) ∧
      plowN S X H HF Bl Gd FkP FkN n γ (.PropNot l) l' = true ∧ plowN S X H HF Bl Gd FkP FkN n γ r r' = true) ∨
    (∃ l r l' r', p = .PropImplies l r ∧ p' = .Or [l', r'] ∧ evalShape false l' = true ∧
      evalShape false r' = true ∧
      plowN S X H HF Bl Gd FkP FkN n γ (.PropNot l) l' = true ∧ plowN S X H HF Bl Gd FkP FkN n γ r r' = true) ∨
    (∃ ps ps', p = .PropOr ps ∧ (p' = .Or ps' ∨ p' = .Implies (.BooleanLiteral true) (.Or ps')) ∧
      plowNs S X H HF Bl Gd FkP FkN n γ ps ps' = true) ∨
    (∃ a s a' s', p = .ExtElementOfSet a s ∧ p' = .ElementOfSet a' s' ∧ extMemLow S (X.Γ γ) (FkN γ) a s a' s' = true) ∨
    (∃ s1 s2 s1' s2', p = .ExtSubsetOf s1 s2 ∧ p' = .SubsetOf s1' s2' ∧ extSubLow S (X.Γ γ) (FkN γ) s1 s2 s1' s2' = true) ∨
    HF γ p p' = true ∨
    (∃ a, p = .PropNot a ∧ Bl a = true ∧ HF γ (.Not a) p' = true) ∨
    wrapLow X.bq (H γ) Gd (plowP S X H HF Bl Gd FkP FkN n) (plowN S X H HF Bl Gd FkP FkN n) (X.ext γ) γ
      false p p' = true := by
  unfold plowN at h
  split at h
  case h_11 =>
    obtain rfl : _ = _ := Nat.succ.inj ‹n + 1 = Nat.succ _›
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, h⟩)))))))))
      · cases h
  all_goals simp_all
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

theorem evalShape_implies {l r : Expr} (h : evalShape true (.Implies l r) = true) :
    l = .BooleanLiteral true ∧ evalShape true r = true := by
  cases l <;> try simp [evalShape] at h
  case BooleanLiteral b => cases b <;> simp_all [evalShape]

theorem evalShape_impliesN {l r : Expr} (h : evalShape false (.Implies l r) = true) :
    evalShape false r = true := by
  unfold evalShape at h
  split at h <;> simp_all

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

/-- An implication whose premise holds evaluates as its conclusion. -/
theorem feval_implies_ok {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {g b : Expr} {c : Bool} (hg : feval G O P fuel env g = .Ok (.BoolV true))
    (h : feval G O P fuel env b = .Ok (.BoolV c)) :
    feval G O P fuel env (.Implies g b) = .Ok (.BoolV c) := by
  rw [fevalA]
  simp only [feval_boolA, h, hg]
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

/-- An implication that holds: the negation of its premise holds, or its conclusion after it. -/
theorem ftruth_implies_any {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int}
    {env : Env} {l r : Expr} (h : ftruthA A G O P f env (.PropImplies l r) = .Ok true) :
    ftruth_anyA A G O P f env [.PropNot l, r] = .Ok true := by
  rw [ftruthA] at h
  split at h
  · next b hb =>
    rw [ftruth_anyA, ftruthA, hb]
    cases b
    · simp
    · simp only [dite_true] at h
      rw [ftruth_anyA, h]
      simp
  · cases h
  · cases h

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

/-- Integers have no closures. -/
theorem without_functions_ints (is : List Int) :
    without_functions (is.map Value.IntV) = is.map Value.IntV :=
  without_functions_eq fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; simp [contains_function]

/-- Inserting an integer into a list of integers produces a list with the union of elements. -/
theorem set_insert_ints {O : Oracle} (hO : O.Sound) (is : List Int) (i : Int) :
    ∃ ks : List Int, (∀ k, k ∈ ks ↔ k = i ∨ k ∈ is) ∧
      ∀ Q m, set_insert O Q m (is.map Value.IntV) (.IntV i) = .Ok (ks.map Value.IntV) := by
  by_cases hi : i ∈ is
  · refine ⟨is, fun k => ⟨.inr, fun hk => hk.elim (fun h => h ▸ hi) id⟩, fun Q m => ?_⟩
    simp only [set_insert, contains_function, reduceCtorEq, dite_false, without_functions_ints,
      set_contains_ints hO is i, hi,
      decide_true, dite_true]
  · refine ⟨i :: is, fun _ => List.mem_cons, fun Q m => ?_⟩
    simp only [set_insert, contains_function, dite_false, without_functions_ints,
      set_contains_ints hO is i, hi,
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
  {S : LSig} {Γ : Id → Option (Expr × LK)} {Bl Gd : Expr → Bool}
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
    (h : ftruthA A Gs O P f env (.ExtEquals a b) = .Ok r) :
    ∃ x y, fevalA A Gs O P f env a = .Ok x ∧ fevalA A Gs O P f env b = .Ok y ∧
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
    (h : ftruthA A Gs O P f env (.ExtElementOfSet a s) = .Ok r) :
    ∃ v base xs, fevalA A Gs O P f env a = .Ok v ∧
      fevalA A Gs O P f env s = .Ok (.SetV base xs) ∧ ext_member O P xs v = r := by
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
    (h : ftruthA A Gs O P f env (.ExtSubsetOf s1 s2) = .Ok r) :
    ∃ b1 xs b2 ys, fevalA A Gs O P f env s1 = .Ok (.SetV b1 xs) ∧
      fevalA A Gs O P f env s2 = .Ok (.SetV b2 ys) ∧ ext_subset O P xs ys = r := by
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

theorem feval_setA_of_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {base : Ty} {xs : List Value}
    (h : fevalA A G O P fuel env e = .Ok (.SetV base xs)) :
    feval_setA A G O P fuel env e = .Ok (.SetV base xs) := by
  rw [feval_setA, h]

theorem extMemLow_eval {A : Asm} {f : Int} {Fk : Expr → Expr → LK → Bool}
    (hL : ∀ e e' k, Fk e e' k = true → ∀ v, fevalA A Gs O P f env e = .Ok v →
      ∃ v', Rel k v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
    (hMem : ∀ k a a' v v' A xs s' m, Fk a a' k = true → Rel k v v' →
      Rel (.mset none k) (.SetV A xs) s' → ∃ A' xs', s' = .SetV A' xs' ∧
        O.set_contains Pq m xs' v' = .Ok (ext_member O P xs v))
    {a s a' s' : Expr} {r : Bool} (hq : extMemLow S Γ Fk a s a' s' = true)
    (hh : ftruthA A Gs O P f env (.ExtElementOfSet a s) = .Ok r) :
    ∃ N, ∀ m, N ≤ m → feval G O Pq m env' (.ElementOfSet a' s') = .Ok (.BoolV r) := by
  obtain ⟨k, hk, hs⟩ : ∃ k, Fk a a' k = true ∧ Fk s s' (.mset none k) = true := by
    simp only [extMemLow, Bool.or_eq_true, Option.any_eq_true, Bool.and_eq_true] at hq
    rcases hq with ⟨k, -, h⟩ | ⟨k, -, h⟩ <;> exact ⟨k, h⟩
  obtain ⟨v, base, xs, hva, hvs, hex⟩ := ftruth_extElementOfSet hh
  obtain ⟨v', rv, N1, h1⟩ := hL _ _ _ hk _ hva
  obtain ⟨w', rs, N2, h2⟩ := hL _ _ _ hs _ hvs
  refine ⟨max N1 N2, fun m hm => ?_⟩
  obtain ⟨A', xs', rfl, hc⟩ := hMem _ _ _ _ _ _ _ _ m hk rv rs
  rw [fevalA, h1 m (le_trans (le_max_left _ _) hm),
    feval_setA_of_ok (h2 m (le_trans (le_max_right _ _) hm))]
  dsimp only [set_elems]
  rw [hc, hex]

theorem extSubLow_eval {A : Asm} {f : Int} {Fk : Expr → Expr → LK → Bool}
    (hL : ∀ e e' k, Fk e e' k = true → ∀ v, fevalA A Gs O P f env e = .Ok v →
      ∃ v', Rel k v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
    (hSub : ∀ k a a' A xs s' B ys t' m, Fk a a' (.mset none k) = true →
      Rel (.mset none k) (.SetV A xs) s' → Rel (.mset none k) (.SetV B ys) t' →
      ∃ A' xs' B' ys', s' = .SetV A' xs' ∧ t' = .SetV B' ys' ∧
        O.subset Pq m xs' ys' = .Ok (ext_subset O P xs ys))
    {s1 s2 s1' s2' : Expr} {r : Bool} (hq : extSubLow S Γ Fk s1 s2 s1' s2' = true)
    (hh : ftruthA A Gs O P f env (.ExtSubsetOf s1 s2) = .Ok r) :
    ∃ N, ∀ m, N ≤ m → feval G O Pq m env' (.SubsetOf s1' s2') = .Ok (.BoolV r) := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k, Fk s1 s1' (.mset none k) = true ∧ Fk s2 s2' (.mset none k) = true := by
    simp only [extSubLow, Bool.or_eq_true, Option.any_eq_true, Bool.and_eq_true] at hq
    rcases hq with ⟨k, -, h⟩ | ⟨k, -, h⟩ <;> exact ⟨k, h⟩
  obtain ⟨b1, xs, b2, ys, hs1, hs2, hsub⟩ := ftruth_extSubsetOf hh
  obtain ⟨v', r1, N1, h1⟩ := hL _ _ _ hk1 _ hs1
  obtain ⟨w', r2, N2, h2⟩ := hL _ _ _ hk2 _ hs2
  refine ⟨max N1 N2, fun m hm => ?_⟩
  obtain ⟨A', xs', B', ys', rfl, rfl, hc⟩ := hSub _ _ _ _ _ _ _ _ _ m hk1 r1 r2
  rw [fevalA, feval_setA_of_ok (h1 m (le_trans (le_max_left _ _) hm)),
    feval_setA_of_ok (h2 m (le_trans (le_max_right _ _) hm))]
  dsimp only [set_elems]
  rw [hc, hsub]

/-! ### The forms of `wrapLow` -/

theorem feval_assume_ok {m : Int} {g b : Expr} {v : Value}
    (hg : feval G O Pq m env' g = .Ok (.BoolV true)) (hb : feval G O Pq m env' b = .Ok v) :
    feval G O Pq m env' (.Assume g b) = .Ok v := by
  rw [fevalA]; simp [feval_boolA, hg, hb]

theorem feval_ite_ok {m : Int} {c a b : Expr} {t : Bool} {v : Value}
    (hc : feval G O Pq m env' c = .Ok (.BoolV t))
    (h : feval G O Pq m env' (if t then a else b) = .Ok v) :
    feval G O Pq m env' (.IfExpr c a b) = .Ok v := by
  rw [fevalA]; cases t <;> simp_all [feval_boolA]

theorem feval_eq_bools (hO : O.Sound) {m : Int} {a b : Expr} {s t : Bool}
    (ha : feval G O Pq m env' a = .Ok (.BoolV s)) (hb : feval G O Pq m env' b = .Ok (.BoolV t)) :
    feval G O Pq m env' (.Equals a b) = .Ok (.BoolV (s == t)) := by
  rw [fevalA, ha, hb]
  simp only
  rw [hO.value_eq]
  cases s <;> cases t <;> simp

theorem ph_assume {m : Int} {g b : Expr} (hg : feval G O Pq m env' g = .Ok (.BoolV true))
    (h : PH O G Pq D Sq Γq env' m b) (hs : evalShape true b = true) :
    PH O G Pq D Sq Γq env' m (.Assume g b) :=
  ⟨.assume hg h.1, fun hf _ => feval_assume_ok hg (h.2 (by simpa [hasFnEq] using hf) hs)⟩

theorem nf_assume {m : Int} {g b : Expr} (hg : feval G O Pq m env' g = .Ok (.BoolV true))
    (h : NF O G Pq D Sq Γq env' m b) (hs : evalShape false b = true) :
    NF O G Pq D Sq Γq env' m (.Assume g b) :=
  ⟨.assume hg h.1, fun hf _ => feval_assume_ok hg (h.2 (by simpa [hasFnEq] using hf) hs)⟩

/-- An expression evaluates under the assumption of a proposition under which `true` does. -/
theorem feval_propAssume_ok {m : Int} {g b : Expr} {v : Value}
    (hg : feval G O Pq m env' (.PropAssume g (.BooleanLiteral true)) = .Ok (.BoolV true))
    (hb : feval G O Pq m env' b = .Ok v) : feval G O Pq m env' (.PropAssume g b) = .Ok v := by
  rw [fevalA] at hg ⊢
  split at hg
  · exact hb
  · cases hg
  · cases hg

theorem ph_propAssume {m : Int} {g b : Expr}
    (hg : feval G O Pq m env' (.PropAssume g (.BooleanLiteral true)) = .Ok (.BoolV true))
    (h : PH O G Pq D Sq Γq env' m b) (hs : evalShape true b = true) :
    PH O G Pq D Sq Γq env' m (.PropAssume g b) :=
  ⟨.assumeP hg h.1, fun hf _ => feval_propAssume_ok hg (h.2 (by simpa [hasFnEq] using hf) hs)⟩

theorem nf_propAssume {m : Int} {g b : Expr}
    (hg : feval G O Pq m env' (.PropAssume g (.BooleanLiteral true)) = .Ok (.BoolV true))
    (h : NF O G Pq D Sq Γq env' m b) (hs : evalShape false b = true) :
    NF O G Pq D Sq Γq env' m (.PropAssume g b) :=
  ⟨.assumeP hg h.1, fun hf _ => feval_propAssume_ok hg (h.2 (by simpa [hasFnEq] using hf) hs)⟩

theorem ph_implies {m : Int} {g b : Expr} (hg : feval G O Pq m env' g = .Ok (.BoolV true))
    (h : PH O G Pq D Sq Γq env' m b) : PH O G Pq D Sq Γq env' m (.Implies g b) :=
  ⟨.impR h.1, fun hf hs => by
    obtain ⟨rfl, hs'⟩ := evalShape_implies hs
    simp only [hasFnEq, Bool.or_eq_false_iff] at hf
    exact feval_implies_true (h.2 hf.2 hs')⟩

theorem nf_implies {m : Int} {g b : Expr} (hg : feval G O Pq m env' g = .Ok (.BoolV true))
    (h : NF O G Pq D Sq Γq env' m b) : NF O G Pq D Sq Γq env' m (.Implies g b) :=
  ⟨.imp (.bool hg) h.1, fun hf hs => by
    simp only [hasFnEq, Bool.or_eq_false_iff] at hf
    exact feval_implies_ok hg (h.2 hf.2 (evalShape_impliesN hs))⟩

theorem ph_iteT {m : Int} {c a b : Expr} (hc : PH O G Pq D Sq Γq env' m c)
    (hsc : evalShape true c = true) (ha : PH O G Pq D Sq Γq env' m a)
    (hsa : evalShape true a = true) : PH O G Pq D Sq Γq env' m (.IfExpr c a b) :=
  ⟨.iteT hc.1 ha.1, fun hf _ => by
    simp only [hasFnEq, Bool.or_eq_false_iff] at hf
    exact feval_ite_ok (t := true) (hc.2 hf.1.1 hsc) (ha.2 hf.1.2 hsa)⟩

theorem ph_iteF {m : Int} {c a b : Expr} (hc : NF O G Pq D Sq Γq env' m c)
    (hsc : evalShape false c = true) (hb : PH O G Pq D Sq Γq env' m b)
    (hsb : evalShape true b = true) : PH O G Pq D Sq Γq env' m (.IfExpr c a b) :=
  ⟨.iteF hc.1 hb.1, fun hf _ => by
    simp only [hasFnEq, Bool.or_eq_false_iff] at hf
    exact feval_ite_ok (t := false) (hc.2 hf.1.1 hsc) (hb.2 hf.2 hsb)⟩

theorem nf_iteT {m : Int} {c a b : Expr} (hc : PH O G Pq D Sq Γq env' m c)
    (hsc : evalShape true c = true) (ha : NF O G Pq D Sq Γq env' m a)
    (hsa : evalShape false a = true) : NF O G Pq D Sq Γq env' m (.IfExpr c a b) :=
  ⟨.iteT hc.1 ha.1, fun hf _ => by
    simp only [hasFnEq, Bool.or_eq_false_iff] at hf
    exact feval_ite_ok (t := true) (hc.2 hf.1.1 hsc) (ha.2 hf.1.2 hsa)⟩

theorem nf_iteF {m : Int} {c a b : Expr} (hc : NF O G Pq D Sq Γq env' m c)
    (hsc : evalShape false c = true) (hb : NF O G Pq D Sq Γq env' m b)
    (hsb : evalShape false b = true) : NF O G Pq D Sq Γq env' m (.IfExpr c a b) :=
  ⟨.iteF hc.1 hb.1, fun hf _ => by
    simp only [hasFnEq, Bool.or_eq_false_iff] at hf
    exact feval_ite_ok (t := false) (hc.2 hf.1.1 hsc) (hb.2 hf.2 hsb)⟩

theorem ph_eqT (hO : O.Sound) {m : Int} {a b : Expr} (hq : tyE D Sq Γq a = .BooleanType)
    (ha : PH O G Pq D Sq Γq env' m a) (hsa : evalShape true a = true)
    (hb : PH O G Pq D Sq Γq env' m b) (hsb : evalShape true b = true) :
    PH O G Pq D Sq Γq env' m (.Equals a b) :=
  ⟨.eqT hq ha.1 hb.1, fun hf _ => by
    simp only [hasFnEq, hq, boolTyE, Bool.true_and, Bool.or_eq_false_iff] at hf
    simpa using feval_eq_bools hO (ha.2 hf.2.1 hsa) (hb.2 hf.2.2 hsb)⟩

theorem ph_eqF (hO : O.Sound) {m : Int} {a b : Expr} (hq : tyE D Sq Γq a = .BooleanType)
    (ha : NF O G Pq D Sq Γq env' m a) (hsa : evalShape false a = true)
    (hb : NF O G Pq D Sq Γq env' m b) (hsb : evalShape false b = true) :
    PH O G Pq D Sq Γq env' m (.Equals a b) :=
  ⟨.eqF hq ha.1 hb.1, fun hf _ => by
    simp only [hasFnEq, hq, boolTyE, Bool.true_and, Bool.or_eq_false_iff] at hf
    simpa using feval_eq_bools hO (ha.2 hf.2.1 hsa) (hb.2 hf.2.2 hsb)⟩

theorem nf_neTF (hO : O.Sound) {m : Int} {a b : Expr} (hq : tyE D Sq Γq a = .BooleanType)
    (ha : PH O G Pq D Sq Γq env' m a) (hsa : evalShape true a = true)
    (hb : NF O G Pq D Sq Γq env' m b) (hsb : evalShape false b = true) :
    NF O G Pq D Sq Γq env' m (.Equals a b) :=
  ⟨.neTF hq ha.1 hb.1, fun hf _ => by
    simp only [hasFnEq, hq, boolTyE, Bool.true_and, Bool.or_eq_false_iff] at hf
    simpa using feval_eq_bools hO (ha.2 hf.2.1 hsa) (hb.2 hf.2.2 hsb)⟩

theorem nf_neFT (hO : O.Sound) {m : Int} {a b : Expr} (hq : tyE D Sq Γq a = .BooleanType)
    (ha : NF O G Pq D Sq Γq env' m a) (hsa : evalShape false a = true)
    (hb : PH O G Pq D Sq Γq env' m b) (hsb : evalShape true b = true) :
    NF O G Pq D Sq Γq env' m (.Equals a b) :=
  ⟨.neFT hq ha.1 hb.1, fun hf _ => by
    simp only [hasFnEq, hq, boolTyE, Bool.true_and, Bool.or_eq_false_iff] at hf
    simpa using feval_eq_bools hO (ha.2 hf.2.1 hsa) (hb.2 hf.2.2 hsb)⟩

theorem max_le_l {N1 N2 m : Int} (h : max N1 N2 ≤ m) : N1 ≤ m := le_trans (le_max_left _ _) h
theorem max_le_r {N1 N2 m : Int} (h : max N1 N2 ≤ m) : N2 ≤ m := le_trans (le_max_right _ _) h

section WrapSound
variable {A : Asm} {f : Int} {H : Expr → Expr → Bool} {C : Type} {Inv : C → Env → Prop} {bq : Expr → Bool}
  {recP recN : C → Expr → Expr → Bool} {ext : Id → Expr → Option C} {γ : C}
  (hO : O.Sound) (hAL : Inox.FLocal.ALocal A)
  (hB : ∀ e e', H e e' = true →
    ftruthA A Gs O P f env e = .Ok true →
      ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok (.BoolV true))
  (hBA : ∀ e e', H e e' = true → A.as env e = some true →
    ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok (.BoolV true))
  (hGd : ∀ g', Gd g' = true → ∃ N, ∀ m, N ≤ m → feval G O Pq m env' g' = .Ok (.BoolV true))
  -- the context `γ` of the environment `env`, and the contexts of its bindings
  (hInv : Inv γ env)
  (hExt : ∀ x v γ' w, ext x v = some γ' → fevalA A Gs O P f env v = .Ok w →
    Inv γ' (env_bind env x w))
  (ihP : ∀ δ E, Inv δ E → ∀ p p', recP δ p p' = true → ftruthA A Gs O P f E p = .Ok true →
    ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m p')
  (ihN : ∀ δ E, Inv δ E → ∀ p p', recN δ p p' = true → ftruthA A Gs O P f E p = .Ok false →
    ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m p')
include hO hAL hB hBA hGd hInv hExt ihP ihN

/-- A conditional, on a Boolean or on a proposition, whose condition holds or fails as `t` and
whose branch that `t` takes holds or fails as `r`, lowered to a conditional of the query. -/
theorem wrapLow_ite {c a b c' a' b' : Expr} {t r : Bool}
    (hcP : recP γ c c' = true) (hcN : recN γ c c' = true)
    (ha : (if r then recP else recN) γ a a' = true) (hb : (if r then recP else recN) γ b b' = true)
    (hsc : evalShape true c' = true) (hsc' : evalShape false c' = true)
    (hsa : evalShape r a' = true) (hsb : evalShape r b' = true)
    (hc : ftruthA A Gs O P f env c = .Ok t)
    (hr : ftruthA A Gs O P f env (if t then a else b) = .Ok r) :
    ∃ N, ∀ m, N ≤ m → (if r then PH O G Pq D Sq Γq env' m (.IfExpr c' a' b')
      else NF O G Pq D Sq Γq env' m (.IfExpr c' a' b')) := by
  cases t <;> cases r <;> simp only [ite_true, ite_false, Bool.false_eq_true] at ha hb hr ⊢
  · obtain ⟨N1, h1⟩ := ihN γ env hInv c c' hcN hc
    obtain ⟨N2, h2⟩ := ihN γ env hInv b b' hb hr
    exact ⟨max N1 N2, fun m hm => nf_iteF (h1 m (max_le_l hm)) hsc' (h2 m (max_le_r hm)) hsb⟩
  · obtain ⟨N1, h1⟩ := ihN γ env hInv c c' hcN hc
    obtain ⟨N2, h2⟩ := ihP γ env hInv b b' hb hr
    exact ⟨max N1 N2, fun m hm => ph_iteF (h1 m (max_le_l hm)) hsc' (h2 m (max_le_r hm)) hsb⟩
  · obtain ⟨N1, h1⟩ := ihP γ env hInv c c' hcP hc
    obtain ⟨N2, h2⟩ := ihN γ env hInv a a' ha hr
    exact ⟨max N1 N2, fun m hm => nf_iteT (h1 m (max_le_l hm)) hsc (h2 m (max_le_r hm)) hsa⟩
  · obtain ⟨N1, h1⟩ := ihP γ env hInv c c' hcP hc
    obtain ⟨N2, h2⟩ := ihP γ env hInv a a' ha hr
    exact ⟨max N1 N2, fun m hm => ph_iteT (h1 m (max_le_l hm)) hsc (h2 m (max_le_r hm)) hsa⟩

/-- `wrapLow` is sound: where `ftruth` says that `e` holds (`r`) or fails (`!r`), the expression
`e'` that it lowers `e` to holds in the reading `QH`, or doesn't in the reading `QF`. -/
theorem wrapLow_sound (r : Bool) {e e' : Expr} (hbq : ∀ e, bq e = true → tyE D Sq Γq e = .BooleanType)
    (h : wrapLow bq H Gd recP recN ext γ r e e' = true)
    (hh : ftruthA A Gs O P f env e = .Ok r) :
    ∃ N, ∀ m, N ≤ m → (if r then PH O G Pq D Sq Γq env' m e' else NF O G Pq D Sq Γq env' m e') := by
  have ihR' : ∀ δ E, Inv δ E → ∀ p p', (if r then recP else recN) δ p p' = true →
      ftruthA A Gs O P f E p = .Ok r →
      ∃ N, ∀ m, N ≤ m → (if r then PH O G Pq D Sq Γq env' m p' else NF O G Pq D Sq Γq env' m p') := by
    intro δ E hI p p' hp hpt
    cases r
    · simpa using ihN δ E hI p p' (by simpa using hp) hpt
    · simpa using ihP δ E hI p p' (by simpa using hp) hpt
  have ihR := ihR' γ env hInv
  unfold wrapLow at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · -- an assumption of the query
    split at h
    · next g' b' =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hs, h⟩ := h
      have hasm : ∀ (Ng : Int), (∀ m, Ng ≤ m → feval G O Pq m env' g' = .Ok (.BoolV true)) →
          ∀ (Nb : Int), (∀ m, Nb ≤ m →
            (if r then PH O G Pq D Sq Γq env' m b' else NF O G Pq D Sq Γq env' m b')) →
          ∃ N, ∀ m, N ≤ m → (if r then PH O G Pq D Sq Γq env' m (.Assume g' b')
            else NF O G Pq D Sq Γq env' m (.Assume g' b')) := by
        intro Ng hg Nb hb
        refine ⟨max Ng Nb, fun m hm => ?_⟩
        have hb' := hb m (max_le_r hm)
        cases r
        · simp only [Bool.false_eq_true, ite_false] at hb' ⊢
          exact nf_assume (hg m (max_le_l hm)) hb' hs
        · simp only [ite_true] at hb' ⊢
          exact ph_assume (hg m (max_le_l hm)) hb' hs
      rcases h with ⟨hg, hr⟩ | h
      · obtain ⟨Ng, hNg⟩ := hGd g' hg
        obtain ⟨Nb, hNb⟩ := ihR e b' hr hh
        exact hasm Ng hNg Nb hNb
      · split at h
        · next q b =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨hq, hr⟩ := h
          obtain ⟨hqt, hb⟩ := ftruth_assume hO hAL hh
          obtain ⟨Ng, hNg⟩ := hB q g' hq (ftruth_of_boolA hqt)
          obtain ⟨Nb, hNb⟩ := ihR b b' hr hb
          exact hasm Ng hNg Nb hNb
        · cases h
    · next g' b' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨-, hg⟩, hr⟩ := h
      have hgd : ∃ N, ∀ m, N ≤ m → feval G O Pq m env' g' = .Ok (.BoolV true) := by
        by_cases hl : g' = .BooleanLiteral true
        · subst hl; exact ⟨0, fun m _ => by rw [fevalA]⟩
        · have hd : gdT Gd g' = Gd g' := by unfold gdT; split <;> simp_all
          exact hGd g' (hd ▸ hg)
      obtain ⟨Ng, hNg⟩ := hgd
      obtain ⟨Nb, hNb⟩ := ihR e b' hr hh
      refine ⟨max Ng Nb, fun m hm => ?_⟩
      have hb' := hNb m (max_le_r hm)
      cases r
      · simp only [Bool.false_eq_true, ite_false] at hb' ⊢
        exact nf_implies (hNg m (max_le_l hm)) hb'
      · simp only [ite_true] at hb' ⊢
        exact ph_implies (hNg m (max_le_l hm)) hb'
    · next g' b' =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hs, h⟩ := h
      have hasm : (∃ N, ∀ m, N ≤ m →
            feval G O Pq m env' (.PropAssume g' (.BooleanLiteral true)) = .Ok (.BoolV true)) →
          (∃ N, ∀ m, N ≤ m →
            (if r then PH O G Pq D Sq Γq env' m b' else NF O G Pq D Sq Γq env' m b')) →
          ∃ N, ∀ m, N ≤ m → (if r then PH O G Pq D Sq Γq env' m (.PropAssume g' b')
            else NF O G Pq D Sq Γq env' m (.PropAssume g' b')) := by
        intro ⟨Ng, hg⟩ ⟨Nb, hb⟩
        refine ⟨max Ng Nb, fun m hm => ?_⟩
        have hb' := hb m (max_le_r hm)
        cases r
        · simp only [Bool.false_eq_true, ite_false] at hb' ⊢
          exact nf_propAssume (hg m (max_le_l hm)) hb' hs
        · simp only [ite_true] at hb' ⊢
          exact ph_propAssume (hg m (max_le_l hm)) hb' hs
      rcases h with ⟨hg, hr⟩ | h
      · exact hasm (hGd _ hg) (ihR e b' hr hh)
      · split at h
        · next q b =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨hqt, hb⟩ := ftruth_propAssume hO hAL hh
          exact hasm (hBA q _ h.1 hqt) (ihR b b' h.2 hb)
        · cases h
    · cases h
  · -- a form of the input
    split at h
    · exact ihR _ e' h (ftruth_assume hO hAL hh).2
    · exact ihR _ e' h (ftruth_propAssume hO hAL hh).2
    · next x v b =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with h | h
      · exact ihR _ e' h.2 (ftruth_let_unused hO hAL h.1 hh)
      · -- in the context of the binding
        obtain ⟨w, hw, hb⟩ := ftruth_let hO hAL hh
        split at h
        · next γ' hγ => exact ihR' γ' _ (hExt x v γ' w hγ hw) b e' h hb
        · cases h
    · split at h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hcP, hcN⟩, ha⟩, hb⟩, hsc⟩, hsc'⟩, hsa⟩, hsb⟩ := h
        obtain ⟨t, hct, hr⟩ := ftruth_ite hO hAL hh
        exact wrapLow_ite hO hAL hB hBA hGd hInv hExt ihP ihN hcP hcN ha hb hsc hsc' hsa hsb
          (ftruth_of_boolA hct) hr
      · cases h
    · split at h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hcP, hcN⟩, ha⟩, hb⟩, hsc⟩, hsc'⟩, hsa⟩, hsb⟩ := h
        obtain ⟨t, hct, hr⟩ := ftruth_propIf hh
        exact wrapLow_ite hO hAL hB hBA hGd hInv hExt ihP ihN hcP hcN ha hb hsc hsc' hsa hsb hct hr
      · cases h
    · next a b =>
      split at h
      · next a' b' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hq, haP⟩, haN⟩, hbP⟩, hbN⟩, hsa⟩, hsa'⟩, hsb⟩, hsb'⟩ := h
        obtain ⟨s, t, hs, ht, hst⟩ := ftruth_propEquals hh
        cases s <;> cases t <;> cases r <;> simp at hst <;> simp only [ite_true, ite_false, Bool.false_eq_true]
        · obtain ⟨N1, h1⟩ := ihN γ env hInv a a' haN hs
          obtain ⟨N2, h2⟩ := ihN γ env hInv b b' hbN ht
          exact ⟨max N1 N2, fun m hm => ph_eqF hO (hbq _ hq) (h1 m (max_le_l hm)) hsa' (h2 m (max_le_r hm)) hsb'⟩
        · obtain ⟨N1, h1⟩ := ihN γ env hInv a a' haN hs
          obtain ⟨N2, h2⟩ := ihP γ env hInv b b' hbP ht
          exact ⟨max N1 N2, fun m hm => nf_neFT hO (hbq _ hq) (h1 m (max_le_l hm)) hsa' (h2 m (max_le_r hm)) hsb⟩
        · obtain ⟨N1, h1⟩ := ihP γ env hInv a a' haP hs
          obtain ⟨N2, h2⟩ := ihN γ env hInv b b' hbN ht
          exact ⟨max N1 N2, fun m hm => nf_neTF hO (hbq _ hq) (h1 m (max_le_l hm)) hsa (h2 m (max_le_r hm)) hsb'⟩
        · obtain ⟨N1, h1⟩ := ihP γ env hInv a a' haP hs
          obtain ⟨N2, h2⟩ := ihP γ env hInv b b' hbP ht
          exact ⟨max N1 N2, fun m hm => ph_eqT hO (hbq _ hq) (h1 m (max_le_l hm)) hsa (h2 m (max_le_r hm)) hsb⟩
      · cases h
    · cases h

end WrapSound

variable {A : Asm} {f : Int} {C : Type} {X : PCtx C} {Inv : C → Env → Prop}
  {H HF : C → Expr → Expr → Bool} {FkP FkN : C → Expr → Expr → LK → Bool}
  -- the lowering of function values relates their values
  (hL : ∀ γ env, Inv γ env → ∀ e e' k, (FkP γ e e' k = true ∨ FkN γ e e' k = true) →
    ∀ v, fevalA A Gs O P f env e = .Ok v →
      ∃ v', Rel k v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
  -- Boolean expressions that hold are lowered to expressions that are true
  (hB : ∀ γ env, Inv γ env → ∀ e e', H γ e e' = true →
    ftruthA A Gs O P f env e = .Ok true →
      ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok (.BoolV true))
  -- and so are the propositions that an assumption says hold
  (hBA : ∀ γ env, Inv γ env → ∀ e e', H γ e e' = true → A.as env e = some true →
    ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok (.BoolV true))
  -- function values of one kind that are extensionally equal are lowered to an equality that
  -- holds
  (hEqP : ∀ γ k v w v' w' a b a' b' m, FkP γ a a' k = true → FkP γ b b' k = true → Rel k v v' →
    Rel k w w' → O.ext_equal P v w = true → feval G O Pq m env' a' = .Ok v' →
    feval G O Pq m env' b' = .Ok w' → PH O G Pq D Sq Γq env' m (.Equals a' b'))
  -- function values that are not are lowered to one that doesn't
  (hEqN : ∀ γ k k' v w v' w' a b a' b' m, FkN γ a a' k = true → FkN γ b b' k' = true →
    extCompat k k' = true →
    Rel k v v' → Rel k' w w' → O.ext_equal P v w = false → feval G O Pq m env' a' = .Ok v' →
    feval G O Pq m env' b' = .Ok w' → NF O G Pq D Sq Γq env' m (.Equals a' b'))
  -- the expressions of `Bl` evaluate to Booleans
  (hBl : ∀ env, ∀ e, Bl e = true → ∀ v, fevalA A Gs O P f env e = .Ok v → ∃ c, v = .BoolV c)
  -- what doesn't hold otherwise is lowered to what doesn't hold
  (hHF : ∀ γ env, Inv γ env → ∀ e e', HF γ e e' = true → ftruthA A Gs O P f env e = .Ok false →
    ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m e')
  (hO : O.Sound)
  -- extensional memberships and inclusions of what is lowered are those of the query
  (hMem : ∀ γ k a a' v v' A xs s' m, (FkP γ a a' k = true ∨ FkN γ a a' k = true) → Rel k v v' →
    Rel (.mset none k) (.SetV A xs) s' → ∃ A' xs', s' = .SetV A' xs' ∧
      O.set_contains Pq m xs' v' = .Ok (ext_member O P xs v))
  (hSub : ∀ γ k a a' A xs s' B ys t' m,
    (FkP γ a a' (.mset none k) = true ∨ FkN γ a a' (.mset none k) = true) →
    Rel (.mset none k) (.SetV A xs) s' → Rel (.mset none k) (.SetV B ys) t' →
    ∃ A' xs' B' ys', s' = .SetV A' xs' ∧ t' = .SetV B' ys' ∧
      O.subset Pq m xs' ys' = .Ok (ext_subset O P xs ys))
  -- propositions under assumptions and bindings are read in what they capture
  (hAL : Inox.FLocal.ALocal A)
  -- the conditions of assumptions of the query that `Gd` accepts are true
  (hGd : ∀ g', Gd g' = true → ∃ N, ∀ m, N ≤ m → feval G O Pq m env' g' = .Ok (.BoolV true))
  -- the context of a binding is that of the environment that binds the variable to its value
  (hExt : ∀ γ env x v γ' w, Inv γ env → X.ext γ x v = some γ' →
    fevalA A Gs O P f env v = .Ok w → Inv γ' (env_bind env x w))
  -- the expressions of `bq` are of the type of the Booleans
  (hX : ∀ e, X.bq e = true → tyE D Sq Γq e = .BooleanType)
include hL hB hBA hEqP hEqN hBl hHF hO hMem hSub hAL hGd hExt hX

/-- The lowering of propositions is sound: where `ftruth` says that a proposition holds, the
expression of the query that `plowP` lowers it to holds in the reading `QH`, and where it says
that it doesn't, the one that `plowN` lowers it to doesn't, in each context `γ` of an
environment (`Inv`). -/
theorem plow_sound : ∀ n γ env, Inv γ env →
    (∀ p p', plowP S X H HF Bl Gd FkP FkN n γ p p' = true → ftruthA A Gs O P f env p = .Ok true →
      ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m p') ∧
    (∀ p p', plowN S X H HF Bl Gd FkP FkN n γ p p' = true → ftruthA A Gs O P f env p = .Ok false →
      ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m p') ∧
    (∀ ps ps', plowPs S X H HF Bl Gd FkP FkN n γ ps ps' = true → ftruth_allA A Gs O P f env ps = .Ok true →
      ∃ N, ∀ m, N ≤ m → ∀ e ∈ ps', PH O G Pq D Sq Γq env' m e) ∧
    (∀ ps ps', plowNs S X H HF Bl Gd FkP FkN n γ ps ps' = true → ftruth_allA A Gs O P f env ps = .Ok false →
      ∃ N, ∀ m, N ≤ m → ∃ e ∈ ps', NF O G Pq D Sq Γq env' m e) := by
  intro n
  induction n with
  | zero =>
    intro γ env _
    refine ⟨fun p p' h => by simp [plowP] at h, fun p p' h => by simp [plowN] at h,
      fun ps ps' h hh => ?_, fun ps ps' h hh => ?_⟩
    · induction ps generalizing ps' with
      | nil => cases ps' <;> simp [plowPs] at h ⊢
      | cons p ps _ => cases ps' <;> simp [plowPs, plowP] at h
    · induction ps generalizing ps' with
      | nil => cases ps' <;> simp [plowNs] at h; rw [ftruth_allA] at hh; cases hh
      | cons p ps _ => cases ps' <;> simp [plowNs, plowN] at h
  | succ n ih =>
    intro γ env hInv
    obtain ⟨ihP, ihN, ihPs, ihNs⟩ := ih γ env hInv
    have ihP' : ∀ δ E, Inv δ E → ∀ p p', plowP S X H HF Bl Gd FkP FkN n δ p p' = true →
        ftruthA A Gs O P f E p = .Ok true → ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m p' :=
      fun δ E hI => (ih δ E hI).1
    have ihN' : ∀ δ E, Inv δ E → ∀ p p', plowN S X H HF Bl Gd FkP FkN n δ p p' = true →
        ftruthA A Gs O P f E p = .Ok false → ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m p' :=
      fun δ E hI => (ih δ E hI).2.1
    have hL := hL γ env hInv
    have hB' := hB γ env hInv
    have hBl := hBl env
    have hHF := hHF γ env hInv
    have hEqP := hEqP γ
    have hEqN := hEqN γ
    -- a disjunction that holds has an operand that holds, after operands that don't
    have hOr : ∀ ps ps', plowPs S X H HF Bl Gd FkP FkN n γ ps ps' = true →
        plowNs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast = true →
        ftruth_anyA A Gs O P f env ps = .Ok true →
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
    have hAnd : ∀ ps ps', plowNs S X H HF Bl Gd FkP FkN n γ ps ps' = true →
        plowPs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast = true →
        ftruth_allA A Gs O P f env ps = .Ok false →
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
    have hPs : (∀ p p', plowP S X H HF Bl Gd FkP FkN (n + 1) γ p p' = true →
        ftruthA A Gs O P f env p = .Ok true →
        ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m p') →
        ∀ ps ps', plowPs S X H HF Bl Gd FkP FkN (n + 1) γ ps ps' = true →
          ftruth_allA A Gs O P f env ps = .Ok true →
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
    have hNs : (∀ p p', plowN S X H HF Bl Gd FkP FkN (n + 1) γ p p' = true →
        ftruthA A Gs O P f env p = .Ok false →
        ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m p') →
        ∀ ps ps', plowNs S X H HF Bl Gd FkP FkN (n + 1) γ ps ps' = true →
          ftruth_allA A Gs O P f env ps = .Ok false →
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
    have hP : ∀ p p', plowP S X H HF Bl Gd FkP FkN (n + 1) γ p p' = true →
        ftruthA A Gs O P f env p = .Ok true →
        ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m p' := by
      intro p p' h hh
      rcases plowP_succ h with ⟨a, b, a', b', rfl, rfl, hq⟩ | ⟨a, a', rfl, rfl, hq⟩ |
        ⟨ps, ps', rfl, rfl, hq⟩ | ⟨l, r, l', r', rfl, rfl, hl, hr⟩ |
        ⟨l, r, l', r', rfl, rfl, hl, hr⟩ | ⟨a, rfl, hbl, hq⟩ |
        ⟨ps, ps', hp, hp', hP0, hN0, hsh⟩ | ⟨a, s, a', s', rfl, rfl, hq⟩ |
        ⟨s1, s2, s1', s2', rfl, rfl, hq⟩ | rfl | hq | hq
      · -- an extensional equality that holds
        obtain ⟨k, -, hq⟩ := List.any_eq_true.mp hq
        obtain ⟨hf, hf'⟩ := Bool.and_eq_true_iff.mp hq
        obtain ⟨x, y, hx, hy, hxy⟩ := ftruth_extEquals hh
        obtain ⟨x', hx', N1, h1⟩ := hL a a' k (.inl hf) x hx
        obtain ⟨y', hy', N2, h2⟩ := hL b b' k (.inl hf') y hy
        exact ⟨max N1 N2, fun m hm => hEqP k x y x' y' a b a' b' m hf hf' hx' hy' hxy
          (h1 m (le_trans (le_max_left _ _) hm)) (h2 m (le_trans (le_max_right _ _) hm))⟩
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
                  · obtain ⟨N, hN⟩ := hB' _ _ hr (ftruth_not_equals hb)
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
            have hna : fevalA A Gs O P f env (.Not a) = .Ok (.BoolV true) := by
              rw [fevalA]; simp only [feval_boolA, ha]; rfl
            obtain ⟨N, hN⟩ := hB' _ _ hq (Inox.FMono.ftruth_of_bool hna)
            exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
          · cases hh
        · cases hh
        · cases hh
      · -- a disjunction that holds, or an implication, as one
        have hh : ftruth_anyA A Gs O P f env ps = .Ok true := by
          rcases hp with rfl | ⟨l, r, rfl, rfl⟩
          · rwa [ftruthA] at hh
          · exact ftruth_implies_any hh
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
        obtain ⟨N, hN⟩ := extMemLow_eval (fun e e' k h => hL e e' k (.inl h))
          (fun k a a' v v' A xs s' m h => hMem γ k a a' v v' A xs s' m (.inl h)) hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
      · -- an extensional inclusion that holds
        obtain ⟨N, hN⟩ := extSubLow_eval (fun e e' k h => hL e e' k (.inl h))
          (fun k a a' A xs s' B ys t' m h => hSub γ k a a' A xs s' B ys t' m (.inl h)) hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
      · -- `true`
        have ht : ∀ m, feval G O Pq m env' (.BooleanLiteral true) = .Ok (.BoolV true) := fun m => by
          rw [fevalA]
        exact ⟨0, fun m _ => ⟨.bool (ht m), fun _ _ => ht m⟩⟩
      · -- a Boolean expression
        obtain ⟨N, hN⟩ := hB' _ _ hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
      · -- under an assumption, a binding or a conditional, or an equivalence
        simpa using wrapLow_sound hO hAL hB' (hBA γ env hInv) hGd hInv (fun x v γ' w => hExt γ env x v γ' w hInv) ihP' ihN' true hX hq hh
    have hN : ∀ p p', plowN S X H HF Bl Gd FkP FkN (n + 1) γ p p' = true →
        ftruthA A Gs O P f env p = .Ok false →
        ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m p' := by
      intro p p' h hh
      rcases plowN_succ h with ⟨a, b, a', b', rfl, rfl, hq⟩ | ⟨a, a', rfl, rfl, hq⟩ |
        ⟨ps, ps', rfl, rfl, hq⟩ | ⟨l, r, l', r', rfl, rfl, hl, hr⟩ |
        ⟨l, r, l', r', rfl, rfl, hsl, hsr, hl, hr⟩ | ⟨ps, ps', rfl, hp', hq⟩ |
        ⟨a, s, a', s', rfl, rfl, hq⟩ | ⟨s1, s2, s1', s2', rfl, rfl, hq⟩ | hq | ⟨a, rfl, hbl, hq⟩ | hq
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
        · have hs := evalShape_impliesN hs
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
        have hall : ∀ ps ps', plowNs S X H HF Bl Gd FkP FkN n γ ps ps' = true →
            (∀ p ∈ ps, ftruthA A Gs O P f env p = .Ok false) →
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
            (evalShape_impliesN hs))
      · -- an extensional membership that doesn't hold
        obtain ⟨N, hN⟩ := extMemLow_eval (fun e e' k h => hL e e' k (.inr h))
          (fun k a a' v v' A xs s' m h => hMem γ k a a' v v' A xs s' m (.inr h)) hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
      · -- an extensional inclusion that doesn't hold
        obtain ⟨N, hN⟩ := extSubLow_eval (fun e e' k h => hL e e' k (.inr h))
          (fun k a a' A xs s' B ys t' m h => hSub γ k a a' A xs s' B ys t' m (.inr h)) hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
      · -- what the base check lowers
        exact hHF _ _ hq hh
      · -- the negation of an expression whose values are Booleans, which is true
        rw [ftruthA] at hh
        split at hh
        · next b hb =>
          cases b
          · cases hh
          · have ha := Inox.FMono.ftruth_bool hb (hBl a hbl)
            exact hHF _ _ hq (Inox.FMono.ftruth_of_bool (by
              rw [fevalA]; simp only [feval_boolA, ha]; rfl))
        · cases hh
        · cases hh
      · -- under an assumption, a binding or a conditional, or an equivalence
        simpa using wrapLow_sound hO hAL hB' (hBA γ env hInv) hGd hInv (fun x v γ' w => hExt γ env x v γ' w hInv) ihP' ihN' false hX hq hh
      · -- an extensional equality that doesn't hold
        obtain ⟨k, k', hf, hf', hc⟩ : ∃ k k', FkN γ a a' k = true ∧ FkN γ b b' k' = true ∧
            extCompat k k' = true := by
          rcases Bool.or_eq_true_iff.mp hq with hq | hq
          · obtain ⟨k, -, hq⟩ := List.any_eq_true.mp hq
            simp only [Bool.and_eq_true] at hq
            exact ⟨k, k, hq.1.1, hq.1.2, hq.2⟩
          · split at hq
            · next k k' _ _ =>
              simp only [Bool.and_eq_true] at hq
              exact ⟨k, k', hq.1.1, hq.1.2, hq.2⟩
            · cases hq
        obtain ⟨x, y, hx, hy, hxy⟩ := ftruth_extEquals hh
        obtain ⟨x', hx', N1, h1⟩ := hL a a' k (.inr hf) x hx
        obtain ⟨y', hy', N2, h2⟩ := hL b b' k' (.inr hf') y hy
        exact ⟨max N1 N2, fun m hm => hEqN k k' x y x' y' a b a' b' m hf hf' hc hx' hy' hxy
          (h1 m (le_trans (le_max_left _ _) hm)) (h2 m (le_trans (le_max_right _ _) hm))⟩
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
