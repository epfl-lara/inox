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

/-- The kind that `e` is lowered to as `e'`, `n` deep: that of the variable `e`, or of the closures of the
lambda `e` that the query names by the constant `e'`, or of the codes of its closures, or the one at
which `lower` lowers another expression. An expression that holds lambdas is none that `lower` lowers, as only the query
names them: its kind is that of its datatype, or of the expressions in it. -/
def shapeKind (S : LSig) (Γ : Id → Option (Expr × LK)) : Nat → Expr → Expr → Option LK
  | 0, _, _ => none
  | n + 1, e, e' => match e, e' with
    | .Variable x, _ => (Γ x).map Prod.snd
    | .Lambda _ _, .FunctionInvocation c _ _ | .Lambda _ _, .Variable c => (S.lams c).map (·.2.2)
    | _, _ => (lower S (fun _ _ => none) 1000 Γ e).map Prod.snd <|> match e, e' with
      | .ADT c tps _, _ =>
        (S.absAt c tps).map (fun p => .data p.2.1) <|> (S.kindsAt c tps).map fun p => .data p.1
      | .Tuple es, .Tuple es' =>
        if es.length = es'.length then ((es.zip es').mapM fun p => shapeKind S Γ n p.1 p.2).map .tuple
        else none
      | .FiniteSet (a :: _) _, .FiniteSet (a' :: _) _ => (shapeKind S Γ n a a').map (.mset none)
      | .FiniteMap _ _ K V, _ => (S.kindAt K).bind fun k => (S.kindAt V).map fun w =>
        .mmap (S.storedTy K) (S.storedTy V) k w
      | .MapUpdated m _ _, .MapUpdated m' _ _ => shapeKind S Γ n m m'
      | .IfExpr _ a b, .IfExpr _ a' b' => shapeKind S Γ n a a' <|> shapeKind S Γ n b b'
      | _, _ => none

/-- The kind that `a` is lowered to as `a'` (`shapeKind`), as an operand of an extensional equality. -/
def fnKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) (a a' : Expr) : Option LK := shapeKind S Γ 100 a a'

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

/-- Whether an extensional equality, or a negation of one, is lowered to an expression that has a
Boolean value where the equality is decided, whether it holds or not: its sides are lowered to
integers. The integer for a function value that is no code of one may tell equal function values
apart. -/
def eqReads (S : LSig) (Γ : Id → Option (Expr × LK)) (Fk : Expr → Expr → LK → Bool) : Expr → Expr → Bool
  | .PropNot p, .Not p' => eqReads S Γ Fk p p'
  | .ExtEquals a b, .Equals a' b' => match fnKindOf S Γ a a', fnKindOf S Γ b b' with
    | some (.code g), some (.code g') => Fk a a' (.code g) && Fk b b' (.code g')
    | _, _ => false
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
are positive, implications where they are negative, whose premises hold, or whose premises have
values either way, and the other expressions. -/
def evalShape : Bool → Expr → Bool
  | pos, .Not a => evalShape (!pos) a
  | false, .And es => es.attach.all fun ⟨e, _⟩ => evalShape false e && evalShape true e
  | pos, .And es => pos && es.attach.all fun ⟨e, _⟩ => evalShape pos e
  | false, .Or es => es.attach.all fun ⟨e, _⟩ => evalShape false e
  | pos, .Implies (.BooleanLiteral true) b => evalShape pos b
  | false, .Implies _ b => evalShape false b
  | true, .Implies l b => evalShape true l && evalShape false l && evalShape true b
  | _, _ => true

/-- The contexts in which `plowP` reads propositions: the lowering of the variables in scope (`Γ`),
the context under a binding of a variable to a value (`ext`), if there is one, the expressions
of the query that are of the type of the Booleans (`bq`), and some of those that hold in the reading
`QH` rather than as they evaluate (`ne`). -/
structure PCtx (C : Type) where
  Γ : C → Id → Option (Expr × LK)
  ext : C → Id → Expr → Option C
  bq : Expr → Bool := Inox.Bridge.boolQ
  ne : Expr → Bool := fun _ => false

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
        | .Assume q b | .PropAssume q b => H q g' && rec' γ b b'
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

/-- The proposition `e`, or its negation. -/
def negIf (neg : Bool) (e : Expr) : Expr := if neg then .PropNot e else e

/-- The operands of the disjunction (`k`), or of the conjunction, that the proposition `e` is, or
its negation (`neg`), with those of its operands that are one as well: a disjunction, an
implication, or the negation of a conjunction. The operands under a negation are negated. -/
def propParts : Nat → Bool → Bool → Expr → List Expr
  | 0, _, neg, e => [negIf neg e]
  | n + 1, k, neg, e =>
    match e with
    | .PropOr ps => if k != neg then ps.flatMap (propParts n k neg) else [negIf neg e]
    | .PropAnd ps => if k == neg then ps.flatMap (propParts n k neg) else [negIf neg e]
    | .PropImplies l r =>
      if k != neg then propParts n k (!neg) l ++ propParts n k neg r
      else [negIf neg e]
    | .PropNot a => propParts n k (!neg) a
    | _ => [negIf neg e]

/-- The operands of the disjunction (`k`), or of the conjunction, that the expression `e` of the
query is, with those of its operands that are one as well. -/
def queryParts : Nat → Bool → Expr → List Expr
  | 0, _, e => [e]
  | n + 1, k, e =>
    match e with
    | .Or es => if k then es.flatMap (queryParts n k) else [e]
    | .And es => if k then [e] else es.flatMap (queryParts n k)
    | .Implies (.BooleanLiteral true) b => if k then queryParts n k b else [e]
    | _ => [e]

/-- Whether the operands `ps` and `qs` of `e` and `e'` are worth comparing: there are as many, and
they are not the operands that `e` and `e'` have themselves. -/
def partsDiffer (e e' : Expr) (ps qs : List Expr) : Bool :=
  2 ≤ qs.length && ps.length == qs.length && !(match e, e' with
    | .PropOr as, .Or bs | .PropAnd as, .And bs => as.length == ps.length && bs.length == qs.length
    | _, _ => false)

/-- The operands `ps'` of a disjunction of the query have the values of the propositions `ps` that they are
lowered from: each is of a shape whose value follows from its reading, or it is one that `H` says is
`true` where the proposition holds, such as the instance of a quantifier under the typings of its
variables. -/
def shapesOk (H : Expr → Expr → Bool) (ps ps' : List Expr) : Bool :=
  (ps.zip ps').all fun q => (evalShape true q.2 || H q.1 q.2) && evalShape false q.2

mutual
/-- Whether the proposition `p` is lowered to `p'`, which holds where `p` holds. -/
def plowP {C : Type} (S : LSig) (X : PCtx C) (H HF : C → Expr → Expr → Bool) (Bl Gd : Expr → Bool)
    (FkP FkN : C → Expr → Expr → LK → Bool) : Nat → C → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, γ, p, p' =>
    (match p, p' with
    | .ExtEquals a b, .Equals a' b' => extLow S (X.Γ γ) (FkP γ) a b a' b'
    -- a negation, or what `H` says of it where it isn't lowered as a proposition (the negation of a
    -- quantifier that a variable of the query witnesses)
    | .PropNot p, .Not p' => plowN S X H HF Bl Gd FkP FkN n γ p p' || H γ (.PropNot p) (.Not p') ||
      -- the negation of an expression whose values are Booleans (`Bl`), as its Boolean negation
      Bl p && H γ (.Not p) (.Not p')
    | .PropAnd ps, .And ps' =>
      plowPs S X H HF Bl Gd FkP FkN n γ ps ps' || H γ (.PropAnd ps) (.And ps')
    | .PropImplies l r, .Implies l' r' =>
      -- the premise has a value either way, where the implication is read as it evaluates
      plowN S X H HF Bl Gd FkP FkN n γ l l' && plowP S X H HF Bl Gd FkP FkN n γ r r' &&
          (X.ne (.Implies l' r') || !evalShape true (.Implies l' r') ||
            plowCs S X H HF Bl Gd FkP FkN n γ [l] [l']) ||
        (match l', r' with
        | .BooleanLiteral true, .Or ps' =>
          plowPs S X H HF Bl Gd FkP FkN n γ [.PropNot l, r] ps' &&
            (X.ne (.Or ps') || plowBs S X H HF Bl Gd FkP FkN n γ [.PropNot l] ps'.dropLast &&
            shapesOk (H γ) [.PropNot l, r] ps')
        | _, _ => false) || H γ (.PropImplies l r) (.Implies l' r')
    -- an implication that holds, as the disjunction of the negation of its premise and of its
    -- conclusion
    | .PropImplies l r, .Or ps' =>
      plowPs S X H HF Bl Gd FkP FkN n γ [.PropNot l, r] ps' &&
        (X.ne (.Or ps') || plowBs S X H HF Bl Gd FkP FkN n γ [.PropNot l] ps'.dropLast &&
        shapesOk (H γ) [.PropNot l, r] ps') || H γ (.PropImplies l r) (.Or ps')
    -- the negation of an implication, as the conjunction of its premise and of the negation of its
    -- conclusion, a proposition or an equality
    | .PropNot (.PropImplies l r), .And [l', r'] =>
      plowP S X H HF Bl Gd FkP FkN n γ l l' &&
        (plowP S X H HF Bl Gd FkP FkN n γ (.PropNot r) r' || (r matches .Equals _ _) && H γ (.Not r) r') ||
        H γ (.PropNot (.PropImplies l r)) (.And [l', r'])
    -- a disjunction that holds: an operand holds, after operands that have values, where the
    -- disjunction is read as it evaluates
    | .PropOr ps, .Or ps' =>
      plowPs S X H HF Bl Gd FkP FkN n γ ps ps' && (X.ne (.Or ps') ||
        plowBs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast &&
        shapesOk (H γ) ps ps') || H γ (.PropOr ps) (.Or ps')
    | .PropOr ps, .Implies (.BooleanLiteral true) (.Or ps') =>
      plowPs S X H HF Bl Gd FkP FkN n γ ps ps' && (X.ne (.Or ps') ||
        plowBs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast &&
        shapesOk (H γ) ps ps') ||
        H γ (.PropOr ps) (.Implies (.BooleanLiteral true) (.Or ps'))
    | .ExtElementOfSet a s, .ElementOfSet a' s' => extMemLow S (X.Γ γ) (FkP γ) a s a' s'
    | .ExtSubsetOf s1 s2, .SubsetOf s1' s2' => extSubLow S (X.Γ γ) (FkP γ) s1 s2 s1' s2'
    -- `true`, which holds whatever the proposition: the query weakens it, such as a quantifier
    -- that the solver drops
    | e, e' => (e' matches .BooleanLiteral true) || H γ e e' ||
      wrapLow X.bq (H γ) Gd (plowP S X H HF Bl Gd FkP FkN n) (plowN S X H HF Bl Gd FkP FkN n) (X.ext γ) γ true e e' ||
      -- the negation of an expression whose values are Booleans (`Bl`), as what its Boolean
      -- negation is lowered to
      match e with
      | .PropNot p => Bl p && H γ (.Not p) e'
      | _ => false) ||
    -- a disjunction or a conjunction that holds, whose operands are nested another way
    (let ps := propParts 1000 true false p
     let qs := queryParts 1000 true p'
     partsDiffer p p' ps qs && plowPs S X H HF Bl Gd FkP FkN n γ ps qs &&
       (X.ne p' || plowBs S X H HF Bl Gd FkP FkN n γ ps.dropLast qs.dropLast &&
       shapesOk (H γ) ps qs)) ||
    (let ps := propParts 1000 false false p
     let qs := queryParts 1000 false p'
     partsDiffer p p' ps qs && plowPs S X H HF Bl Gd FkP FkN n γ ps qs) ||
    -- double negation of a proposition
    match p with
    | .PropNot (.PropNot a) => plowP S X H HF Bl Gd FkP FkN n γ a p'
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
  | n + 1, γ, p, p' =>
    (match p, p' with
    | .ExtEquals a b, .Equals a' b' => extLowN S (X.Γ γ) (FkN γ) a b a' b'
    | .PropNot p, .Not p' => plowP S X H HF Bl Gd FkP FkN n γ p p' || HF γ (.PropNot p) (.Not p') ||
      Bl p && HF γ (.Not p) (.Not p')
    -- a conjunction that doesn't hold: an operand doesn't, after operands that have values, where its
    -- value is read
    | .PropAnd ps, .And ps' => plowNs S X H HF Bl Gd FkP FkN n γ ps ps' &&
      (X.ne (.And ps') || !evalShape false (.And ps') ||
        plowCs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast) ||
      HF γ (.PropAnd ps) (.And ps')
    -- an implication that doesn't hold, as a disjunction of the negation of its premise and of its
    -- conclusion, neither of which holds, or as an implication whose premise holds and whose
    -- conclusion doesn't
    | .PropImplies l r, .Implies l' r' =>
      (match l', r' with
      | .BooleanLiteral true, .Or [l'', r''] =>
        plowN S X H HF Bl Gd FkP FkN n γ (.PropNot l) l'' &&
          plowN S X H HF Bl Gd FkP FkN n γ r r''
      | _, _ => false) ||
      (evalShape true l' && plowP S X H HF Bl Gd FkP FkN n γ l l' &&
        plowN S X H HF Bl Gd FkP FkN n γ r r') ||
      HF γ (.PropImplies l r) (.Implies l' r')
    | .PropImplies l r, .Or [l', r'] =>
      evalShape false l' && evalShape false r' &&
        plowN S X H HF Bl Gd FkP FkN n γ (.PropNot l) l' && plowN S X H HF Bl Gd FkP FkN n γ r r' ||
      HF γ (.PropImplies l r) (.Or [l', r'])
    -- a disjunction that doesn't hold, none of whose operands holds
    | .PropOr ps, .Or ps' => plowNs S X H HF Bl Gd FkP FkN n γ ps ps' || HF γ (.PropOr ps) (.Or ps')
    | .PropOr ps, .Implies (.BooleanLiteral true) (.Or ps') =>
      plowNs S X H HF Bl Gd FkP FkN n γ ps ps' ||
        HF γ (.PropOr ps) (.Implies (.BooleanLiteral true) (.Or ps'))
    | .ExtElementOfSet a s, .ElementOfSet a' s' => extMemLow S (X.Γ γ) (FkN γ) a s a' s'
    | .ExtSubsetOf s1 s2, .SubsetOf s1' s2' => extSubLow S (X.Γ γ) (FkN γ) s1 s2 s1' s2'
    | e, e' => HF γ e e' ||
      wrapLow X.bq (H γ) Gd (plowP S X H HF Bl Gd FkP FkN n) (plowN S X H HF Bl Gd FkP FkN n) (X.ext γ) γ false e e' ||
      match e with
      | .PropNot p => Bl p && HF γ (.Not p) e'
      | _ => false) ||
    -- a disjunction or a conjunction that doesn't hold, whose operands are nested another way
    (let ps := propParts 1000 true false p
     let qs := queryParts 1000 true p'
     partsDiffer p p' ps qs && plowNs S X H HF Bl Gd FkP FkN n γ ps qs) ||
    (let ps := propParts 1000 false false p
     let qs := queryParts 1000 false p'
     partsDiffer p p' ps qs && plowNs S X H HF Bl Gd FkP FkN n γ ps qs &&
       (X.ne p' || !evalShape false p' || plowCs S X H HF Bl Gd FkP FkN n γ ps.dropLast qs.dropLast &&
         qs.all fun e => evalShape true e && evalShape false e)) ||
    -- double negation of a proposition
    match p with
    | .PropNot (.PropNot a) => plowN S X H HF Bl Gd FkP FkN n γ a p'
    | _ => false
/-- `plowN` of each proposition. -/
def plowNs {C : Type} (S : LSig) (X : PCtx C) (H HF : C → Expr → Expr → Bool) (Bl Gd : Expr → Bool)
    (FkP FkN : C → Expr → Expr → LK → Bool) : Nat → C → List Expr → List Expr → Bool
  | n, γ, p :: ps, p' :: ps' => plowN S X H HF Bl Gd FkP FkN n γ p p' && plowNs S X H HF Bl Gd FkP FkN n γ ps ps'
  | _, _, [], [] => true
  | _, _, _, _ => false
/-- Each proposition is lowered to an expression that has a value where the proposition doesn't
hold: one that doesn't hold (`plowN`), or an equality that is read either way (`eqReads`). -/
def plowBs {C : Type} (S : LSig) (X : PCtx C) (H HF : C → Expr → Expr → Bool) (Bl Gd : Expr → Bool)
    (FkP FkN : C → Expr → Expr → LK → Bool) : Nat → C → List Expr → List Expr → Bool
  | n, γ, p :: ps, p' :: ps' => (plowN S X H HF Bl Gd FkP FkN n γ p p' || eqReads S (X.Γ γ) (FkN γ) p p') &&
    plowBs S X H HF Bl Gd FkP FkN n γ ps ps'
  | _, _, [], [] => true
  | _, _, _, _ => false
/-- Each proposition is lowered to an expression that has a value where the proposition holds: one
that holds (`plowP`), or an equality that is read either way (`eqReads`). -/
def plowCs {C : Type} (S : LSig) (X : PCtx C) (H HF : C → Expr → Expr → Bool) (Bl Gd : Expr → Bool)
    (FkP FkN : C → Expr → Expr → LK → Bool) : Nat → C → List Expr → List Expr → Bool
  | n, γ, p :: ps, p' :: ps' => (plowP S X H HF Bl Gd FkP FkN n γ p p' || eqReads S (X.Γ γ) (FkN γ) p p') &&
    plowCs S X H HF Bl Gd FkP FkN n γ ps ps'
  | _, _, [], [] => true
  | _, _, _, _ => false
end



/-- The cases of `plowP` at positive fuel. -/
theorem plowP_succ {S : LSig} {C : Type} {X : PCtx C} {γ : C} {H HF : C → Expr → Expr → Bool} {Bl Gd : Expr → Bool}
    {FkP FkN : C → Expr → Expr → LK → Bool} {n : Nat}
    {p p' : Expr} (h : plowP S X H HF Bl Gd FkP FkN (n + 1) γ p p' = true) :
    (∃ a, p = .PropNot (.PropNot a) ∧ plowP S X H HF Bl Gd FkP FkN n γ a p' = true) ∨
    (∃ N, plowPs S X H HF Bl Gd FkP FkN n γ (propParts N true false p) (queryParts N true p') = true ∧
      (X.ne p' = true ∨
        plowBs S X H HF Bl Gd FkP FkN n γ (propParts N true false p).dropLast (queryParts N true p').dropLast = true ∧
        shapesOk (H γ) (propParts N true false p) (queryParts N true p') = true)) ∨
    (∃ N, plowPs S X H HF Bl Gd FkP FkN n γ (propParts N false false p) (queryParts N false p') = true) ∨
    (∃ a b a' b', p = .ExtEquals a b ∧ p' = .Equals a' b' ∧ extLow S (X.Γ γ) (FkP γ) a b a' b' = true) ∨
    (∃ a a', p = .PropNot a ∧ p' = .Not a' ∧ plowN S X H HF Bl Gd FkP FkN n γ a a' = true) ∨
    (∃ ps ps', p = .PropAnd ps ∧ p' = .And ps' ∧ plowPs S X H HF Bl Gd FkP FkN n γ ps ps' = true) ∨
    (∃ l r l' r', p = .PropImplies l r ∧ p' = .Implies l' r' ∧ plowN S X H HF Bl Gd FkP FkN n γ l l' = true ∧
      plowP S X H HF Bl Gd FkP FkN n γ r r' = true ∧ (X.ne p' = false → evalShape true p' = true →
        plowCs S X H HF Bl Gd FkP FkN n γ [l] [l'] = true)) ∨
    (∃ l r l' r', p = .PropNot (.PropImplies l r) ∧ p' = .And [l', r'] ∧
      plowP S X H HF Bl Gd FkP FkN n γ l l' = true ∧
      (plowP S X H HF Bl Gd FkP FkN n γ (.PropNot r) r' = true ∨
        (∃ a b, r = .Equals a b) ∧ H γ (.Not r) r' = true)) ∨
    (∃ a, p = .PropNot a ∧ Bl a = true ∧ H γ (.Not a) p' = true) ∨
    (∃ ps ps', (p = .PropOr ps ∨ ∃ l r, p = .PropImplies l r ∧ ps = [.PropNot l, r]) ∧ (p' = .Or ps' ∨ p' = .Implies (.BooleanLiteral true) (.Or ps')) ∧
      plowPs S X H HF Bl Gd FkP FkN n γ ps ps' = true ∧
      (X.ne (.Or ps') = true ∨ plowBs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast = true ∧
        shapesOk (H γ) ps ps' = true)) ∨
    (∃ a s a' s', p = .ExtElementOfSet a s ∧ p' = .ElementOfSet a' s' ∧ extMemLow S (X.Γ γ) (FkP γ) a s a' s' = true) ∨
    (∃ s1 s2 s1' s2', p = .ExtSubsetOf s1 s2 ∧ p' = .SubsetOf s1' s2' ∧ extSubLow S (X.Γ γ) (FkP γ) s1 s2 s1' s2' = true) ∨
    p' = .BooleanLiteral true ∨ H γ p p' = true ∨
    wrapLow X.bq (H γ) Gd (plowP S X H HF Bl Gd FkP FkN n) (plowN S X H HF Bl Gd FkP FkN n) (X.ext γ) γ
      true p p' = true := by
  unfold plowP at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  rotate_left
  · split at h
    · exact .inl ⟨_, rfl, h⟩
    · cases h
  refine .inr ?_
  rcases Bool.or_eq_true_iff.mp h with h | h
  rotate_left
  · simp only [Bool.and_eq_true] at h
    exact .inr (.inl ⟨1000, h.2⟩)
  rcases Bool.or_eq_true_iff.mp h with h | h
  rotate_left
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    exact .inl ⟨1000, h.1.2, h.2⟩
  refine .inr (.inr ?_)
  split at h
  · exact .inl ⟨_, _, _, _, rfl, rfl, h⟩
  · next a a' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨hb, h⟩
    · exact .inr (.inl ⟨_, _, rfl, rfl, h⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, hb, h⟩)))))
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact .inr (.inr (.inl ⟨_, _, rfl, rfl, h⟩))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h.1.1, h.1.2, fun hn hs => by
          rcases h.2 with (h2 | h2) | h2
          · rw [hn] at h2; cases h2
          · rw [hs] at h2; cases h2
          · exact h2⟩)))
      · split at h
        · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨h1, h2⟩ := h
          exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
            ⟨_, _, .inr ⟨_, _, rfl, rfl⟩, .inr rfl, h1, h2⟩))))))
        · cases h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨_, _, .inr ⟨_, _, rfl, rfl⟩, .inl rfl, h1, h2⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hl, hr⟩ := h
      refine .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, hl, ?_⟩))))
      rcases hr with hr | ⟨hm, hr⟩
      · exact .inl hr
      · refine .inr ⟨?_, hr⟩
        split at hm <;> simp_all
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, .inl rfl, .inl rfl, h1, h2⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, .inl rfl, .inr rfl, h1, h2⟩))))))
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
    (∃ a, p = .PropNot (.PropNot a) ∧ plowN S X H HF Bl Gd FkP FkN n γ a p' = true) ∨
    (∃ N, plowNs S X H HF Bl Gd FkP FkN n γ (propParts N true false p) (queryParts N true p') = true) ∨
    (∃ N, plowNs S X H HF Bl Gd FkP FkN n γ (propParts N false false p) (queryParts N false p') = true ∧
      (X.ne p' = false → evalShape false p' = true →
        plowCs S X H HF Bl Gd FkP FkN n γ (propParts N false false p).dropLast (queryParts N false p').dropLast = true ∧
        ∀ e ∈ queryParts N false p', evalShape true e = true ∧ evalShape false e = true)) ∨
    (∃ a b a' b', p = .ExtEquals a b ∧ p' = .Equals a' b' ∧ extLowN S (X.Γ γ) (FkN γ) a b a' b' = true) ∨
    (∃ a a', p = .PropNot a ∧ p' = .Not a' ∧ plowP S X H HF Bl Gd FkP FkN n γ a a' = true) ∨
    (∃ ps ps', p = .PropAnd ps ∧ p' = .And ps' ∧ plowNs S X H HF Bl Gd FkP FkN n γ ps ps' = true ∧
      (X.ne (.And ps') = false → evalShape false (.And ps') = true →
        plowCs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast = true)) ∨
    (∃ l r l' r', p = .PropImplies l r ∧ p' = .Implies (.BooleanLiteral true) (.Or [l', r']) ∧
      plowN S X H HF Bl Gd FkP FkN n γ (.PropNot l) l' = true ∧ plowN S X H HF Bl Gd FkP FkN n γ r r' = true) ∨
    (∃ l r l' r', p = .PropImplies l r ∧ p' = .Or [l', r'] ∧ evalShape false l' = true ∧
      evalShape false r' = true ∧
      plowN S X H HF Bl Gd FkP FkN n γ (.PropNot l) l' = true ∧ plowN S X H HF Bl Gd FkP FkN n γ r r' = true) ∨
    (∃ l r l' r', p = .PropImplies l r ∧ p' = .Implies l' r' ∧ evalShape true l' = true ∧
      plowP S X H HF Bl Gd FkP FkN n γ l l' = true ∧ plowN S X H HF Bl Gd FkP FkN n γ r r' = true) ∨
    (∃ ps ps', p = .PropOr ps ∧ (p' = .Or ps' ∨ p' = .Implies (.BooleanLiteral true) (.Or ps')) ∧
      plowNs S X H HF Bl Gd FkP FkN n γ ps ps' = true) ∨
    (∃ a s a' s', p = .ExtElementOfSet a s ∧ p' = .ElementOfSet a' s' ∧ extMemLow S (X.Γ γ) (FkN γ) a s a' s' = true) ∨
    (∃ s1 s2 s1' s2', p = .ExtSubsetOf s1 s2 ∧ p' = .SubsetOf s1' s2' ∧ extSubLow S (X.Γ γ) (FkN γ) s1 s2 s1' s2' = true) ∨
    HF γ p p' = true ∨
    (∃ a, p = .PropNot a ∧ Bl a = true ∧ HF γ (.Not a) p' = true) ∨
    wrapLow X.bq (H γ) Gd (plowP S X H HF Bl Gd FkP FkN n) (plowN S X H HF Bl Gd FkP FkN n) (X.ext γ) γ
      false p p' = true := by
  unfold plowN at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  rotate_left
  · split at h
    · exact .inl ⟨_, rfl, h⟩
    · cases h
  refine .inr ?_
  rcases Bool.or_eq_true_iff.mp h with h | h
  rotate_left
  · simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
    exact .inr (.inl ⟨1000, h.1.2, fun hn hs => h.2.resolve_left (by simp [hs, hn])⟩)
  rcases Bool.or_eq_true_iff.mp h with h | h
  rotate_left
  · simp only [Bool.and_eq_true] at h
    exact .inl ⟨1000, h.2⟩
  refine .inr (.inr ?_)
  split at h
  · exact .inl ⟨_, _, _, _, rfl, rfl, h⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨hb, h⟩
    · exact .inr (.inl ⟨_, _, rfl, rfl, h⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, hb, h⟩))))))))))
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact .inr (.inr (.inl ⟨_, _, rfl, rfl, h1, fun hn ha => h2.resolve_left (by simp [ha, hn])⟩))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h.1, h.2⟩)))
      · cases h
    · simp only [Bool.and_eq_true] at h
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h.1.1, h.1.2, h.2⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | h
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h1, h2, h3, h4⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl, .inl rfl, h⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl, .inr rfl, h⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, h⟩))))))))
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, h.1, h.2⟩))))))))))
      · cases h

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
    (evalShape true l = true ∧ evalShape false l = true) ∧ evalShape true r = true := by
  unfold evalShape at h
  split at h <;> simp_all [evalShape]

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

/-- The value of the conjunction or disjunction (`k`) of `ps`. -/
noncomputable def partsTruth (A : Asm) (G : Graph) (O : Oracle) (P : Program) (f : Int) (env : Env) (k : Bool)
    (ps : List Expr) : Result Bool :=
  if k then ftruth_anyA A G O P f env ps else ftruth_allA A G O P f env ps

theorem partsTruth_append {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {k : Bool} {bs : List Expr} : ∀ {as : List Expr} {c : Bool},
      partsTruth A G O P f env k as = .Ok c →
      partsTruth A G O P f env k (as ++ bs) =
        if c = k then .Ok k else partsTruth A G O P f env k bs
  | [], c, h => by
    cases k <;> simp only [partsTruth, ftruth_anyA, ftruth_allA, Bool.false_eq_true, ite_true, ite_false,
      Result.Ok.injEq] at h <;> subst h <;> simp
  | a :: as, c, h => by
    have ih := @partsTruth_append A G O P f env k bs as c
    cases k <;> simp only [partsTruth, List.cons_append, Bool.false_eq_true, ite_true, ite_false] at h ih ⊢
    · rw [ftruth_allA] at h ⊢
      split at h
      · next b hb =>
        cases b
        · simp only [Bool.false_eq_true, dite_false, Result.Ok.injEq] at h
          subst h; simp
        · simp only [dite_true] at h
          simp only [dite_true]
          exact ih h
      · cases h
      · cases h
    · rw [ftruth_anyA] at h ⊢
      split at h
      · next b hb =>
        cases b
        · simp only [Bool.false_eq_true, dite_false] at h
          simp only [Bool.false_eq_true, dite_false]
          exact ih h
        · simp only [dite_true, Result.Ok.injEq] at h
          subst h; simp
      · cases h
      · cases h

theorem partsTruth_one {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {k neg : Bool} {e : Expr} {b : Bool} (h : ftruthA A G O P f env e = .Ok b) :
    partsTruth A G O P f env k [negIf neg e] = .Ok (b != neg) := by
  have h' : ftruthA A G O P f env (negIf neg e) = .Ok (b != neg) := by
    cases neg
    · simpa [negIf] using h
    · simp only [negIf, ite_true]; rw [ftruthA, h]; simp
  cases k <;> simp only [partsTruth, Bool.false_eq_true, ite_true, ite_false]
  · rw [ftruth_allA, h', ftruth_allA]; cases (b != neg) <;> simp
  · rw [ftruth_anyA, h', ftruth_anyA]; cases (b != neg) <;> simp

/-- The operands of a proposition, negated or not, have its truth. -/
theorem propParts_truth {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ (n : Nat) {k neg : Bool} {e : Expr} {b : Bool}, ftruthA A G O P f env e = .Ok b →
      partsTruth A G O P f env k (propParts n k neg e) = .Ok (b != neg)
  | 0, _, _, _, _, h => by rw [propParts]; exact partsTruth_one h
  | n + 1, k, neg, e, b, h => by
    have hL : ∀ (ps : List Expr) (b : Bool), partsTruth A G O P f env (k != neg) ps = .Ok b →
        partsTruth A G O P f env k (ps.flatMap (propParts n k neg)) = .Ok (b != neg) := by
      intro ps
      induction ps with
      | nil =>
        intro b h
        cases k <;> cases neg <;> simp_all [partsTruth, ftruth_anyA, ftruth_allA]
      | cons p ps ihl =>
        intro b h
        have h1 : ∃ c, ftruthA A G O P f env p = .Ok c ∧
            if c = (k != neg) then b = c else partsTruth A G O P f env (k != neg) ps = .Ok b := by
          cases hkn : (k != neg) <;> rw [hkn] at h <;>
            simp only [partsTruth, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;>
            [rw [ftruth_allA] at h; rw [ftruth_anyA] at h] <;> split at h
          case h_1 c hc | h_1 c hc => cases c <;> simp_all
          all_goals cases h
        obtain ⟨c, hc, h2⟩ := h1
        rw [List.flatMap_cons, partsTruth_append (propParts_truth n (k := k) (neg := neg) hc)]
        split at h2
        · next hck => subst h2; subst hck; cases k <;> cases neg <;> simp
        · next hck =>
          rw [ite_eq_right (by revert hck; cases c <;> cases k <;> cases neg <;> simp)]
          exact ihl b h2
    unfold propParts
    split
    · next ps =>
      split
      · next hkn => exact hL ps b (by rw [hkn]; rw [ftruthA] at h; simpa [partsTruth] using h)
      · exact partsTruth_one h
    · next ps =>
      split
      · next hkn =>
        refine hL ps b ?_
        have : (k != neg) = false := by revert hkn; cases k <;> cases neg <;> simp
        rw [this]; rw [ftruthA] at h; simpa [partsTruth] using h
      · exact partsTruth_one h
    · next l r =>
      split
      · next hkn =>
        rw [ftruthA] at h
        split at h
        · next c hc =>
          rw [partsTruth_append (propParts_truth n (k := k) (neg := !neg) hc)]
          cases c
          · simp only [Bool.false_eq_true, dite_false, Result.Ok.injEq] at h
            subst h; revert hkn; cases k <;> cases neg <;> simp
          · simp only [dite_true] at h
            rw [ite_eq_right (by revert hkn; cases k <;> cases neg <;> simp)]
            exact propParts_truth n h
        · cases h
        · cases h
      · exact partsTruth_one h
    · next a =>
      rw [ftruthA] at h
      split at h
      · next c hc =>
        rw [propParts_truth n (k := k) (neg := !neg) hc]
        simp only [Result.Ok.injEq] at h
        subst h; cases c <;> cases neg <;> rfl
      · cases h
      · cases h
    · exact partsTruth_one h

/-- The operands of an expression of the query compare no function values where it doesn't. -/
theorem queryParts_fnEq {D : List Data} {Sq : List Sig} {Γq : List (Id × Ty)} :
    ∀ (n : Nat) {k : Bool} {e : Expr}, hasFnEq D Sq Γq e = false →
      ∀ q ∈ queryParts n k e, hasFnEq D Sq Γq q = false
  | 0, _, _, h, q, hq => by simp only [queryParts, List.mem_singleton] at hq; exact hq ▸ h
  | n + 1, k, e, h, q, hq => by
    unfold queryParts at hq
    split at hq <;> (try split at hq)
    all_goals first
      | (obtain rfl := List.mem_singleton.mp hq; exact h)
      | (obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
         exact queryParts_fnEq n (hasFnEq_or (by simpa [hasFnEq] using h) a ha) q hq)
      | exact queryParts_fnEq n (by simpa [hasFnEq] using h) q hq

/-- The operands of a disjunction whose value follows where it is false, or of a conjunction whose
value follows where it is true, are of that shape. -/
theorem queryParts_shape : ∀ (n : Nat) {k : Bool} {e : Expr}, evalShape (!k) e = true →
      ∀ q ∈ queryParts n k e, evalShape (!k) q = true
  | 0, _, _, h, q, hq => by simp only [queryParts, List.mem_singleton] at hq; exact hq ▸ h
  | n + 1, k, e, h, q, hq => by
    unfold queryParts at hq
    cases k
    all_goals
      split at hq <;> (try simp only [Bool.false_eq_true, ite_true, ite_false] at hq)
    all_goals first
      | (obtain rfl := List.mem_singleton.mp hq; exact h)
      | (obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
         exact queryParts_shape n (k := true) (evalShape_or h a ha) q hq)
      | (obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
         exact queryParts_shape n (k := false) (evalShape_and h a ha) q hq)
      | exact queryParts_shape n (k := true) (evalShape_impliesN h) q hq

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

theorem feval_or_append {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} {bs : List Expr} :
    ∀ {as : List Expr} {c : Bool}, feval_or G O P m env (as ++ bs) = .Ok (.BoolV c) →
      feval_or G O P m env as = .Ok (.BoolV true) ∧ c = true ∨
        feval_or G O P m env as = .Ok (.BoolV false) ∧ feval_or G O P m env bs = .Ok (.BoolV c)
  | [], c, h => .inr ⟨by rw [feval_orA], h⟩
  | a :: as, c, h => by
    rw [List.cons_append, feval_orA] at h
    rw [feval_orA]
    split at h
    · next b hb =>
      cases b
      · simp only [Bool.false_eq_true, dite_false] at h ⊢
        exact feval_or_append h
      · simp only [dite_true, Result.Ok.injEq, Value.BoolV.injEq] at h
        exact .inl ⟨by simp, h.symm⟩
    · cases h
    · cases h

theorem feval_and_append {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} {bs : List Expr} :
    ∀ {as : List Expr} {c : Bool}, feval_and G O P m env (as ++ bs) = .Ok (.BoolV c) →
      feval_and G O P m env as = .Ok (.BoolV false) ∧ c = false ∨
        feval_and G O P m env as = .Ok (.BoolV true) ∧ feval_and G O P m env bs = .Ok (.BoolV c)
  | [], c, h => .inr ⟨by rw [feval_andA], h⟩
  | a :: as, c, h => by
    rw [List.cons_append, feval_andA] at h
    rw [feval_andA]
    split at h
    · next b hb =>
      cases b
      · simp only [Bool.false_eq_true, dite_false, Result.Ok.injEq, Value.BoolV.injEq] at h
        exact .inl ⟨by simp, h.symm⟩
      · simp only [dite_true] at h ⊢
        exact feval_and_append h
    · cases h
    · cases h

theorem feval_or_one {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} {e : Expr} {c : Bool}
    (h : feval_or G O P m env [e] = .Ok (.BoolV c)) : feval G O P m env e = .Ok (.BoolV c) := by
  rw [feval_orA] at h
  split at h
  · next b hb =>
    rw [feval_orA] at h
    rw [feval_boolA] at hb
    split at hb
    · next v hv =>
      cases v <;> cases hb
      rw [hv]; cases b <;> simpa using h
    · cases hb
    · cases hb
  · cases h
  · cases h

/-- The only conjunct of a conjunction that has a Boolean value has it. -/
theorem feval_and_one {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {e : Expr} {b : Bool} (h : feval_andA As G O Q fuel env [e] = .Ok (.BoolV b)) :
    fevalA As G O Q fuel env e = .Ok (.BoolV b) := by
  simp only [feval_andA, feval_boolA] at h
  cases hv : fevalA As G O Q fuel env e with
  | Ok v =>
    rw [hv] at h
    cases v <;> simp only [reduceCtorEq] at h
    split at h <;> simp_all
  | _ => rw [hv] at h; simp at h

/-- An expression of the query has the value of the disjunction of its operands. -/
theorem queryParts_or {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} :
    ∀ (n : Nat) {e : Expr} {c : Bool}, feval_or G O P m env (queryParts n true e) = .Ok (.BoolV c) →
      feval G O P m env e = .Ok (.BoolV c)
  | 0, _, _, h => feval_or_one h
  | n + 1, e, c, h => by
    have hL : ∀ (es : List Expr) (c : Bool),
        feval_or G O P m env (es.flatMap (queryParts n true)) = .Ok (.BoolV c) →
          feval_or G O P m env es = .Ok (.BoolV c) := by
      intro es
      induction es with
      | nil => exact fun _ h => h
      | cons a es ih =>
        intro c h
        rw [List.flatMap_cons] at h
        rw [feval_orA]
        rcases feval_or_append h with ⟨h1, rfl⟩ | ⟨h1, h2⟩
        · simp only [feval_boolA, queryParts_or n h1, dite_true]
        · simp only [feval_boolA, queryParts_or n h1, Bool.false_eq_true, dite_false]
          exact ih c h2
    unfold queryParts at h
    split at h <;> try simp only [ite_true] at h
    · rw [fevalA]; exact hL _ c h
    · exact feval_or_one h
    · exact feval_implies_true (queryParts_or n h)
    · exact feval_or_one h

/-- An expression of the query has the value of the conjunction of its operands. -/
theorem queryParts_and {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} :
    ∀ (n : Nat) {e : Expr} {c : Bool}, feval_and G O P m env (queryParts n false e) = .Ok (.BoolV c) →
      feval G O P m env e = .Ok (.BoolV c)
  | 0, _, _, h => feval_and_one h
  | n + 1, e, c, h => by
    have hL : ∀ (es : List Expr) (c : Bool),
        feval_and G O P m env (es.flatMap (queryParts n false)) = .Ok (.BoolV c) →
          feval_and G O P m env es = .Ok (.BoolV c) := by
      intro es
      induction es with
      | nil => exact fun _ h => h
      | cons a es ih =>
        intro c h
        rw [List.flatMap_cons] at h
        rw [feval_andA]
        rcases feval_and_append h with ⟨h1, rfl⟩ | ⟨h1, h2⟩
        · simp only [feval_boolA, queryParts_and n h1, Bool.false_eq_true, dite_false]
        · simp only [feval_boolA, queryParts_and n h1, dite_true]
          exact ih c h2
    unfold queryParts at h
    split at h <;> try simp only [Bool.false_eq_true, ite_false] at h
    · exact feval_and_one h
    · rw [fevalA]; exact hL _ c h
    · exact feval_and_one h
    · exact feval_and_one h

theorem QH_orParts {m : Int} : ∀ (n : Nat) {e q : Expr}, q ∈ queryParts n true e →
    QH G O Pq D Sq m Γq env' q → QH G O Pq D Sq m Γq env' e
  | 0, _, _, hq, h => by simp only [queryParts, List.mem_singleton] at hq; exact hq ▸ h
  | n + 1, _, _, hq, h => by
    unfold queryParts at hq
    split at hq <;> try simp only [ite_true] at hq
    · obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
      exact .or ha (QH_orParts n hq h)
    · exact List.mem_singleton.mp hq ▸ h
    · exact .impR (QH_orParts n hq h)
    · exact List.mem_singleton.mp hq ▸ h

theorem QF_orParts {m : Int} : ∀ (n : Nat) {e : Expr},
    (∀ q ∈ queryParts n true e, QF G O Pq D Sq m Γq env' q) → QF G O Pq D Sq m Γq env' e
  | 0, _, h => h _ (by simp [queryParts])
  | n + 1, _, h => by
    unfold queryParts at h
    split at h <;> try simp only [ite_true] at h
    · exact .or fun a ha => QF_orParts n fun q hq => h q (List.mem_flatMap.mpr ⟨a, ha, hq⟩)
    · exact h _ (List.mem_singleton.mpr rfl)
    · exact .imp (.bool (by rw [fevalA])) (QF_orParts n h)
    · exact h _ (List.mem_singleton.mpr rfl)

theorem QH_andParts {m : Int} : ∀ (n : Nat) {e : Expr},
    (∀ q ∈ queryParts n false e, QH G O Pq D Sq m Γq env' q) → QH G O Pq D Sq m Γq env' e
  | 0, _, h => h _ (by simp [queryParts])
  | n + 1, _, h => by
    unfold queryParts at h
    split at h <;> try simp only [Bool.false_eq_true, ite_false] at h
    · exact h _ (List.mem_singleton.mpr rfl)
    · exact .and fun a ha => QH_andParts n fun q hq => h q (List.mem_flatMap.mpr ⟨a, ha, hq⟩)
    · exact h _ (List.mem_singleton.mpr rfl)
    · exact h _ (List.mem_singleton.mpr rfl)

theorem QF_andParts {m : Int} : ∀ (n : Nat) {e q : Expr}, q ∈ queryParts n false e →
    QF G O Pq D Sq m Γq env' q → QF G O Pq D Sq m Γq env' e
  | 0, _, _, hq, h => by simp only [queryParts, List.mem_singleton] at hq; exact hq ▸ h
  | n + 1, _, _, hq, h => by
    unfold queryParts at hq
    split at hq <;> try simp only [Bool.false_eq_true, ite_false] at hq
    · exact List.mem_singleton.mp hq ▸ h
    · obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
      exact .and ha (QF_andParts n hq h)
    · exact List.mem_singleton.mp hq ▸ h
    · exact List.mem_singleton.mp hq ▸ h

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

/-- A double negation of a proposition has the truth of the proposition. -/
theorem ftruth_propNot_propNot {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int}
    {env : Env} {a : Expr} {r : Bool}
    (h : ftruthA A G O P f env (.PropNot (.PropNot a)) = .Ok r) :
    ftruthA A G O P f env a = .Ok r := by
  rw [ftruthA] at h
  split at h
  · next b hb =>
    rw [ftruthA] at hb
    split at hb
    · next c hc =>
      cases hb; cases h; simpa using hc
    · cases hb
    · cases hb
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

/-- The oracle answers the extensional equality of `v` and `w` with `b`, which it determines or that
is well-founded: what `ftruth` gives of an extensional equality that it decides. -/
def ExtAns (O : Oracle) (P : Program) (v w : Value) (b : Bool) : Prop :=
  O.ext_equal P v w = b ∧
    (O.Det (.ext_equal P v w) (O.ext_equal P v w) ∨ O.WFC (.ext_equal P v w))

/-- An extensional equality that `ftruth` decides: its operands evaluate, and it holds as the
oracle's answer of their values, which it determines or that is well-founded. -/
theorem ftruth_extEqualsA {A : Asm} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {a b : Expr} {r : Bool}
    (h : ftruthA A Gs O P f env (.ExtEquals a b) = .Ok r) :
    ∃ x y, fevalA A Gs O P f env a = .Ok x ∧ fevalA A Gs O P f env b = .Ok y ∧
      ExtAns O P x y r := by
  rw [ftruthA] at h
  split at h
  · next x hx =>
    split at h
    · next y hy =>
      split at h
      · next hd => cases h; exact ⟨x, y, hx, hy, rfl, hd⟩
      · cases h
    · cases h
    · cases h
  · cases h
  · cases h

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

theorem extMemLow_eval {A : Asm} {f : Int} {r : Bool} {Fk : Expr → Expr → LK → Bool}
    (hL : ∀ e e' k, Fk e e' k = true → ∀ v, fevalA A Gs O P f env e = .Ok v →
      ∃ v', Rel k v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
    (hMem : ∀ k a a' v v' A xs s' m, Fk a a' k = true → Rel k v v' →
      Rel (.mset none k) (.SetV A xs) s' → ∃ A' xs', s' = .SetV A' xs' ∧
        (ext_member O P xs v = r → O.set_contains Pq m xs' v' = .Ok r))
    {a s a' s' : Expr} (hq : extMemLow S Γ Fk a s a' s' = true)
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
  rw [hc hex]

theorem extSubLow_eval {A : Asm} {f : Int} {r : Bool} {Fk : Expr → Expr → LK → Bool}
    (hL : ∀ e e' k, Fk e e' k = true → ∀ v, fevalA A Gs O P f env e = .Ok v →
      ∃ v', Rel k v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
    (hSub : ∀ k a a' A xs s' B ys t' m, Fk a a' (.mset none k) = true →
      Rel (.mset none k) (.SetV A xs) s' → Rel (.mset none k) (.SetV B ys) t' →
      ∃ A' xs' B' ys', s' = .SetV A' xs' ∧ t' = .SetV B' ys' ∧
        (ext_subset O P xs ys = r → O.subset Pq m xs' ys' = .Ok r))
    {s1 s2 s1' s2' : Expr} (hq : extSubLow S Γ Fk s1 s2 s1' s2' = true)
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
  rw [hc hsub]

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

/-- An implication whose premise doesn't hold is true. -/
theorem feval_implies_falseL {m : Int} {a b : Expr} (h : feval G O Pq m env' a = .Ok (.BoolV false)) :
    feval G O Pq m env' (.Implies a b) = .Ok (.BoolV true) := by
  rw [fevalA]
  simp only [feval_boolA, h]
  rfl

theorem ph_implies {m : Int} {g b : Expr} (hg : feval G O Pq m env' g = .Ok (.BoolV true))
    (h : PH O G Pq D Sq Γq env' m b) : PH O G Pq D Sq Γq env' m (.Implies g b) :=
  ⟨.impR h.1, fun hf hs => by
    simp only [hasFnEq, Bool.or_eq_false_iff] at hf
    exact feval_implies_ok hg (h.2 hf.2 (evalShape_implies hs).2)⟩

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
        · next q b =>
          -- an assumed proposition whose truth the condition of the query entails
          simp only [Bool.and_eq_true] at h
          obtain ⟨hq, hr⟩ := h
          obtain ⟨hqt, hb⟩ := ftruth_propAssume hO hAL hh
          obtain ⟨Ng, hNg⟩ := hBA q g' hq hqt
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
  -- how values are related to those of the query, where an equality holds, and where it doesn't
  {RelE : Bool → LK → Value → Value → Prop}
  -- the lowering of function values relates their values
  (hL : ∀ γ env, Inv γ env → ∀ neg e e' k, (if neg then FkN γ e e' k else FkP γ e e' k) = true →
    ∀ v, fevalA A Gs O P f env e = .Ok v →
      ∃ v', RelE neg k v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
  -- Boolean expressions that hold are lowered to expressions that are true
  (hB : ∀ γ env, Inv γ env → ∀ e e', H γ e e' = true →
    ftruthA A Gs O P f env e = .Ok true →
      ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok (.BoolV true))
  -- and so are the propositions that an assumption says hold
  (hBA : ∀ γ env, Inv γ env → ∀ e e', H γ e e' = true → A.as env e = some true →
    ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok (.BoolV true))
  -- function values of one kind that are extensionally equal are lowered to an equality that
  -- holds
  (hEqP : ∀ γ k v w v' w' a b a' b' m, FkP γ a a' k = true → FkP γ b b' k = true →
    RelE false k v v' → RelE false k w w' → ExtAns O P v w true → feval G O Pq m env' a' = .Ok v' →
    feval G O Pq m env' b' = .Ok w' → PH O G Pq D Sq Γq env' m (.Equals a' b'))
  -- function values that are not are lowered to one that doesn't
  (hEqN : ∀ γ k k' v w v' w' a b a' b' m, FkN γ a a' k = true → FkN γ b b' k' = true →
    extCompat k k' = true →
    RelE true k v v' → RelE true k' w w' → ExtAns O P v w false →
    feval G O Pq m env' a' = .Ok v' →
    feval G O Pq m env' b' = .Ok w' → NF O G Pq D Sq Γq env' m (.Equals a' b'))
  -- function values read as codes are lowered to integers
  (hCode : ∀ g v v', RelE true (.code g) v v' → ∃ j, v' = .IntV j)
  -- the expressions of `Bl` evaluate to Booleans
  (hBl : ∀ env, ∀ e, Bl e = true → ∀ v, fevalA A Gs O P f env e = .Ok v → ∃ c, v = .BoolV c)
  -- what doesn't hold otherwise is lowered to what doesn't hold
  (hHF : ∀ γ env, Inv γ env → ∀ e e', HF γ e e' = true → ftruthA A Gs O P f env e = .Ok false →
    ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m e')
  (hO : O.Sound)
  -- extensional memberships and inclusions of what is lowered that hold, or don't, are those of the query
  (hMem : ∀ neg γ k a a' v v' A xs s' m, (if neg then FkN γ a a' k else FkP γ a a' k) = true →
    RelE neg k v v' → RelE neg (.mset none k) (.SetV A xs) s' → ∃ A' xs', s' = .SetV A' xs' ∧
      (ext_member O P xs v = !neg → O.set_contains Pq m xs' v' = .Ok (!neg)))
  (hSub : ∀ neg γ k a a' A xs s' B ys t' m,
    (if neg then FkN γ a a' (.mset none k) else FkP γ a a' (.mset none k)) = true →
    RelE neg (.mset none k) (.SetV A xs) s' → RelE neg (.mset none k) (.SetV B ys) t' →
    ∃ A' xs' B' ys', s' = .SetV A' xs' ∧ t' = .SetV B' ys' ∧
      (ext_subset O P xs ys = !neg → O.subset Pq m xs' ys' = .Ok (!neg)))
  -- propositions under assumptions and bindings are read in what they capture
  (hAL : Inox.FLocal.ALocal A)
  -- the conditions of assumptions of the query that `Gd` accepts are true
  (hGd : ∀ g', Gd g' = true → ∃ N, ∀ m, N ≤ m → feval G O Pq m env' g' = .Ok (.BoolV true))
  -- the context of a binding is that of the environment that binds the variable to its value
  (hExt : ∀ γ env x v γ' w, Inv γ env → X.ext γ x v = some γ' →
    fevalA A Gs O P f env v = .Ok w → Inv γ' (env_bind env x w))
  -- the expressions of `bq` are of the type of the Booleans
  (hX : ∀ e, X.bq e = true → tyE D Sq Γq e = .BooleanType)
  -- those of `ne` have an equality of function values, or the failure of an application of one
  (hNe : ∀ e, X.ne e = true → hasFnEq D Sq Γq e = true)
include hL hB hBA hEqP hEqN hCode hBl hHF hO hMem hSub hAL hGd hExt hX hNe

omit hB hBA hEqP hEqN hBl hHF hMem hSub hAL hGd hExt hX hNe in
/-- What `eqReads` accepts evaluates to a Boolean where the proposition is decided. -/
theorem eqReads_eval {γ : C} {env : Env} (hI : Inv γ env) : ∀ {p p' : Expr} {b : Bool},
    eqReads S (X.Γ γ) (FkN γ) p p' = true → ftruthA A Gs O P f env p = .Ok b →
      ∃ N, ∀ m, N ≤ m → ∃ c, feval G O Pq m env' p' = .Ok (.BoolV c)
  | p, p', b, h, hh => by
    unfold eqReads at h
    split at h
    · next p p' =>
      rw [ftruthA] at hh
      split at hh
      · next c hc =>
        obtain ⟨N, hN⟩ := eqReads_eval hI h hc
        refine ⟨N, fun m hm => ?_⟩
        obtain ⟨c, hc⟩ := hN m hm
        exact ⟨!c, by simp only [fevalA, feval_boolA, hc]⟩
      · cases hh
      · cases hh
    · next a b a' b' =>
      split at h
      · next g g' _ _ =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨x, y, hx, hy, -⟩ := ftruth_extEquals hh
        obtain ⟨x', hx', N1, h1⟩ := hL γ env hI true a a' _ (by simpa using h.1) x hx
        obtain ⟨y', hy', N2, h2⟩ := hL γ env hI true b b' _ (by simpa using h.2) y hy
        obtain ⟨i, rfl⟩ := hCode _ _ _ hx'
        obtain ⟨j, rfl⟩ := hCode _ _ _ hy'
        refine ⟨max N1 N2, fun m hm => ?_⟩
        simp only [fevalA, h1 m (le_trans (le_max_left _ _) hm),
          h2 m (le_trans (le_max_right _ _) hm), hO.value_eq]
        exact ⟨_, rfl⟩
      · cases h
    · cases h
  termination_by p => sizeOf p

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
    have hRd := fun {p p' : Expr} {b : Bool} => eqReads_eval (S := S) (X := X) (FkN := FkN) (G := G)
      (Pq := Pq) (env' := env') hL hCode hO hInv (p := p) (p' := p') (b := b)
    have hL := hL γ env hInv
    have hB' := hB γ env hInv
    have hBl := hBl env
    have hHF := hHF γ env hInv
    have hEqP := hEqP γ
    have hEqN := hEqN γ
    -- a disjunction that holds has an operand that holds, after operands that don't
    have hOr : ∀ ps ps', plowPs S X H HF Bl Gd FkP FkN n γ ps ps' = true →
        plowBs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast = true →
        shapesOk (H γ) ps ps' = true →
        ftruth_anyA A Gs O P f env ps = .Ok true →
        ∃ N, ∀ m, N ≤ m → (∃ e ∈ ps', PH O G Pq D Sq Γq env' m e) ∧
          ((∀ e ∈ ps', hasFnEq D Sq Γq e = false) → feval_or G O Pq m env' ps' = .Ok (.BoolV true)) := by
      intro ps
      induction ps with
      | nil => intro ps' _ _ _ hh; rw [ftruth_anyA] at hh; cases hh
      | cons p ps ihl =>
        intro ps' hP0 hN0 hS0 hh
        cases ps' with
        | nil => simp [plowPs] at hP0
        | cons p' ps' =>
          simp only [plowPs, Bool.and_eq_true] at hP0
          simp only [shapesOk, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at hS0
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
                  simp only [List.dropLast_cons_cons, plowBs, Bool.and_eq_true, Bool.or_eq_true] at hN0
                  have h1 : ∃ N1, ∀ m, N1 ≤ m → hasFnEq D Sq Γq p' = false → evalShape false p' = true →
                      ∃ c, feval G O Pq m env' p' = .Ok (.BoolV c) := by
                    rcases hN0.1 with hp | hp
                    · obtain ⟨N1, h1⟩ := ihN p p' hp hb
                      exact ⟨N1, fun m hm hf hs => ⟨_, (h1 m hm).2 hf hs⟩⟩
                    · obtain ⟨N1, h1⟩ := hRd hp hb
                      exact ⟨N1, fun m hm _ _ => h1 m hm⟩
                  obtain ⟨N1, h1⟩ := h1
                  obtain ⟨N2, h2⟩ := ihl (q' :: qs') hP0.2 hN0.2 hS0.2 hh
                  refine ⟨max N1 N2, fun m hm => ⟨?_, fun hs => ?_⟩⟩
                  · obtain ⟨e, he, h3⟩ := (h2 m (le_trans (le_max_right _ _) hm)).1
                    exact ⟨e, List.mem_cons_of_mem _ he, h3⟩
                  · obtain ⟨c, h4⟩ := h1 m (le_trans (le_max_left _ _) hm)
                      (hs p' List.mem_cons_self) hS0.1.2
                    rw [feval_orA]
                    cases c with
                    | true => simp only [feval_boolA, h4, dite_true]
                    | false =>
                    simp only [feval_boolA, h4, Bool.false_eq_true, dite_false]
                    exact (h2 m (le_trans (le_max_right _ _) hm)).2
                      fun e he => hs e (List.mem_cons_of_mem _ he)
            · obtain ⟨N1, h1⟩ := ihP p p' hP0.1 hb
              have h2 : ∃ N2, ∀ m, N2 ≤ m → hasFnEq D Sq Γq p' = false →
                  feval G O Pq m env' p' = .Ok (.BoolV true) := by
                rcases hS0.1.1 with hs | hs
                · exact ⟨N1, fun m hm hf => (h1 m hm).2 hf hs⟩
                · obtain ⟨N2, h2⟩ := hB' _ _ hs hb
                  exact ⟨N2, fun m hm _ => h2 m hm⟩
              obtain ⟨N2, h2⟩ := h2
              refine ⟨max N1 N2, fun m hm => ⟨⟨p', List.mem_cons_self, h1 m (le_trans (le_max_left _ _) hm)⟩,
                fun hs => ?_⟩⟩
              have h4 := h2 m (le_trans (le_max_right _ _) hm) (hs p' List.mem_cons_self)
              rw [feval_orA]
              simp only [feval_boolA, h4, dite_true]
          · cases hh
          · cases hh
    -- which one doesn't matter in the reading of the bridge
    have hAny : ∀ ps ps', plowPs S X H HF Bl Gd FkP FkN n γ ps ps' = true →
        ftruth_anyA A Gs O P f env ps = .Ok true →
        ∃ N, ∀ m, N ≤ m → ∃ e ∈ ps', PH O G Pq D Sq Γq env' m e := by
      intro ps
      induction ps with
      | nil => intro ps' _ hh; rw [ftruth_anyA] at hh; cases hh
      | cons p ps ihl =>
        intro ps' hP0 hh
        cases ps' with
        | nil => simp [plowPs] at hP0
        | cons p' ps' =>
          simp only [plowPs, Bool.and_eq_true] at hP0
          rw [ftruth_anyA] at hh
          split at hh
          · next b hb =>
            cases b
            · simp only [Bool.false_eq_true, dite_false] at hh
              obtain ⟨N, hN⟩ := ihl ps' hP0.2 hh
              exact ⟨N, fun m hm => let ⟨e, he, h⟩ := hN m hm; ⟨e, List.mem_cons_of_mem _ he, h⟩⟩
            · obtain ⟨N, hN⟩ := ihP p p' hP0.1 hb
              exact ⟨N, fun m hm => ⟨p', List.mem_cons_self, hN m hm⟩⟩
          · cases hh
          · cases hh
    -- a conjunction that doesn't hold has an operand that doesn't, after operands that do
    have hAnd : ∀ ps ps', plowNs S X H HF Bl Gd FkP FkN n γ ps ps' = true →
        plowCs S X H HF Bl Gd FkP FkN n γ ps.dropLast ps'.dropLast = true →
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
                  simp only [List.dropLast_cons_cons, plowCs, Bool.and_eq_true, Bool.or_eq_true] at hP0
                  have h1 : ∃ N1, ∀ m, N1 ≤ m → hasFnEq D Sq Γq p' = false → evalShape true p' = true →
                      ∃ c, feval G O Pq m env' p' = .Ok (.BoolV c) := by
                    rcases hP0.1 with hp | hp
                    · obtain ⟨N1, h1⟩ := ihP p p' hp hb
                      exact ⟨N1, fun m hm hf hs => ⟨_, (h1 m hm).2 hf hs⟩⟩
                    · obtain ⟨N1, h1⟩ := hRd hp hb
                      exact ⟨N1, fun m hm _ _ => h1 m hm⟩
                  obtain ⟨N1, h1⟩ := h1
                  obtain ⟨N2, h2⟩ := ihl (q' :: qs') hN0.2 hP0.2 hh
                  refine ⟨max N1 N2, fun m hm hs => ?_⟩
                  obtain ⟨c, h4⟩ := h1 m (le_trans (le_max_left _ _) hm)
                    (hs p' List.mem_cons_self).1 (hs p' List.mem_cons_self).2.2
                  rw [feval_andA]
                  cases c with
                  | false => simp only [feval_boolA, h4, Bool.false_eq_true, dite_false]
                  | true =>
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
      rcases plowP_succ h with ⟨a, rfl, hq⟩ | ⟨k, hP0, hN0⟩ | ⟨k, hP0⟩ | ⟨a, b, a', b', rfl, rfl, hq⟩ | ⟨a, a', rfl, rfl, hq⟩ |
        ⟨ps, ps', rfl, rfl, hq⟩ | ⟨l, r, l', r', rfl, rfl, hl, hr, hv⟩ |
        ⟨l, r, l', r', rfl, rfl, hl, hr⟩ | ⟨a, rfl, hbl, hq⟩ |
        ⟨ps, ps', hp, hp', hP0, hN0⟩ | ⟨a, s, a', s', rfl, rfl, hq⟩ |
        ⟨s1, s2, s1', s2', rfl, rfl, hq⟩ | rfl | hq | hq
      · -- a double negation
        exact ihP a p' hq (ftruth_propNot_propNot hh)
      · -- a disjunction that holds, whose operands are nested another way
        have hh : ftruth_anyA A Gs O P f env (propParts k true false p) = .Ok true := by
          simpa [partsTruth] using propParts_truth k (k := true) (neg := false) hh
        rcases hN0 with hne | ⟨hN0, hsh⟩
        · obtain ⟨N, hN⟩ := hAny _ _ hP0 hh
          refine ⟨N, fun m hm => ?_⟩
          obtain ⟨e, he, h3⟩ := hN m hm
          exact ⟨QH_orParts k he h3.1, fun hf _ => by rw [hNe _ hne] at hf; cases hf⟩
        obtain ⟨N, hN⟩ := hOr _ _ hP0 hN0 hsh hh
        refine ⟨N, fun m hm => ?_⟩
        obtain ⟨e, he, h3⟩ := (hN m hm).1
        exact ⟨QH_orParts k he h3.1, fun hf _ => queryParts_or k ((hN m hm).2 fun e he =>
          queryParts_fnEq k hf e he)⟩
      · -- a conjunction that holds, whose operands are nested another way
        have hh : ftruth_allA A Gs O P f env (propParts k false false p) = .Ok true := by
          simpa [partsTruth] using propParts_truth k (k := false) (neg := false) hh
        obtain ⟨N, hN⟩ := ihPs _ _ hP0 hh
        exact ⟨N, fun m hm => ⟨QH_andParts k fun e he => (hN m hm e he).1, fun h1 h2 =>
          queryParts_and k (feval_and_all fun e he =>
            (hN m hm e he).2 (queryParts_fnEq k h1 e he) (queryParts_shape k (k := false) h2 e he))⟩⟩
      · -- an extensional equality that holds
        obtain ⟨k, -, hq⟩ := List.any_eq_true.mp hq
        obtain ⟨hf, hf'⟩ := Bool.and_eq_true_iff.mp hq
        obtain ⟨x, y, hx, hy, hxy⟩ := ftruth_extEqualsA hh
        obtain ⟨x', hx', N1, h1⟩ := hL false a a' k hf x hx
        obtain ⟨y', hy', N2, h2⟩ := hL false b b' k hf' y hy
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
            refine ⟨N, fun m hm => ⟨.impL (hN m hm).1, fun h1 h2 => ?_⟩⟩
            simp only [hasFnEq, Bool.or_eq_false_iff] at h1
            exact feval_implies_falseL ((hN m hm).2 h1.1 (evalShape_implies h2).1.2)
          · simp only [dite_true] at hh
            obtain ⟨N, hN⟩ := ihP r r' hr hh
            cases hn : X.ne (.Implies l' r') with
            | true => exact ⟨N, fun m hm => ⟨.impR (hN m hm).1, fun hf _ => by
                rw [hNe _ hn] at hf; cases hf⟩⟩
            | false =>
            by_cases hs : evalShape true (.Implies l' r') = true
            · have hv := hv hn hs
              simp only [plowCs, Bool.and_true, Bool.or_eq_true] at hv
              have h1 : ∃ N1, ∀ m, N1 ≤ m → hasFnEq D Sq Γq l' = false →
                  ∃ c, feval G O Pq m env' l' = .Ok (.BoolV c) := by
                rcases hv with hp | hp
                · obtain ⟨N1, h1⟩ := ihP l l' hp hb
                  exact ⟨N1, fun m hm hf => ⟨_, (h1 m hm).2 hf (evalShape_implies hs).1.1⟩⟩
                · obtain ⟨N1, h1⟩ := hRd hp hb
                  exact ⟨N1, fun m hm _ => h1 m hm⟩
              obtain ⟨N1, h1⟩ := h1
              refine ⟨max N N1, fun m hm => ⟨.impR (hN m (le_trans (le_max_left _ _) hm)).1, fun hf _ => ?_⟩⟩
              simp only [hasFnEq, Bool.or_eq_false_iff] at hf
              obtain ⟨c, h4⟩ := h1 m (le_trans (le_max_right _ _) hm) hf.1
              cases c with
              | false => exact feval_implies_falseL h4
              | true =>
                exact feval_implies_ok h4
                  ((hN m (le_trans (le_max_left _ _) hm)).2 hf.2 (evalShape_implies hs).2)
            · exact ⟨N, fun m hm => ⟨.impR (hN m hm).1, fun _ h2 => absurd h2 hs⟩⟩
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
        obtain ⟨N, hor⟩ : ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m (.Or ps') := by
          rcases hN0 with hne | ⟨hN0, hsh⟩
          · obtain ⟨N, hN⟩ := hAny _ _ hP0 hh
            exact ⟨N, fun m hm => let ⟨_, he, h3⟩ := hN m hm
              ⟨.or he h3.1, fun hf _ => by rw [hNe _ hne] at hf; cases hf⟩⟩
          obtain ⟨N, hN⟩ := hOr ps ps' hP0 hN0 hsh hh
          refine ⟨N, fun m hm => ?_⟩
          obtain ⟨e, he, h3⟩ := (hN m hm).1
          refine ⟨.or he h3.1, fun hf _ => ?_⟩
          rw [fevalA]
          exact (hN m hm).2 fun e he => hasFnEq_or hf e he
        rcases hp' with rfl | rfl
        · exact ⟨N, hor⟩
        · refine ⟨N, fun m hm => ⟨.impR (hor m hm).1, fun hf _ => ?_⟩⟩
          exact feval_implies_true ((hor m hm).2 (by simpa [hasFnEq] using hf) (by simp [evalShape]))
      · -- an extensional membership that holds
        obtain ⟨N, hN⟩ := extMemLow_eval (fun e e' k h => hL false e e' k h)
          (fun k a a' v v' A xs s' m h => hMem false γ k a a' v v' A xs s' m h) hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
      · -- an extensional inclusion that holds
        obtain ⟨N, hN⟩ := extSubLow_eval (fun e e' k h => hL false e e' k h)
          (fun k a a' A xs s' B ys t' m h => hSub false γ k a a' A xs s' B ys t' m h) hq hh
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
      rcases plowN_succ h with ⟨a, rfl, hq⟩ | ⟨k, hq⟩ | ⟨k, hq, hq'⟩ | ⟨a, b, a', b', rfl, rfl, hq⟩ | ⟨a, a', rfl, rfl, hq⟩ |
        ⟨ps, ps', rfl, rfl, hq⟩ | ⟨l, r, l', r', rfl, rfl, hl, hr⟩ |
        ⟨l, r, l', r', rfl, rfl, hsl, hsr, hl, hr⟩ |
        ⟨l, r, l', r', rfl, rfl, hsl, hl, hr⟩ | ⟨ps, ps', rfl, hp', hq⟩ |
        ⟨a, s, a', s', rfl, rfl, hq⟩ | ⟨s1, s2, s1', s2', rfl, rfl, hq⟩ | hq | ⟨a, rfl, hbl, hq⟩ | hq
      · -- a double negation
        exact ihN a p' hq (ftruth_propNot_propNot hh)
      · -- a disjunction that doesn't hold, whose operands are nested another way
        have hh : ftruth_anyA A Gs O P f env (propParts k true false p) = .Ok false := by
          simpa [partsTruth] using propParts_truth k (k := true) (neg := false) hh
        obtain ⟨N, hN⟩ := hall _ _ hq (ftruth_or_false hh)
        exact ⟨N, fun m hm => ⟨QF_orParts k fun e he => (hN m hm e he).1, fun hf hs =>
          queryParts_or k (feval_or_false fun e he =>
            (hN m hm e he).2 (queryParts_fnEq k hf e he) (queryParts_shape k (k := true) hs e he))⟩⟩
      · -- a conjunction that doesn't hold, whose operands are nested another way
        have hh : ftruth_allA A Gs O P f env (propParts k false false p) = .Ok false := by
          simpa [partsTruth] using propParts_truth k (k := false) (neg := false) hh
        obtain ⟨N, hN⟩ := ihNs _ _ hq hh
        cases hn : X.ne p' with
        | true => exact ⟨N, fun m hm => let ⟨_, he, h3⟩ := hN m hm
            ⟨QF_andParts k he h3.1, fun hf _ => by rw [hNe _ hn] at hf; cases hf⟩⟩
        | false =>
        by_cases hs : evalShape false p' = true
        · obtain ⟨hC, hsh⟩ := hq' hn hs
          obtain ⟨N', hN'⟩ := hAnd _ _ hq hC hh
          refine ⟨max N N', fun m hm => ?_⟩
          obtain ⟨e, he, h3⟩ := hN m (le_trans (le_max_left _ _) hm)
          exact ⟨QF_andParts k he h3.1, fun hf _ => queryParts_and k
            (hN' m (le_trans (le_max_right _ _) hm) fun e he =>
              ⟨queryParts_fnEq k hf e he, (hsh e he).2, (hsh e he).1⟩)⟩
        · exact ⟨N, fun m hm => by
            obtain ⟨e, he, h3⟩ := hN m hm
            exact ⟨QF_andParts k he h3.1, fun _ h2 => absurd h2 hs⟩⟩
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
      · -- an implication that doesn't hold: its premise holds and its conclusion doesn't
        obtain ⟨hl0, hr0⟩ := ftruth_implies_false hh
        have hl1 : ftruthA A Gs O P f env l = .Ok true := by
          rw [ftruthA] at hl0
          split at hl0
          · next b hb =>
            cases b
            · cases hl0
            · exact hb
          · cases hl0
          · cases hl0
        obtain ⟨N1, h1⟩ := ihP l l' hl hl1
        obtain ⟨N2, h2⟩ := ihN r r' hr hr0
        refine ⟨max N1 N2, fun m hm => ⟨.imp (h1 m (le_trans (le_max_left _ _) hm)).1
          (h2 m (le_trans (le_max_right _ _) hm)).1, fun hf hs => ?_⟩⟩
        simp only [hasFnEq, Bool.or_eq_false_iff] at hf
        exact feval_implies_ok
          ((h1 m (le_trans (le_max_left _ _) hm)).2 hf.1 hsl)
          ((h2 m (le_trans (le_max_right _ _) hm)).2 hf.2 (evalShape_impliesN hs))
      · -- a disjunction that doesn't hold: none of its operands holds
        rw [ftruthA] at hh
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
        obtain ⟨N, hN⟩ := extMemLow_eval (fun e e' k h => hL true e e' k h)
          (fun k a a' v v' A xs s' m h => hMem true γ k a a' v v' A xs s' m h) hq hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
      · -- an extensional inclusion that doesn't hold
        obtain ⟨N, hN⟩ := extSubLow_eval (fun e e' k h => hL true e e' k h)
          (fun k a a' A xs s' B ys t' m h => hSub true γ k a a' A xs s' B ys t' m h) hq hh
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
        obtain ⟨x, y, hx, hy, hxy⟩ := ftruth_extEqualsA hh
        obtain ⟨x', hx', N1, h1⟩ := hL true a a' k hf x hx
        obtain ⟨y', hy', N2, h2⟩ := hL true b b' k' hf' y hy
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
        cases hn : X.ne (.And ps') with
        | true => exact ⟨N, fun m hm => let ⟨_, he, h3⟩ := hN m hm
            ⟨.and he h3.1, fun hf _ => by rw [hNe _ hn] at hf; cases hf⟩⟩
        | false =>
        by_cases hs : evalShape false (.And ps') = true
        · obtain ⟨N', hN'⟩ := hAnd ps ps' hq (hq' hn hs) hh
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
