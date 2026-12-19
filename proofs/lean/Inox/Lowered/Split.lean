/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Conjuncts
import Inox.Steps.DropPart

/-!
# Quantifiers split at their conjuncts

Inox states a quantifier `∀ ps. c1 ∧ … ∧ cn` that holds as one quantifier per conjunct
(`TemplateGenerator`, the `Forall` case): the conjunct `ci` is guarded by the conjuncts before it
that may fail, `∀ ps. (c_j1 ∧ … ∧ c_jk) ⟹ ci`, since a conjunct is only evaluated where those
before it hold. The query then has `(and (passume (forall ps' g1') true) …)` for the quantifier,
where `gi'` is the lowering of the `i`-th guarded conjunct.

Which conjuncts may fail is the simplifier's decision, which the checker doesn't make: it reads
the guards off the query instead (`splitConjs`), trying for each conjunct whether the one before
it is a guard of those after it. Any guards will do for the lowering, since the conjuncts all
hold where the quantifier does: each guarded conjunct is a quantifier that holds there too
(`SplitSound`).
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The conjuncts of a Boolean, with the conjunctions among them flattened, as Inox's
`TopLevelAnds` has them. -/
def topAnds : Nat → Expr → List Expr
  | n + 1, .And es => es.flatMap (topAnds n)
  | _, e => [e]

/-- The conjunction of `es`, as Inox's `andJoin` makes it of conjuncts that aren't conjunctions. -/
def andJoin : List Expr → Expr
  | [] => .BooleanLiteral true
  | [e] => e
  | es => .And es

/-- The conjunct `c` of a quantifier, guarded by the conjuncts `bs` before it. -/
def guarded (bs : List Expr) (c : Expr) : Expr :=
  if bs.isEmpty then c else .Implies (andJoin bs) c

/-- The names of the parameters of the quantifier that an expression of the query assumes,
`(passume (forall …) true)`. -/
def assumedNames : Expr → Option (List Id)
  | .PropAssume (.Forall ps _) _ => some (param_ids ps)
  | _ => none

/-- The conjuncts `cs` of a quantifier, guarded and lowered by `low`, matched by `mt` with the
quantifiers `qs` of the query that Inox splits it into: each conjunct is guarded by the conjuncts
`bs`, and also by the one before it, `last`, where that matches. -/
def splitConjs (low : Expr → Expr → Option Expr) (mt : Expr → Expr → Bool) :
    List Expr → Option Expr → List Expr → List Expr → Option (List Expr)
  | _, _, [], [] => some []
  | bs, last, c :: cs, q :: qs =>
    let at_ (bs : List Expr) : Option (List Expr) := do
      let q' ← low (guarded bs c) q
      if mt q' q then (splitConjs low mt bs (some c) cs qs).map (q' :: ·) else none
    match last with
    | some l => (at_ (bs ++ [l])).or (at_ bs)
    | none => at_ bs
  | _, _, _, _ => none

/-- A quantifier `∀ ps. g` of the input lowered as `lowerHolds` lowers one, under the names `xs`:
over integers and Booleans (`lowerForall`), over datatypes (`lowerForallD`), or as `rf` does. -/
def lowerQuant (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr) (n : Nat)
    (Γ : Id → Option (Expr × LK)) (ps : List Param) (g : Expr) (xs : List Id) : Option Expr :=
  ((lowerForall S lc n Γ ps g xs).or (lowerForallD S lc M n Γ ps g xs)).or (rf Γ ps g xs)

/-- The names of the parameters `ps` of a quantifier that its conjunct `g` doesn't read, of types
that have values (`Drop.inhabTy`): those that Inox leaves out of the quantifier for the conjunct. -/
def unread (ps : List Param) (g : Expr) : List Id :=
  ps.filterMap fun | .Param x T => if !occurs_free x g && Inox.Steps.Drop.inhabTy T then some x
    else none

/-- The conjunct `g` of a quantifier over `ps`, guarded, lowered to what the query `q` has for it.
Inox keeps the parameters that the conjunct reads, or whose types may be empty: where `q` is a
quantifier over as many parameters as `ps`, the conjunct is lowered as a quantifier over `ps`, and
otherwise as one over `ps` without those it doesn't read, which `DropPart.dropNames` leaves out
where they are of simple types that have values. Where it keeps none, Inox states the conjunct
without a quantifier, and `q` is its lowering as a Boolean, for a conjunct of Boolean shape
(`Simplified.boolShaped`) or a Boolean that `bl` accepts, as a call of a function whose body is a
Boolean. -/
def lowerConj (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (bl : Expr → Bool) (n : Nat)
    (Γ : Id → Option (Expr × LK)) (ps : List Param) (g q : Expr) : Option Expr :=
  match q with
  | .PropAssume (.Forall qs _) _ => do
    let ks ← if qs.length == ps.length then some ps
      else Inox.Steps.DropPart.dropNames g (unread ps g) ps
    let r ← lowerQuant S lc M rf n Γ ks g (param_ids qs)
    pure (.PropAssume r (.BooleanLiteral true))
  | _ =>
    match Inox.Steps.DropPart.dropNames g (param_ids ps) ps with
    | some [] => if Inox.Simplified.boolShaped 1000 g || bl g then atK (lower S lc n Γ g) .any else none
    | _ => none

/-- The quantifiers `rf` lowers, and those that the query splits at their conjuncts: where `b` is a
conjunction and the expression of the query for `∀ ps. b` (`hint`) a conjunction of at least two
expressions, one for each conjunct of `b`, the conjunction of the guarded conjuncts (`splitConjs`),
each lowered as `lowerConj` lowers it. -/
def splitRf (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (bl : Expr → Bool) (n : Nat) (hint : Expr → Option Expr) (mt : Expr → Expr → Bool)
    (Γ : Id → Option (Expr × LK)) (ps : List Param) (b : Expr) (xs : List Id) : Option Expr :=
  match hint (.Forall ps b), b with
  | some (.And qs), .And _ =>
    if 2 ≤ qs.length then
      (splitConjs (lowerConj S lc M rf bl n Γ ps) mt [] none (topAnds 100 b) qs).map .And
    else rf Γ ps b xs
  | _, _ => rf Γ ps b xs

/-- The conjunct `g` of the quantifier over `ps` that is the body of a function, guarded, lowered
at the instance `S` and in the environment `Γ` of a call to what the query `q` has for it, as
`lowerConj` lowers a quantifier over integers and Booleans (`lowerForall`). -/
def callConj (S : LSig) (lc : List Param → Expr → Option Id) (n : Nat)
    (Γ : Id → Option (Expr × LK)) (ps : List Param) (g q : Expr) : Option Expr :=
  match q with
  | .PropAssume (.Forall qs _) _ => do
    let ks ← if qs.length == ps.length then some ps
      else Inox.Steps.DropPart.dropNames g (unread ps g) ps
    let r ← lowerForall S lc n Γ ks g (param_ids qs)
    pure (.PropAssume r (.BooleanLiteral true))
  | _ => none

/-- The calls `e` of functions whose body is a quantifier `∀ ps. b` that the query splits at the
conjuncts of `b`, as `splitRf` lowers the quantifiers, at the instance `S` and in the environment
`Γ` of the call (`callConj`). -/
def splitCall (lc : List Param → Expr → Option Id) (n : Nat) (hint : Expr → Option Expr)
    (mt : Expr → Expr → Bool) (S : LSig) (Γ : Id → Option (Expr × LK)) (e : Expr)
    (ps : List Param) (b : Expr) (_ : List Id) : Option Expr :=
  match hint e, b with
  | some (.And qs), .And _ =>
    if 2 ≤ qs.length then
      (splitConjs (callConj S lc n Γ ps) mt [] none (topAnds 100 b) qs).map .And
    else none
  | _, _ => none

/-- The calls `e` of functions whose body is a quantifier `∀ ps. b`, at the instance `S` and in the
environment `Γ` of the call: where no type parameter is in scope, as `lowerHolds` lowers a
quantifier, over datatypes (`lowerForallD`), or as `splitRf` does with the quantifiers that `rfm S`
lowers and those that the query splits; otherwise as `splitCall` does. -/
def callRc (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (bl : Expr → Bool) (n : Nat) (hint : Expr → Option Expr) (mt : Expr → Expr → Bool)
    (S : LSig) (Γ : Id → Option (Expr × LK)) (e : Expr) (ps : List Param) (b : Expr)
    (xs : List Id) : Option Expr :=
  if S.tenv.isEmpty then
    (lowerForallD S lc M n Γ ps b xs).or
      (splitRf S lc M (rfm S) bl n (fun _ => hint e) mt Γ ps b xs)
  else splitCall lc n hint mt S Γ e ps b xs

end Inox.Lowered
