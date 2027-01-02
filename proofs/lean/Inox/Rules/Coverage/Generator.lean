/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Terms

@[expose] public section

/-!
# A model of Inox's template generator

`genClauses` is what `TemplateGenerator.mkExprClauses` of the Scala code makes of an expression: the
clauses of its template, with the definitions of the blockers of its paths and the meanings of its
local symbols. It reads the source expression as Logos reads it (`SmtTerm`), where the assumptions
are marked and the variables of every let too (`markLets` of `Inox/Terms.lean`, `markVar`,
`markBody`), so that its clauses are terms of the same syntax as those that the certificate prints,
and are compared with them as they are. The link reads the sources with only the lets around
assumptions marked (`markAssumes`), which it reads by substitution.

It is one function over all terms. The constructs that it doesn't model yet (lambdas, quantifiers,
the calls that are encoded by the truth of their results, uninterpreted calls, the values of
quotients, and whatever `Ops.special` says) are kept as they are and recorded in `Clauses.outside`:
where that is empty, the clauses are those of the model.

What the generator needs of the program is a parameter (`Ops`): which terms are calls, the
definedness condition of the partial operations, and the symbols that it creates. The blocker of
the path and the supply of fresh symbols are given, as the steps of a script give them in their
own order.

Each case follows the case of the same name of `mkExprClauses`; the clauses are tagged with the
case and the role that the Scala code tags them with (`ClauseTag`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm

/-! ## The arguments of a term -/

/-- `t` with the arguments `as` in place of its own (`Inox.Fresh.argsOf`), where they are as many. -/
def withArgsOf (t : SmtTerm) (as : List SmtTerm) : SmtTerm :=
  match t with
  | .Apply _ _ => .Apply (as.getD 0 .None) (as.getD 1 .None)
  | .ite _ _ _ => .ite (as.getD 0 .None) (as.getD 1 .None) (as.getD 2 .None)
  | .not _ => .not (as.getD 0 .None)
  | .or _ _ => .or (as.getD 0 .None) (as.getD 1 .None)
  | .and _ _ => .and (as.getD 0 .None) (as.getD 1 .None)
  | .imp _ _ => .imp (as.getD 0 .None) (as.getD 1 .None)
  | .xor _ _ => .xor (as.getD 0 .None) (as.getD 1 .None)
  | .eq _ _ => .eq (as.getD 0 .None) (as.getD 1 .None)
  | ._at_purify _ => ._at_purify (as.getD 0 .None)
  | .plus _ _ => .plus (as.getD 0 .None) (as.getD 1 .None)
  | .neg _ _ => .neg (as.getD 0 .None) (as.getD 1 .None)
  | .mult _ _ => .mult (as.getD 0 .None) (as.getD 1 .None)
  | .lt _ _ => .lt (as.getD 0 .None) (as.getD 1 .None)
  | .leq _ _ => .leq (as.getD 0 .None) (as.getD 1 .None)
  | .gt _ _ => .gt (as.getD 0 .None) (as.getD 1 .None)
  | .geq _ _ => .geq (as.getD 0 .None) (as.getD 1 .None)
  | .to_real _ => .to_real (as.getD 0 .None)
  | .to_int _ => .to_int (as.getD 0 .None)
  | .is_int _ => .is_int (as.getD 0 .None)
  | .abs _ => .abs (as.getD 0 .None)
  | .uneg _ => .uneg (as.getD 0 .None)
  | .div _ _ => .div (as.getD 0 .None) (as.getD 1 .None)
  | .mod _ _ => .mod (as.getD 0 .None) (as.getD 1 .None)
  | .divisible _ _ => .divisible (as.getD 0 .None) (as.getD 1 .None)
  | .int_pow2 _ => .int_pow2 (as.getD 0 .None)
  | .int_log2 _ => .int_log2 (as.getD 0 .None)
  | .div_total _ _ => .div_total (as.getD 0 .None) (as.getD 1 .None)
  | .mod_total _ _ => .mod_total (as.getD 0 .None) (as.getD 1 .None)
  | .select _ _ => .select (as.getD 0 .None) (as.getD 1 .None)
  | .store _ _ _ => .store (as.getD 0 .None) (as.getD 1 .None) (as.getD 2 .None)
  | .map_diff _ _ => .map_diff (as.getD 0 .None) (as.getD 1 .None)
  | .concat _ _ => .concat (as.getD 0 .None) (as.getD 1 .None)
  | .extract _ _ _ => .extract (as.getD 0 .None) (as.getD 1 .None) (as.getD 2 .None)
  | .repeat _ _ => .repeat (as.getD 0 .None) (as.getD 1 .None)
  | .bvnot _ => .bvnot (as.getD 0 .None)
  | .bvand _ _ => .bvand (as.getD 0 .None) (as.getD 1 .None)
  | .bvor _ _ => .bvor (as.getD 0 .None) (as.getD 1 .None)
  | .bvnand _ _ => .bvnand (as.getD 0 .None) (as.getD 1 .None)
  | .bvnor _ _ => .bvnor (as.getD 0 .None) (as.getD 1 .None)
  | .bvxor _ _ => .bvxor (as.getD 0 .None) (as.getD 1 .None)
  | .bvxnor _ _ => .bvxnor (as.getD 0 .None) (as.getD 1 .None)
  | .bvcomp _ _ => .bvcomp (as.getD 0 .None) (as.getD 1 .None)
  | .bvneg _ => .bvneg (as.getD 0 .None)
  | .bvadd _ _ => .bvadd (as.getD 0 .None) (as.getD 1 .None)
  | .bvmul _ _ => .bvmul (as.getD 0 .None) (as.getD 1 .None)
  | .bvudiv _ _ => .bvudiv (as.getD 0 .None) (as.getD 1 .None)
  | .bvurem _ _ => .bvurem (as.getD 0 .None) (as.getD 1 .None)
  | .bvsub _ _ => .bvsub (as.getD 0 .None) (as.getD 1 .None)
  | .bvsdiv _ _ => .bvsdiv (as.getD 0 .None) (as.getD 1 .None)
  | .bvsrem _ _ => .bvsrem (as.getD 0 .None) (as.getD 1 .None)
  | .bvsmod _ _ => .bvsmod (as.getD 0 .None) (as.getD 1 .None)
  | .bvult _ _ => .bvult (as.getD 0 .None) (as.getD 1 .None)
  | .bvule _ _ => .bvule (as.getD 0 .None) (as.getD 1 .None)
  | .bvugt _ _ => .bvugt (as.getD 0 .None) (as.getD 1 .None)
  | .bvuge _ _ => .bvuge (as.getD 0 .None) (as.getD 1 .None)
  | .bvslt _ _ => .bvslt (as.getD 0 .None) (as.getD 1 .None)
  | .bvsle _ _ => .bvsle (as.getD 0 .None) (as.getD 1 .None)
  | .bvsgt _ _ => .bvsgt (as.getD 0 .None) (as.getD 1 .None)
  | .bvsge _ _ => .bvsge (as.getD 0 .None) (as.getD 1 .None)
  | .bvshl _ _ => .bvshl (as.getD 0 .None) (as.getD 1 .None)
  | .bvlshr _ _ => .bvlshr (as.getD 0 .None) (as.getD 1 .None)
  | .bvashr _ _ => .bvashr (as.getD 0 .None) (as.getD 1 .None)
  | .zero_extend _ _ => .zero_extend (as.getD 0 .None) (as.getD 1 .None)
  | .sign_extend _ _ => .sign_extend (as.getD 0 .None) (as.getD 1 .None)
  | .str_len _ => .str_len (as.getD 0 .None)
  | .str_concat _ _ => .str_concat (as.getD 0 .None) (as.getD 1 .None)
  | .str_substr _ _ _ => .str_substr (as.getD 0 .None) (as.getD 1 .None) (as.getD 2 .None)
  | .str_contains _ _ => .str_contains (as.getD 0 .None) (as.getD 1 .None)
  | .str_replace _ _ _ => .str_replace (as.getD 0 .None) (as.getD 1 .None) (as.getD 2 .None)
  | .str_indexof _ _ _ => .str_indexof (as.getD 0 .None) (as.getD 1 .None) (as.getD 2 .None)
  | .str_at _ _ => .str_at (as.getD 0 .None) (as.getD 1 .None)
  | .str_prefixof _ _ => .str_prefixof (as.getD 0 .None) (as.getD 1 .None)
  | .str_suffixof _ _ => .str_suffixof (as.getD 0 .None) (as.getD 1 .None)
  | .str_rev _ => .str_rev (as.getD 0 .None)
  | .str_update _ _ _ => .str_update (as.getD 0 .None) (as.getD 1 .None) (as.getD 2 .None)
  | .str_lt _ _ => .str_lt (as.getD 0 .None) (as.getD 1 .None)
  | .str_leq _ _ => .str_leq (as.getD 0 .None) (as.getD 1 .None)
  | .seq_nth _ _ => .seq_nth (as.getD 0 .None) (as.getD 1 .None)
  | .set_singleton _ => .set_singleton (as.getD 0 .None)
  | .set_union _ _ => .set_union (as.getD 0 .None) (as.getD 1 .None)
  | .set_inter _ _ => .set_inter (as.getD 0 .None) (as.getD 1 .None)
  | .set_minus _ _ => .set_minus (as.getD 0 .None) (as.getD 1 .None)
  | .set_member _ _ => .set_member (as.getD 0 .None) (as.getD 1 .None)
  | .set_subset _ _ => .set_subset (as.getD 0 .None) (as.getD 1 .None)
  | .qdiv _ _ => .qdiv (as.getD 0 .None) (as.getD 1 .None)
  | .qdiv_total _ _ => .qdiv_total (as.getD 0 .None) (as.getD 1 .None)
  | .int_to_bv _ _ => .int_to_bv (as.getD 0 .None) (as.getD 1 .None)
  | .ubv_to_int _ => .ubv_to_int (as.getD 0 .None)
  | .sbv_to_int _ => .sbv_to_int (as.getD 0 .None)
  | t => t

/-- `t` with `f` applied to its arguments, in order. -/
def mapArgsM {m : Type → Type} [Monad m] (f : SmtTerm → m SmtTerm) (t : SmtTerm) : m SmtTerm := do
  pure (withArgsOf t (← (Inox.Fresh.argsOf t).mapM f))

/-- `t` with the subterm `a` replaced by `b`, to the depth `n`. -/
def replaceT (a b : SmtTerm) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t => if t = a then b else Id.run (mapArgsM (fun s => pure (replaceT a b n s)) t)

/-! ## The constructors of Inox, as Logos reads what they make

Logos reads `(and a b)` as `(and a (and b true))` and `(or a b)` as `(or a (or b false))`. -/

/-- The operands of a conjunction as Logos reads it, `(and a (and b … true))`. -/
def andParts : SmtTerm → List SmtTerm
  | .and x y => x :: andParts y
  | .Boolean true => []
  | t => [t]

/-- The operands of a disjunction as Logos reads it, `(or a (or b … false))`. -/
def orParts : SmtTerm → List SmtTerm
  | .or x y => x :: orParts y
  | .Boolean false => []
  | t => [t]

/-- The conjunction of `es` as Logos reads it. -/
def andOf : List SmtTerm → SmtTerm
  | [] => .Boolean true
  | es => es.foldr .and (.Boolean true)

/-- The disjunction of `es` as Logos reads it. -/
def orOf : List SmtTerm → SmtTerm
  | [] => .Boolean false
  | es => es.foldr .or (.Boolean false)

/-- `es` up to the first `stop` (included), without `unit` and without repetitions. -/
def simpler (unit stop : SmtTerm) (es : List SmtTerm) : List SmtTerm :=
  let kept := (es.filter (· != unit))
  let upTo := match kept.findIdx? (· == stop) with
    | some i => kept.take (i + 1)
    | none => kept
  upTo.eraseDups

/-- `and(es*)` of `Constructors.scala`: the flattened conjunction of `es`, simplified. -/
def andC (es : List SmtTerm) : SmtTerm :=
  match simpler (.Boolean true) (.Boolean false) (es.flatMap fun e => match e with
    | .and _ _ => andParts e
    | e => [e]) with
  | [] => .Boolean true
  | [x] => x
  | xs => andOf xs

/-- `or(es*)` of `Constructors.scala`. -/
def orC (es : List SmtTerm) : SmtTerm :=
  match simpler (.Boolean false) (.Boolean true) (es.flatMap fun e => match e with
    | .or _ _ => orParts e
    | e => [e]) with
  | [] => .Boolean false
  | [x] => x
  | xs => orOf xs

/-- `negate` of `ExprOps.scala`, which `not` of `Constructors.scala` is, to the depth `n`. -/
def negate : Nat → SmtTerm → SmtTerm
  | 0, e => .not e
  | n + 1, e => match e with
    | .not e => e
    | .imp a b => andC [a, negate n b]
    | .or _ _ => andC ((orParts e).map (negate n))
    | .and _ _ => orC ((andParts e).map (negate n))
    | .lt a b => .geq a b
    | .leq a b => .gt a b
    | .gt a b => .leq a b
    | .geq a b => .lt a b
    | .ite c a b => .ite c (negate n a) (negate n b)
    | .Boolean b => .Boolean !b
    | e => .not e

/-- `not` of `Constructors.scala`. -/
def notC (e : SmtTerm) : SmtTerm := negate 1000 e

/-- `implies` of `Constructors.scala`, to the depth `n`. -/
def impliesC : Nat → SmtTerm → SmtTerm → SmtTerm
  | 0, l, r => .imp l r
  | n + 1, l, r => match l, r with
    | .Boolean false, _ => .Boolean true
    | _, .Boolean true => .Boolean true
    | .Boolean true, r => r
    | l, .Boolean false => .not l
    | l1, .imp l2 r2 => impliesC n (andC [l1, l2]) r2
    | l, r => .imp l r

/-! ## The marks of the assumptions and of the lets -/

/-- The assumption `(assume c b)`, as `markAssumes` marks it: `(ite (xor c false) b b)`. -/
def assumeOf : SmtTerm → Option (SmtTerm × SmtTerm)
  | .ite (.xor c (.Boolean false)) b _ => some (c, b)
  | _ => none

/-- The value `v` of the variable `x` of a let, as `markVar` marks it. -/
def letVarOf : SmtTerm → Option (native_String × SmtTerm)
  | .ite (.xor (.eq (.String x) (.String _)) (.Boolean true)) v _ => some (x, v)
  | _ => none

/-- The marked values of the variables of a let, in the condition `c` of the mark of its body. -/
def letMarks : SmtTerm → List SmtTerm
  | .eq m _ => [m]
  | c => (andParts c).filterMap fun e => match e with
    | .eq m _ => some m
    | _ => none

/-- The body of a let, as `markBody` marks it, with the marked values of its variables. -/
def letOf : SmtTerm → Option (List SmtTerm × SmtTerm)
  | .ite (.xor c (.Boolean true)) b _ =>
    if (letVarOf c).isSome then none else
    if (letMarks c).isEmpty || !(letMarks c).all (fun m => (letVarOf m).isSome) then none
    else some (letMarks c, b)
  | _ => none

/-! ## What the generator is given -/

/-- The tag of a clause, `ClauseTag(case, role)` of the Scala code. -/
abbrev Tag := String × String

/-- What the generator is given of the program. -/
structure Ops where
  /-- the terms that aren't simple by themselves (`exprOps.isSimple`): the applications of
  functions, of function values and of uninterpreted functions -/
  call : SmtTerm → Bool
  /-- the condition under which a partial operation has a value (`definedness`) -/
  guard : SmtTerm → Option SmtTerm
  /-- the terms that the model doesn't cover yet: binders, the calls that are encoded by the truth
  of their result (`typingByTruth`), uninterpreted calls, the values of quotients -/
  special : SmtTerm → Bool
  /-- the `n`-th fresh symbol, of the sort `T`, named after `prefix` (`Variable.fresh`) -/
  fresh : Nat → String → SmtType → SmtTerm
  /-- the sort of a term -/
  sortOf : SmtTerm → SmtType := fun t => __smtx_typeof t
  /-- whether evaluation may fail (`modes.partialFunctions`) -/
  partialFns : Bool := true
  /-- the constructions whose guard is the invariant of their sort, and which are bound to a
  fresh symbol (the `ADT` case of `mkExprClauses`) -/
  construction : SmtTerm → Bool := fun _ => false
  /-- the invariant of the construction `res` (`constructionInvariant`), of the symbol `v` that
  stands for it -/
  invariant : SmtTerm → SmtTerm → Option SmtTerm := fun _ _ => none
  /-- the class of the construction `res` of a quotient (`quotientClass`), which its symbol is
  defined as -/
  classOf : SmtTerm → Option SmtTerm := fun _ => none
  /-- the value of a quotient that a read of its representative (a selector) is of -/
  quotArg : SmtTerm → Option SmtTerm := fun _ => none
  /-- the read `e` of the representative, at the representation `r` -/
  reselect : SmtTerm → SmtTerm → SmtTerm := fun e _ => e
  /-- the equalities of values of quotients, which compare their representatives by the
  equivalence (`quotient-equality`) -/
  quotEq : SmtTerm → Bool := fun _ => false
  /-- the read of the representative of the value `re` of a quotient (`ADTSelector(re, repId)`) -/
  repSel : SmtTerm → SmtTerm := id
  /-- the call of the equivalence of the quotient of the equality `e` on two representatives -/
  eqvCall : SmtTerm → SmtTerm → SmtTerm → SmtTerm := fun e _ _ => e
  /-- the assumptions of a quantifier that mention none of its variables, and the quantifier
  without them (`liftAssumptions`) -/
  liftAsm : SmtTerm → List SmtTerm × SmtTerm := fun e => ([], e)
  /-- the terms whose evaluation can't fail (`isPure`) -/
  pureE : SmtTerm → Bool := fun _ => true
  /-- the calls of functions (`FunctionInvocation`), whose calls in both branches of a conditional are
  merged (`mergeCalls`) -/
  fnCall : SmtTerm → Bool := fun _ => false
  /-- the sorts that have a value for sure (`hasInstance(tpe) == Some(true)`) -/
  inhabited : SmtType → Bool := fun _ => true
  /-- `typingByTruth(fi.tfd, fi.args)`: of a call of a Boolean function whose result type refines `Boolean`,
  what the refinement says at its arguments where the call holds and where it doesn't -/
  truthOf : SmtTerm → Option (SmtTerm × SmtTerm) := fun _ => none
  /-- `exactlyTyped(fi.tfd)`: the calls of functions whose result type says what their result is, and which
  never fail -/
  exactly : SmtTerm → Bool := fun _ => false
  /-- whether the equivalence of the quotient of the equality `e` quantifies (`quantifyingEquivalence`): its
  body is a quantifier that the simplifier inlines, or its result type says that its result is one -/
  quantEqv : SmtTerm → Bool := fun _ => false
  /-- whether the simplifier inlines the calls of the equivalence of the quotient of the equality `e`
  (`inlinedEquality`), which are then encoded without a polarity -/
  inlinedEqv : SmtTerm → Bool := fun _ => false

/-- What the clauses say of a value of a quotient (the `TemplateInstantiator` of `storeQuotientTyping`).
Only the comparison of two values, which the equalities of quotients make, is modelled. -/
inductive QTyping where
  /-- `QuotientCompared`: the value is compared with `other`, by an equality at the polarity `pol` where it
  is known and the equivalence quantifies -/
  | compared (other : SmtTerm) (pol : Option Bool)
  deriving Inhabited

/-- The clauses of a template, as `Builder` of `mkExprClauses` keeps them. -/
structure Clauses where
  /-- `storeGuarded`: the clause `(=> b e)` -/
  guarded : List (SmtTerm × SmtTerm × Tag) := []
  /-- `define`: the blocker `b` of the path `g` on which `c` holds, `(= b (and g c))` -/
  paths : List (SmtTerm × SmtTerm × SmtTerm × Tag) := []
  /-- `iff` and the other equations -/
  defs : List (SmtTerm × Tag) := []
  /-- the failure literals (`failureSymbols`) -/
  failures : List SmtTerm := []
  /-- `storeMeaning` -/
  meanings : List (SmtTerm × SmtTerm) := []
  /-- the subterms that the model doesn't cover -/
  outside : List SmtTerm := []
  /-- `registerQuantification`: the templates of the quantifiers, each with the path that it is under,
  its polarity, the literal of its instances where negative, and the quantifier -/
  quants : List (SmtTerm × Bool × Option SmtTerm × SmtTerm) := []
  /-- `storeQuotientTyping`: what the clauses say, on a path, of a value of a quotient -/
  typings : List (SmtTerm × SmtTerm × QTyping) := []
  deriving Inhabited

/-- The state of the generator: the number of fresh symbols made, and the clauses. -/
structure St where
  next : Nat := 0
  clauses : Clauses := {}
  /-- `quotientBuilds`: the symbols of the constructions of quotients, with the constructions -/
  builds : List (SmtTerm × SmtTerm) := []
  /-- `quotientReads`: the representatives read on a path, of a value -/
  reads : List ((SmtTerm × SmtTerm) × SmtTerm) := []
  /-- `polarizedCalls`: the calls of equivalences that equalities of quotients make, with the polarity that
  they unfold at, the latest first -/
  polarized : List (SmtTerm × Option Bool) := []
  deriving Inhabited

abbrev G := StateM St

/-- The tag of the definitions of the representatives read, which stand for their meanings and are
not printed. -/
def repTag : Tag := ("quotient", "representative")

/-- The tag of the definitions, as their meanings, of the symbols that no clause of the template
defines, which are not printed either: the literals of the instances of quantifiers, which their
instances define, and the failure literals of assumptions that Inox leaves free on their paths. For
these the model stores the meaning first, as that of the failure of the source condition, where Inox
stores it last, as that of its encoding at the polarity `false` where the condition is polarized, so
that the literal comes before the paths that its definition guards. -/
def meantTag : Tag := ("assume", "meaning")

/-- The tags of the clauses that stand for meanings, which are not printed. -/
def hiddenTag (t : Tag) : Bool := t == repTag || t == meantTag

/-- All the clauses, in the syntax of the certificates: those of `guarded` (but the definitions of
the representatives read), the definitions of the paths, and the equations. -/
def Clauses.all (c : Clauses) : List (SmtTerm × Tag) :=
  (c.guarded.filter (!hiddenTag ·.2.2)).map (fun (b, e, t) => (.imp b e, t)) ++ c.paths.map (fun (b, g, e, t) => (.eq b (andC [g, e]), t)) ++
    c.defs

/-- The term has no call (`Ops.call`), outside of binders but those of quantifiers. -/
def callFree (o : Ops) (t : SmtTerm) : Bool :=
  !o.call t && (Inox.Fresh.argsOf t).attach.all (fun ⟨a, _⟩ => callFree o a) &&
    match t with
    | .exists _ _ b => callFree o b
    | _ => true
termination_by sizeOf t
decreasing_by
  · exact Inox.Fresh.argsOf_lt ‹_›
  · simp_wf; omega

namespace G

def fresh (o : Ops) (pfx : String) (T : SmtType) : G SmtTerm := do
  let s ← get
  set { s with next := s.next + 1 }
  pure (o.fresh s.next pfx T)

def modifyC (f : Clauses → Clauses) : G Unit :=
  modify fun s => { s with clauses := f s.clauses }

def guarded (b e : SmtTerm) (t : Tag) : G Unit :=
  modifyC fun c => { c with guarded := c.guarded ++ [(b, e, t)] }

def defn (e : SmtTerm) (t : Tag) : G Unit :=
  modifyC fun c => { c with defs := c.defs ++ [(e, t)] }

def meaning (l r : SmtTerm) : G Unit :=
  if l == r then pure () else modifyC fun c => { c with meanings := c.meanings ++ [(l, r)] }

def outside (e : SmtTerm) : G Unit :=
  modifyC fun c => { c with outside := c.outside ++ [e] }

/-- Where the fuel of the model runs out (the Scala code has none), the term is recorded in `outside`,
and named by a fresh symbol if it has a call (`callFree`), so that no call is left at the floor. -/
def floor (o : Ops) (e : SmtTerm) (T : SmtType) : G SmtTerm := do
  outside e
  if callFree o e then pure e else fresh o "floor" T

/-- `define`: the blocker `id` of the path `g` on which `cond` holds. -/
def define (g id cond : SmtTerm) (cs : String) (role : String := "path") : G Unit := do
  modifyC fun c => { c with paths := c.paths ++ [(id, g, cond, (cs, role))] }
  meaning id (andC [g, cond])

/-- `storeFailure`: evaluation fails on the path `g` where `cond` doesn't hold. -/
def failure (o : Ops) (g cond : SmtTerm) (cs : String) : G Unit := do
  if !o.partialFns then guarded g cond (cs, "holds") else
  let f ← fresh o "fail" .Bool
  modifyC fun c => { c with failures := c.failures ++ [f] }
  guarded g (.eq f (.not cond)) (cs, "failure")
  meaning f (andC [g, .not cond])
  defn (.imp f g) (cs, "failure-path")

/-- `failureSymbols`: `f` is a failure literal. -/
def noteFailure (f : SmtTerm) : G Unit :=
  modifyC fun c => { c with failures := c.failures ++ [f] }

/-- `quotientBuilds`: the symbol `v` of a construction `res` of a quotient stands for it. -/
def noteBuild (cls : Option SmtTerm) (v res : SmtTerm) : G Unit :=
  if cls.isSome then modify fun s => { s with builds := s.builds ++ [(v, res)] } else pure ()

/-- The value `re` of a representative read on the path `p`, unless a symbol, is defined by a
symbol of its own (`q`), so that its calls are unfolded. -/
def readValue (o : Ops) (p re : SmtTerm) : G Unit :=
  match re with
  | .UConst _ _ => pure ()
  | _ => do
    let q ← fresh o "q" (o.sortOf re)
    guarded p (.eq q re) ("adtselector", "definition")
    meaning q re
    pure ()

/-- `m` as the clauses of a builder of their own: with no construction or read of quotients of
the rest, and keeping none of its own. -/
def own {α : Type} (m : G α) : G α := do
  let s ← get
  set { s with builds := [], reads := [] }
  let a ← m
  modify fun s' => { s' with builds := s.builds, reads := s.reads }
  pure a

/-- `registerQuantification`: the template of the quantifier `q` on the path `p`, of the polarity
`pol`, and where negative, of the literal `inst` of its instances. -/
def quant (p : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (q : SmtTerm) : G Unit :=
  modifyC fun c => { c with quants := c.quants ++ [(p, pol, inst, q)] }

/-- `storeQuotientTyping`: on the path `p`, the clauses say `t` of the value `re` of a quotient. -/
def typing (p re : SmtTerm) (t : QTyping) : G Unit :=
  modifyC fun c => { c with typings := c.typings ++ [(p, re, t)] }

/-- `polarizedCalls(fi) = if (polarizedCalls.get(fi).forall(_ == known)) known else None`: the call `d` of an
equivalence, where it is a call of a function, unfolds at the polarity `known` of its equality, unless an
equality at another polarity made it too. -/
def notePolarized (o : Ops) (d : SmtTerm) (known : Option Bool) : G Unit :=
  if o.fnCall d then
    modify fun s => { s with polarized :=
      (d, if (s.polarized.lookup d).all (· == known) then known else none) :: s.polarized }
  else pure ()

/-- `quotientReads`: the representative `rep` is read on the path `p` of the value `re`. -/
def noteRead (p re rep : SmtTerm) : G Unit :=
  modify fun s => { s with reads := s.reads ++ [((p, re), rep)] }

end G

/-! ## Simple terms -/

mutual
/-- The facts that hold where `c` holds (`conjuncts`), to the depth `n`. -/
def conjuncts : Nat → SmtTerm → List SmtTerm
  | 0, c => [c]
  | n + 1, c => match c with
    | .and _ _ => (andParts c).flatMap (conjuncts n)
    | .not (.or x y) => (orParts (.or x y)).flatMap (negated n)
    | .not (.not e) => conjuncts n e
    | .Boolean true => []
    | c => [c]
/-- The facts that hold where `c` doesn't (`negated`), to the depth `n`. -/
def negated : Nat → SmtTerm → List SmtTerm
  | 0, c => [.not c]
  | n + 1, c => match c with
    | .or _ _ => (orParts c).flatMap (negated n)
    | .not e => conjuncts n e
    | .imp l r => conjuncts n l ++ negated n r
    | c => [.not c]
end

def negatedF (c : SmtTerm) : List SmtTerm := negated 1000 c
def conjunctsF (c : SmtTerm) : List SmtTerm := conjuncts 1000 c

/-- The variables of a chain of existentials and its body. -/
def existsVars : SmtTerm → List (native_String × SmtType) × SmtTerm
  | .exists x T b => let (vs, b') := existsVars b; ((x, T) :: vs, b')
  | b => ([], b)

/-- The chain of existentials of the variables `vs` over `b`. -/
def existsOf (vs : List (native_String × SmtType)) (b : SmtTerm) : SmtTerm :=
  vs.foldr (fun (x, T) b => .exists x T b) b

/-- **A quantifier, as the checker reads it**: `__eo_to_smt` reads `(forall ((x T) …) P)` as
`(not (exists x T … (not P)))`, whose variables and body this gives. -/
def asForall : SmtTerm → Option (List (native_String × SmtType) × SmtTerm)
  | .not (.exists x T b) => match existsVars b with
    | (vs, .not P) => some ((x, T) :: vs, P)
    | _ => none
  | _ => none

/-- Whether a term is an existential, as the chain of one of a quantifier (`asForall`). -/
def isExists : SmtTerm → Bool
  | .exists .. => true
  | _ => false

/-- Whether a term is a quantifier (`asForall`), which `mentions` doesn't see into: `argsOf` has no operand of
a binder. -/
def isForall (t : SmtTerm) : Bool := (asForall t).isSome

/-- Whether a term is a call, an assumption or a construct that the model doesn't cover, at the
depth `n`: what makes `exprOps.isSimple` false. -/
def hasCall (o : Ops) : Nat → SmtTerm → Bool
  | 0, _ => true
  | n + 1, t => o.call t || o.special t || isForall t || isExists t || (assumeOf t).isSome || (o.classOf t).isSome || (o.quotArg t).isSome || o.quotEq t ||
      (Inox.Fresh.argsOf t).attach.any fun ⟨a, _⟩ => hasCall o n a

/-- Whether a subterm of `t` is one that `q` says, to the depth `n`: not in the body of a binder, of which
`argsOf` has no operand, nor in a quantifier (`isForall`), whose chain of existentials is no subterm of the
source. -/
def mentions (q : SmtTerm → Bool) : Nat → SmtTerm → Bool
  | 0, _ => true
  | n + 1, t => q t || (!isForall t && (Inox.Fresh.argsOf t).attach.any fun ⟨a, _⟩ => mentions q n a)

/-- `quantified`: the term has a quantifier. -/
def quantified (c : SmtTerm) : Bool := mentions isForall 1000 c

/-- `polarized`: the encoding of the term depends on its polarity, as that of a quantifier, of an
equality of values of a quotient, or of a call whose typing is by truth. -/
def polarized (o : Ops) (c : SmtTerm) : Bool :=
  mentions (fun t => isForall t || o.quotEq t || (o.truthOf t).isSome) 1000 c

/-- `hasUnguardedOperation`: a partial operation whose definedness the facts don't give. -/
def unguarded (o : Ops) : Nat → List SmtTerm → SmtTerm → Bool
  | 0, _, _ => true
  | n + 1, fs, e => match e with
    | .ite c t el => unguarded o n fs c || unguarded o n (fs ++ conjunctsF c) t ||
        unguarded o n (fs ++ negatedF c) el
    | .and _ _ => ((andParts e).foldl (fun (r, fs) x => (r || unguarded o n fs x, fs ++ conjunctsF x))
        (false, fs)).1
    | .or _ _ => ((orParts e).foldl (fun (r, fs) x => (r || unguarded o n fs x, fs ++ negatedF x))
        (false, fs)).1
    | .imp l r => unguarded o n fs l || unguarded o n (fs ++ conjunctsF l) r
    | e => (match o.guard e with
        | some g => !fs.contains g
        | none => false) || (Inox.Fresh.argsOf e).any (unguarded o n fs)

/-- `isSimple`: no call, assumption or uncovered construct, and no partial operation that the
facts `fs` don't guard. -/
def isSimple (o : Ops) (fs : List SmtTerm) (e : SmtTerm) : Bool :=
  !hasCall o 1000 e && !(o.partialFns && unguarded o 1000 fs e)

/-- `simpleGroups`: the consecutive ps that are simple, each with the facts that the ps
before it give (`next`), grouped. -/
def simpleGroups (o : Ops) (fs : List SmtTerm) (ps : List SmtTerm)
    (next : SmtTerm → List SmtTerm) : List (List SmtTerm) :=
  let rec facts : List SmtTerm → List SmtTerm → List (SmtTerm × List SmtTerm)
    | _, [] => []
    | fs, e :: es => (e, fs) :: facts (fs ++ next e) es
  let rec group : List (SmtTerm × List SmtTerm) → List (List SmtTerm)
    | [] => []
    | (e, f) :: rest =>
      if isSimple o f e then
        let span := ((e, f) :: rest).takeWhile fun (e, f) => isSimple o f e
        span.map (·.1) :: group (rest.drop (span.length - 1))
      else [e] :: group rest
  termination_by l => l.length
  decreasing_by all_goals simp_wf; all_goals omega
  group (facts fs ps)

/-! ## The generator -/

/-- What a let variable stands for in its body: its value `re` if that is a symbol, or a fresh
symbol that the path `p` defines as `re`. -/
def letBound (o : Ops) (p re : SmtTerm) : G SmtTerm :=
  match re with
  | .UConst _ _ => pure re
  | _ => do
    let lt ← G.fresh o "lt" (o.sortOf re)
    G.guarded p (.eq lt re) ("let", "definition")
    G.meaning lt re
    pure lt

/-- The case of the other operators: the operator of what `r` makes of the arguments, whose
definedness, if it is a partial operation that the facts `fs` don't guard, fails on the path `p`
where it doesn't hold. -/
def recOp (o : Ops) (r : SmtTerm → G SmtTerm) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) :
    G SmtTerm := do
  let res ← mapArgsM r e
  match o.guard e with
  | some g =>
    if !o.partialFns || fs.contains g then pure res else
    match o.guard res with
    | some g' => do G.failure o p g' "guard"; pure res
    | none => pure res
  | none => pure res

/-- The case of the calls typed by truth (`case fi: FunctionInvocation if (pol.isDefined || exactlyTyped(fi.tfd)) &&
typingByTruth(fi.tfd, fi.args).isDefined`): the call of what `r` makes of the arguments, with the failure of its
guard as `recOp` has it, and where its polarity is known, the refinement that its truth there gives, which `rq`
makes at the polarity `true` (`storeTypingByTruth`); where it isn't, the refinement where it holds, which `rq`
makes at none, holds where the call does and fails where it doesn't. -/
def recTruth (o : Ops) (r : SmtTerm → G SmtTerm) (rq : SmtTerm → Option Bool → G SmtTerm) (p : SmtTerm)
    (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) : G SmtTerm := do
  let call ← recOp o r p fs e
  match o.truthOf call with
  | none => pure call
  | some (h, fl) =>
    match pol with
    | some true => do
      let t ← rq h (some true)
      G.guarded p (.imp call t) ("function-invocation", "typing-by-truth")
      pure call
    | some false => do
      let t ← rq fl (some true)
      G.guarded p (.imp (.not call) t) ("function-invocation", "typing-by-truth")
      pure call
    | none => do
      let t ← rq h none
      G.guarded p (.imp call t) ("function-invocation", "typing-by-truth")
      G.guarded p (.imp (.not call) (.not t)) ("function-invocation", "typing-by-truth")
      pure call

/-- The case of the constructions with an invariant (`case adt: ADT if guard(adt).isDefined`): the
construction of what `r` makes of the arguments, bound to a fresh symbol that the path `p` defines
as it, and, unless the facts `fs` hold the guard, the failure of the invariant of that symbol, which
`r` makes. -/
def recCons (o : Ops) (r : SmtTerm → G SmtTerm) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) :
    G SmtTerm := do
  let res ← mapArgsM r e
  -- a construction of a quotient is of the class of its representation (`abs`)
  let cls := o.classOf res
  let v ← G.fresh o (if cls.isSome then "abs" else "adt") (o.sortOf res)
  G.guarded p (.eq v (cls.getD res)) ("adt", "definition")
  G.meaning v res
  G.noteBuild cls v res
  match o.guard e with
  | some g =>
    if !o.partialFns || fs.contains g then pure v else
    match o.invariant res v with
    | some inv => do G.failure o p (← r inv) "adt"; pure v
    | none => pure v
  | none => pure v

/-- `quotientRepresentation`: the representation of the value `re` of a quotient on the path `p`:
the construction that its symbol is of, or a representative read once on the path (`rep`), whose
value, unless a symbol, is defined by a symbol of its own (`q`). -/
def quotRep (o : Ops) (p re : SmtTerm) : G SmtTerm := do
  let s ← get
  match s.builds.lookup re with
  | some rr => pure rr
  | none =>
  match s.reads.lookup (p, re) with
  | some rep => pure rep
  | none => do
    let rep ← G.fresh o "rep" (o.sortOf re)
    -- the definition of the representative by its meaning, which the checker adds as a step
    -- (`addDefinitions`); Inox prints no clause of it
    G.guarded p (.eq rep re) repTag
    G.meaning rep re
    G.readValue o p re
    G.noteRead p re rep
    pure rep

/-- The variables of a quantifier and its body (`asForall`); none of a term that is not one. -/
def forallVars (q : SmtTerm) : List (native_String × SmtType) × SmtTerm := (asForall q).getD ([], q)

/-- The quantifier of the variables `vs` over `b`, as the checker reads it (`asForall`). -/
def mkForall (vs : List (native_String × SmtType)) (b : SmtTerm) : SmtTerm :=
  match vs with
  | [] => b
  | (x, T) :: vs => .not (.exists x T (existsOf vs (.not b)))

/-- Whether the variable `x` of sort `T` occurs in a term, to the depth `n`. -/
def mentionsVar (x : native_String) (T : SmtType) : Nat → SmtTerm → Bool
  | 0, _ => true
  | n + 1, t => match t with
    | .Var y U => y == x && U == T
    | .forall y U b | .exists y U b => !(y == x && U == T) && mentionsVar x T n b
    | .choice y U b => !(y == x && U == T) && mentionsVar x T n b
    | t => (Inox.Fresh.argsOf t).attach.any fun ⟨a, _⟩ => mentionsVar x T n a

/-- The conjuncts `cs` after those `before`, each where the conjuncts before it that may fail hold. -/
def guardedConjs (mayFail : SmtTerm → Bool) : List SmtTerm → List SmtTerm → List SmtTerm
  | _, [] => []
  | before, c :: cs => (match before.filter mayFail with
    | [] => c
    | bs => .imp (andC bs) c) :: guardedConjs mayFail (before ++ [c]) cs

/-- The conjuncts of the body `b` of a quantifier of the variables `vs`, each with the variables that
its quantifier keeps (`conjArgs`): under partial functions, a conjunct holds where the conjuncts before
it that may fail do, and a conjunct that may fail keeps all the variables where it mentions none. -/
def forallConjuncts (o : Ops) (vs : List (native_String × SmtType)) (b : SmtTerm) :
    List (SmtTerm × List (native_String × SmtType)) :=
  let mayFail (e : SmtTerm) : Bool := o.partialFns && !o.pureE e
  (guardedConjs mayFail [] (andParts b)).map fun c =>
    let used := vs.filter fun (x, T) => mentionsVar x T 1000 c
    (c, if mayFail c && used.isEmpty then vs else
      vs.filter fun (x, T) => mentionsVar x T 1000 c || !o.inhabited T)

/-- The `Forall` case: the assumptions that mention no variable of the quantifier `e` hold on the path
`p`, and each conjunct of its body is a quantifier of its own, whose template is registered: at the
polarity `true` the conjunct is `true` where the path holds, at `false` it is the literal of its
instances, and at none the literal of the instances of the negative template, a literal `neg-inst`
equal to it guarding the positive one. A conjunct that keeps no variable is what `r` makes of it. -/
def recForall (o : Ops) (r : SmtTerm → SmtTerm → Option Bool → G SmtTerm) (p : SmtTerm) (e : SmtTerm)
    (pol : Option Bool) : G SmtTerm := do
  let (asms, q) := o.liftAsm e
  let _ ← asms.mapM fun a => r p a (some true)
  let (vs, b) := forallVars q
  let res ← (forallConjuncts o vs b).mapM fun (c, args) =>
    if args.isEmpty then r p c pol else
    let fa := mkForall args c
    match pol with
    | some true => do G.quant p true none fa; pure (.Boolean true)
    | some false => do
      let inst ← G.fresh o "inst" .Bool
      G.guarded p (.eq inst fa) meantTag
      G.meaning inst fa
      G.quant p false (some inst) fa
      pure inst
    | none => do
      let inst ← G.fresh o "inst" .Bool
      G.guarded p (.eq inst fa) meantTag
      G.meaning inst fa
      let ni ← G.fresh o "neg-inst" .Bool
      G.defn (.eq ni inst) ("forall", "negated-instance")
      G.quant p false (some inst) fa
      G.quant ni true none fa
      pure inst
  pure (andC res)

/-- **A term as Inox prints it in a meaning** (`builder.abstracted`): a quantifier that `rec` reaches at the
polarity `true` is printed as what its conjuncts are in the source, `(assume q true)` for each conjunct with
variables, which the checker reads as `true`, and the conjunct for each without. Negations flip the polarity,
conjunctions and disjunctions keep it; the rest is printed as it is. -/
def absQ (o : Ops) (pos : Bool) : SmtTerm → SmtTerm
  | .not x =>
    if pos && isForall (.not x) then
      let (vs, b) := forallVars (o.liftAsm (.not x)).2
      andC ((forallConjuncts o vs b).map fun (c, args) => if args.isEmpty then c else .Boolean true)
    else .not (absQ o (!pos) x)
  | .and x y => .and (absQ o pos x) (absQ o pos y)
  | .or x y => .or (absQ o pos x) (absQ o pos y)
  | e => e

/-- The calls in a term, outermost first (`exprOps.collectPreorder`), to the depth `n`. -/
def invocations (o : Ops) : Nat → SmtTerm → List SmtTerm
  | 0, _ => []
  | n + 1, t => (if o.call t then [t] else []) ++ (Inox.Fresh.argsOf t).flatMap (invocations o n)

/-! ## The merge of the calls of the branches of a conditional -/

/-- The head of an application and its arguments, in order. -/
def spineOf : SmtTerm → SmtTerm × List SmtTerm
  | .Apply f a => let (h, as) := spineOf f; (h, as ++ [a])
  | t => (t, [])

/-- The calls of functions in a term, outermost first (`collectCalls`), to the depth `n`: a call is
applied to all its arguments, so the function of a call is none. -/
def fnCalls (o : Ops) : Nat → SmtTerm → List SmtTerm
  | 0, _ => []
  | n + 1, t =>
    if o.fnCall t then t :: (spineOf t).2.flatMap (fnCalls o n)
    else (Inox.Fresh.argsOf t).flatMap (fnCalls o n)

/-- The function of a call, with its number of arguments (`FunctionInvocation.tfd`). -/
def callFn (t : SmtTerm) : SmtTerm × Nat := let (h, as) := spineOf t; (h, as.length)

/-- `ifExpr` of `SymbolOps`, on a pure condition. -/
def ifC (c t e : SmtTerm) : SmtTerm :=
  if t = e then t else
  match t, e with
  | .Boolean true, .Boolean false => c
  | .Boolean false, .Boolean true => notC c
  | .Boolean true, _ => orC [c, e]
  | _, .Boolean true => orC [notC c, t]
  | .Boolean false, _ => andC [notC c, e]
  | _, .Boolean false => andC [c, t]
  | _, _ => if c = .Boolean true then t else if c = .Boolean false then e else .ite c t e



/-- The calls of functions of the guarded clauses, but the hidden ones, in the order of their first
occurrence, each with the blockers of the clauses that it occurs in (`getCalls`). -/
def callsOf (o : Ops) (gs : List (SmtTerm × SmtTerm × Tag)) : List (SmtTerm × List SmtTerm) :=
  let occ := (gs.filter (!hiddenTag ·.2.2)).flatMap fun x => (fnCalls o 1000 x.2.1).map (x.1, ·)
  ((occ.map (·.2)).eraseDups).map fun fi => (fi, ((occ.filter (·.2 == fi)).map (·.1)).eraseDups)

/-- The number of calls in a term (`countCalls`). -/
def callCount (o : Ops) (t : SmtTerm) : Nat := (fnCalls o 1000 t).length

/-- The calls, by their functions in the order of their first call, the inner calls of each first. -/
def callsByFn (o : Ops) (cs : List (SmtTerm × List SmtTerm)) : List ((SmtTerm × Nat) × List (SmtTerm × List SmtTerm)) :=
  ((cs.map (callFn ·.1)).eraseDups).map fun k =>
    (k, (cs.filter (callFn ·.1 == k)).mergeSort fun a b => callCount o a.1 ≤ callCount o b.1)

/-- The pairs of calls of a function in both branches that are merged, the inner ones first. -/
def toMerge (o : Ops) (T E : List (SmtTerm × SmtTerm × Tag)) :
    List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)) :=
  let ec := callsByFn o (callsOf o E)
  (((callsByFn o (callsOf o T)).flatMap fun (k, cs) => match ec.lookup k with
    | some es => cs.zip es
    | none => []).mergeSort fun a b => callCount o a.1.1 + callCount o a.2.1 ≤ callCount o b.1.1 + callCount o b.2.1)

/-- The clauses with the call `c` replaced by `v`, but the hidden ones. -/
def replaceCall (c v : SmtTerm) (gs : List (SmtTerm × SmtTerm × Tag)) : List (SmtTerm × SmtTerm × Tag) :=
  gs.map fun x => if hiddenTag x.2.2 then x else (x.1, replaceT c v 1000 x.2.1, x.2.2)

/-- The same blockers. -/
def sameBlockers (a b : List SmtTerm) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- Whether the subterm `a` occurs in `t`, to the depth `n` (where `replaceT` replaces it). -/
def occursT (a : SmtTerm) : Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, t => t == a || (Inox.Fresh.argsOf t).any (occursT a n)

/-- The symbol that the clause `(= c rhs)` defines. -/
def defName : SmtTerm → Option native_String
  | .eq (.UConst c _) _ => some c
  | _ => none

/-- The name of a constant. -/
def constName : SmtTerm → Option native_String
  | .UConst b _ => some b
  | _ => none

/-- The symbols that the guarded clauses `gs`, the paths `ps` and the meanings `ms` define. -/
def definedBy (gs : List (SmtTerm × SmtTerm × Tag)) (ps : List (SmtTerm × SmtTerm × SmtTerm × Tag))
    (ms : List (SmtTerm × SmtTerm)) : List native_String :=
  gs.filterMap (defName ·.2.1) ++ ps.filterMap (constName ·.1) ++ ms.filterMap (constName ·.1)

/-- The terms that the definitions of `d` read: the guards and the clauses that define it, the paths and
the conditions of its paths, and its meanings, which the hidden clauses of `d` are. -/
def readsOf (gs : List (SmtTerm × SmtTerm × Tag)) (ps : List (SmtTerm × SmtTerm × SmtTerm × Tag))
    (ms : List (SmtTerm × SmtTerm)) (d : native_String) : List SmtTerm :=
  (gs.filter (defName ·.2.1 == some d)).flatMap (fun x => [x.1, x.2.1]) ++
    (ps.filter (constName ·.1 == some d)).flatMap (fun q => [q.2.1, q.2.2.1]) ++
    (ms.filter (constName ·.1 == some d)).map (·.2)

/-- The symbols of `U` that the symbols of the front read, with those `seen`, to the depth `n`: none
where it is too deep. -/
def cone (U : List native_String) (reads : native_String → List SmtTerm) :
    Nat → List native_String → List native_String → Option (List native_String)
  | 0, _, _ => none
  | _ + 1, [], seen => some seen
  | n + 1, d :: fr, seen =>
    if seen.contains d then cone U reads n fr seen
    else cone U reads n (fr ++ U.filter fun e => (reads d).any (Inox.Fresh.addNames {} · |>.contains e)) (d :: seen)

/-- **The merge of a pair makes no cycle**: the symbols that the printed clauses of the branches `gs`,
the paths `ps` and the meanings `ms` define and that the terms `ts` read (the arguments and the blockers of
the calls), through their definitions, have no clause of `gs` with a call of `pend` (the calls still to
merge). -/
def coneOk (gs : List (SmtTerm × SmtTerm × Tag)) (ps : List (SmtTerm × SmtTerm × SmtTerm × Tag))
    (ms : List (SmtTerm × SmtTerm)) (pend ts : List SmtTerm) : Bool :=
  let U := definedBy gs ps ms
  match cone U (readsOf gs ps ms) 100000 (U.filter fun e => ts.any (Inox.Fresh.addNames {} · |>.contains e)) [] with
  | none => false
  | some C => C.all fun d => (gs.filter (defName ·.2.1 == some d)).all fun x => pend.all fun p => !occursT p 1000 x.2.1

/-- **The call is the left side of an equation of the clauses**: merging it would make the clause a
definition of the merged call, which it reads back where the right side reads the call, as in
`(= (f x) e)` with `e` defined as `(f x)` on a path. -/
def eqOfCall (gs : List (SmtTerm × SmtTerm × Tag)) (a : SmtTerm) : Bool :=
  gs.any fun x => match x.2.1 with
    | .eq l _ => l == a
    | _ => false

/-- The symbols that the merge of calls makes (`mergeCalls`): the merged blockers, which its equations
`(= (or bl) bm)` define, and the merged arguments and calls, which its definitions `(=> bm (= av a))` and
`(=> bm (= v call))` define. -/
def mergedSymbols (c : Clauses) : List native_String :=
  c.defs.filterMap (fun x => if x.2 == ("merge-calls", "equation") then
      match x.1 with
      | .eq _ (.UConst b _) => some b
      | _ => none
    else none) ++
  c.guarded.filterMap fun x => if x.2.2 == ("merge-calls", "definition") then defName x.2.1 else none

/-- **The meanings that the checker defines** of the merge of calls: those of the merged symbols
(`mergedSymbols`), and of the symbols that these meanings read, with theirs in turn. Inox stores every meaning
of the model in the `where` of the template's source (`storeMeaning`), but the checker doesn't make a `define`
step of each (`Meanings.meanings`, `addDefinitions`): not of a failure literal (`fail`), which the
assumptions name, nor of the symbol of a let whose value is another symbol (`lt := cons1`). It makes them of the
merged symbols and of what their meanings read, which it expands into theirs. Where the cone is too deep, there
are none. -/
def mergedMeanings (c : Clauses) : List (SmtTerm × SmtTerm) :=
  let U := c.meanings.filterMap (constName ·.1)
  let reads (d : native_String) := (c.meanings.filter (constName ·.1 == some d)).map (·.2)
  match cone U reads (c.meanings.length * (c.meanings.length + 1) + 1)
      (U.filter (mergedSymbols c).contains) [] with
  | none => []
  | some C => c.meanings.filter fun x => match constName x.1 with
    | some d => C.contains d
    | none => false

namespace G

/-- The blocker of the merged calls on the paths `bl` (`mergedBlockers`): the one of an earlier merge on
the same paths, or a fresh one that is their disjunction. Inox names it `bm`; the model names it as the
other blockers, whose names the certificates don't keep. -/
def mergedBlocker (o : Ops) (mb : List (List SmtTerm × SmtTerm)) (bl : List SmtTerm) :
    G (SmtTerm × List (List SmtTerm × SmtTerm)) :=
  match mb.find? (sameBlockers ·.1 bl) with
  | some (_, b) => pure (b, mb)
  | none => do
    let b ← fresh o "b" .Bool
    defn (.eq (orC bl) b) ("merge-calls", "equation")
    meaning b (orC bl)
    pure (b, mb ++ [(bl, b)])

/-- An argument of a merged call: the conditional of its values in the branches, named by a fresh
symbol where they differ and its clauses (`r`) don't make it a symbol. -/
def mergedArg (o : Ops) (r : SmtTerm → SmtTerm → G SmtTerm) (cond bm ta ea : SmtTerm) : G SmtTerm := do
  let m := ifC cond ta ea
  let a ← r bm m
  match a with
  | .UConst _ _ => pure a
  | _ =>
    if ta = ea then pure a else do
    let av ← fresh o "arg" (o.sortOf m)
    guarded bm (.eq av a) ("merge-calls", "definition")
    meaning av a
    pure av

/-- `mergeCalls`: the calls of a function in both branches `T` and `E` of a conditional of the condition
`cond`, the `k`-th in each, are one call of the merged arguments, on the disjunction of their paths. -/
def mergeLoop (o : Ops) (r : SmtTerm → SmtTerm → G SmtTerm) (cond : SmtTerm) (ms : List (SmtTerm × SmtTerm)) :
    Nat → List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)) → List (List SmtTerm × SmtTerm) →
    List (SmtTerm × SmtTerm × Tag) → List (SmtTerm × SmtTerm × Tag) →
    G (List (SmtTerm × SmtTerm × Tag) × List (SmtTerm × SmtTerm × Tag))
  | 0, _, _, T, E => pure (T, E)
  | _ + 1, [], _, T, E => pure (T, E)
  | k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E => do
    -- a pair whose arguments or blockers read a clause of the branches with a call still to merge is kept
    -- as it is, as the merge would make a cycle of definitions
    let ps := (← get).clauses.paths
    -- so is a pair whose call is the left side of an equation of the branches, which the merge would make a
    -- definition of the merged call, and a pair of calls of different functions (where an earlier merge
    -- replaced a call by its merged call: Inox's calls of a pair share their function)
    if !coneOk ((T ++ E).filter (!hiddenTag ·.2.2)) ps ms (tc :: ec :: rest.flatMap fun ((a, _), (c, _)) => [a, c])
        ((spineOf tc).2 ++ (spineOf ec).2 ++ tb ++ eb) || eqOfCall ((T ++ E).filter (!hiddenTag ·.2.2)) tc ||
        eqOfCall ((T ++ E).filter (!hiddenTag ·.2.2)) ec || callFn tc != callFn ec then mergeLoop o r cond ms k rest mb T E
    else do
    let v ← fresh o "call" (o.sortOf tc)
    let rest' := rest.map fun ((a, ab), (c, cb)) => ((replaceT tc v 1000 a, ab), (replaceT ec v 1000 c, cb))
    let (bm, mb') ← mergedBlocker o mb (tb ++ eb).eraseDups
    let args ← ((spineOf tc).2.zip (spineOf ec).2).mapM fun (ta, ea) => mergedArg o r cond bm ta ea
    let call := args.foldl .Apply (spineOf tc).1
    guarded bm (.eq v call) ("merge-calls", "definition")
    meaning v call
    mergeLoop o r cond ms k rest' mb' (replaceCall tc v T) (replaceCall ec v E)

/-- `mergeCalls` on the guarded clauses from the `k0`-th, the branch of `cond` up to the `k1`-th and the
other branch after it: the clauses of the branches, with the calls replaced, then the definitions of the
merged calls. Where no call is merged, the clauses are kept as they are. -/
def mergeCalls (o : Ops) (r : SmtTerm → SmtTerm → G SmtTerm) (cond : SmtTerm) (k0 k1 : Nat) : G Unit := do
  let c ← get
  let gs := c.clauses.guarded
  let T := (gs.drop k0).take (k1 - k0)
  let E := gs.drop k1
  let ms := toMerge o T E
  if ms.isEmpty then pure () else do
  modifyC fun c => { c with guarded := gs.take k0 }
  let (T', E') ← mergeLoop o r cond c.clauses.meanings ms.length ms [] T E
  -- the clauses of the branches come before those of the merged calls (Inox stores them so)
  modifyC fun c => { c with guarded := gs.take k0 ++ T' ++ E' ++ c.guarded.drop k0 }

end G

/-- The last cases of `rec`, of a term that is none of the others, where `r` makes what its subterms are and
`rq` what a term is at a polarity: a read of the representative of a quotient (`quotientRepresentation`), a call
typed by truth where its polarity is known or its function is exactly typed (`recTruth`), a construction of a
quotient or with an invariant (`recCons`), and any other operation (`recOp`). -/
def recTail (o : Ops) (r : SmtTerm → G SmtTerm) (rq : SmtTerm → Option Bool → G SmtTerm) (p : SmtTerm)
    (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) : G SmtTerm :=
  match o.quotArg e with
  | some x => do pure (o.reselect e (← quotRep o p (← r x)))
  | none =>
  if (pol.isSome || o.exactly e) && (o.truthOf e).isSome then recTruth o r rq p fs e pol
  else if (o.classOf e).isSome || (o.partialFns && o.construction e && (o.guard e).isSome) then recCons o r p fs e
  else recOp o r p fs e

mutual
/-- `rec` of `mkExprClauses`: what the expression `e` on the path `p`, where the facts `fs` hold,
is in the clauses, at the polarity `pol`, to the depth `n`. -/
def rec (o : Ops) : Nat → SmtTerm → List SmtTerm → SmtTerm → Option Bool → G SmtTerm
  | 0, _, _, e, _ => G.floor o e (o.sortOf e)
  | n + 1, p, fs, e, pol =>
    if o.special e then do G.outside e; pure e else
    match assumeOf e with
    | some (c, b) =>
      if mentions o.special 1000 c then do G.outside e; pure e else
      if o.partialFns && quantified c then do
        -- the failure literal of an assumption of a quantifier is free on its path: the
        -- condition holds where it doesn't fail
        -- its meaning is printed with the quantifiers of the condition as the source has them (`absQ`)
        let f ← G.fresh o "fail" .Bool
        G.guarded p (.eq f (andC [p, .not (absQ o true c)])) meantTag
        G.meaning f (andC [p, .not (absQ o true c)])
        G.noteFailure f
        G.defn (.imp f p) ("assume", "failure-path")
        let h ← G.fresh o "b" .Bool
        G.define p h (.not f) "assume" "assumption-holds"
        G.guarded h (← rec o n h fs c (some true)) ("assume", "assumption")
        rec o n p fs b pol
      else if !o.partialFns || !polarized o c then do
        -- `!polarized(cond)`: the failure literal is the negation of the condition
        let c' ← rec o n p fs c (if o.partialFns then none else some true)
        G.failure o p c' "assume"
        rec o n p fs b pol
      else do
        -- the condition holds where the assumption doesn't fail, and doesn't where it does
        let f ← G.fresh o "fail" .Bool
        G.guarded p (.eq f (andC [p, .not c])) meantTag
        G.meaning f (andC [p, .not c])
        G.noteFailure f
        G.defn (.imp f p) ("assume", "failure-path")
        let h ← G.fresh o "b" .Bool
        let fl ← G.fresh o "b" .Bool
        G.define p h (.not f) "assume" "assumption-holds"
        G.define p fl f "assume" "assumption-fails"
        G.guarded h (← rec o n h fs c (some true)) ("assume", "assumption")
        let e' ← rec o n fl fs c (some false)
        G.guarded fl (.not e') ("assume", "failure")
        rec o n p fs b pol
    | none =>
    match letOf e with
    | some (marks, b) => recLets o n p fs marks b pol
    | none =>
    match e with
    | .not x =>
      if isForall (.not x) then recForall o (fun p a pol => rec o n p fs a pol) p (.not x) pol
      else do pure (.not (← rec o n p fs x (pol.map (!·))))
    | .imp l r =>
      if !isSimple o fs e then recOr o n p fs [.not l, r] pol
      else do pure (impliesC 1000 (← rec o n p fs l none) (← rec o n p fs r none))
    | .and _ _ => recAnd o n p fs (andParts e) pol
    | .or _ _ => recOr o n p fs (orParts e) pol
    | .ite c t el =>
      if isSimple o fs e then pure e else do
      let b1 ← G.fresh o "b" .Bool
      let b2 ← G.fresh o "b" .Bool
      let r ← G.fresh o "e" (o.sortOf e)
      let c' ← rec o n p fs c none
      G.define p b1 c' "if-expr" "then-path"
      G.define p b2 (notC c') "if-expr" "else-path"
      -- each branch has clauses of its own (`mkExprClauses`), with no construction or read of quotients
      -- of the rest
      let k0 := (← get).clauses.guarded.length
      let t' ← G.own (rec o n b1 (fs ++ conjunctsF c) t pol)
      G.guarded b1 (.eq r t') ("if-expr", "then")
      let k1 := (← get).clauses.guarded.length
      let el' ← G.own (rec o n b2 (fs ++ negatedF c) el pol)
      G.guarded b2 (.eq r el') ("if-expr", "else")
      -- the calls of a function in both branches are one call (`mergeCalls`)
      G.mergeCalls o (fun q a => rec o n q [] a none) b1 k0 k1
      G.meaning r (.ite c' t' el')
      pure r
    | e =>
      match e, o.quotEq e with
      | .eq a b, true => do
        -- the values are compared, and their equality means that their representatives are
        -- equivalent
        let re1 ← rec o n p fs a none
        let re2 ← rec o n p fs b none
        let qe ← G.fresh o "qe" .Bool
        G.guarded p (.eq qe (.eq re1 re2)) ("equals", "definition")
        G.meaning qe (.eq re1 re2)
        -- the representatives are read once, here (`rep`, `q`), or are those that the values are built
        -- from (`abs`)
        let r1 ← rec o n p fs (o.repSel re1) none
        let r2 ← rec o n p fs (o.repSel re2) none
        -- an equivalence that quantifies is called at the polarity of the equality, where it is known, so
        -- that its quantifiers are instantiated or skolemized and not both; one that is inlined is called
        -- at none
        let known := if o.quantEqv e then pol else none
        let d ← rec o n p fs (o.eqvCall e r1 r2) (if o.inlinedEqv e then none else known)
        G.notePolarized o d known
        G.guarded p (.eq qe d) ("equals", "quotient-equality")
        G.typing p re1 (.compared re2 known)
        pure qe
      | _, _ => recTail o (fun a => rec o n p fs a none) (fun a q => rec o n p fs a q) p fs e pol

/-- The `Let` case: the variables of `marks` in turn, each bound to what its value is, or to a
symbol defined as that, in `b`. -/
def recLets (o : Ops) : Nat → SmtTerm → List SmtTerm → List SmtTerm → SmtTerm → Option Bool → G SmtTerm
  | 0, _, _, _, b, _ => G.floor o b (o.sortOf b)
  | n + 1, p, fs, [], b, pol => rec o n p fs b pol
  | n + 1, p, fs, m :: ms, b, pol =>
    match letVarOf m with
    | none => recLets o n p fs ms b pol
    | some (_, v) => do
      let re ← rec o n p fs v none
      let bound ← letBound o p re
      recLets o n p fs ms (replaceT m bound 1000 b) pol

/-- The `And` case: the simple groups of the ps joined, or a symbol for the conjunction with
the clauses of its short circuits. -/
def recAnd (o : Ops) : Nat → SmtTerm → List SmtTerm → List SmtTerm → Option Bool → G SmtTerm
  | 0, _, _, es, _ => G.floor o (andOf es) .Bool
  | n + 1, p, fs, ps, pol =>
    match (simpleGroups o fs ps conjunctsF).map andC with
    | [x] => pure x
    | groups => do
      let r ← G.fresh o "e" .Bool
      let m ← andChain o n r p fs groups pol
      G.meaning r m
      pure r

/-- `recAnd` of the Scala code: the conjunction `r` of `xs` on the path `p`. -/
def andChain (o : Ops) : Nat → SmtTerm → SmtTerm → List SmtTerm → List SmtTerm → Option Bool →
    G SmtTerm
  | 0, r, p, _, xs, _ => do let v ← G.floor o (andOf xs) .Bool; G.guarded p (.eq r v) ("and", "last"); pure v
  | _ + 1, r, p, _, [], _ => do G.guarded p (.eq r (.Boolean true)) ("and", "last"); pure (.Boolean true)
  | n + 1, r, p, fs, [x], pol => do
    let x' ← rec o n p fs x pol
    G.guarded p (.eq r x') ("and", "last")
    pure x'
  | n + 1, r, p, fs, x :: xs, pol => do
    let x' ← rec o n p fs x (pol.filter id)
    let b ← G.fresh o "b" .Bool
    G.define p b x' "and"
    G.guarded p (impliesC 1000 (notC b) (notC r)) ("and", "short-circuit")
    let rest ← andChain o n r b (fs ++ conjunctsF x) xs pol
    -- `And(xrec, rest)`, which Logos reads as `(and xrec (and rest true))`
    pure (andOf [x', rest])

/-- The `Or` case. -/
def recOr (o : Ops) : Nat → SmtTerm → List SmtTerm → List SmtTerm → Option Bool → G SmtTerm
  | 0, _, _, es, _ => G.floor o (orOf es) .Bool
  | n + 1, p, fs, ps, pol =>
    match (simpleGroups o fs ps negatedF).map orC with
    | [x] => pure x
    | groups => do
      let r ← G.fresh o "e" .Bool
      let m ← orChain o n r p fs groups pol
      G.meaning r m
      pure r

/-- `recOr` of the Scala code. -/
def orChain (o : Ops) : Nat → SmtTerm → SmtTerm → List SmtTerm → List SmtTerm → Option Bool →
    G SmtTerm
  | 0, r, p, _, xs, _ => do let v ← G.floor o (orOf xs) .Bool; G.guarded p (.eq r v) ("or", "last"); pure v
  | _ + 1, r, p, _, [], _ => do G.guarded p (.eq r (.Boolean false)) ("or", "last"); pure (.Boolean false)
  | n + 1, r, p, fs, [x], pol => do
    let x' ← rec o n p fs x pol
    G.guarded p (.eq r x') ("or", "last")
    pure x'
  | n + 1, r, p, fs, x :: xs, pol => do
    let x' ← rec o n p fs x none
    let b ← G.fresh o "b" .Bool
    G.define p b (notC x') "or"
    G.guarded p (impliesC 1000 (notC b) r) ("or", "short-circuit")
    let rest ← orChain o n r b (fs ++ negatedF x) xs pol
    -- `Or(xrec, rest)`, which Logos reads as `(or xrec (or rest false))`
    pure (orOf [x', rest])
end

/-- The number of the subterms of `t` outside of binders (`Inox.Fresh.argsOf`), counted with their
repetitions. -/
def termSize (t : SmtTerm) : Nat := 1 + ((Inox.Fresh.argsOf t).attach.map fun ⟨a, _⟩ => termSize a).sum
termination_by sizeOf t
decreasing_by exact Inox.Fresh.argsOf_lt ‹_›

/-- The depth to which the generator walks `e`, at least (the templates take any fuel from it on): enough for each of its cases (`rec` takes one level for
each subterm, and `andChain` and `orChain` one for each operand before the next). -/
def genFuel (e : SmtTerm) : Nat := 3 * termSize e + 1

/-- The clauses of the template of the expression `e` under the blocker `start`, as
`mkClauses0` makes them (`(=> start p)`, the root), with the failures asserted not to hold, as the
templates of formulas do (`Template.encode`), and the number of fresh symbols that they make. -/
def genClauses (o : Ops) (start e : SmtTerm) (pol : Option Bool := some true) (next : Nat := 0)
    (fuel : Nat := genFuel e) : Clauses × Nat :=
  let (p, s) := (rec o fuel start [] e pol).run { next }
  let c := s.clauses
  ({ c with guarded := c.guarded ++ [(start, p, ("root", "holds"))],
            defs := c.defs ++ c.failures.map fun f => (.not f, ("root", "no-failure")) }, s.next)

/-- The clauses of the template of the body `e` of a function under the blocker `start`, of its
call `call`: `(=> start (= call p))`, or where the function may fail (`failing`), `(=> start (=> (not
fails) (= call p)))` with the literal `fails` of its failure (`FunctionTemplates.scala`). Its failures
are not asserted not to hold: they define whether the call fails. -/
def genBody (o : Ops) (start call e : SmtTerm) (failing : Bool) (next : Nat := 0) (fuel : Nat := genFuel e) :
    Clauses × Nat :=
  let (p, s) := (rec o fuel start [] e none).run { next }
  let c := s.clauses
  let fails := o.fresh s.next "fails" .Bool
  let result := if failing then SmtTerm.imp (.not fails) (.eq call p) else .eq call p
  ({ c with guarded := c.guarded ++ [(start, result, ("function", "body"))] }, s.next + 1)

/-- The clauses of the template of an instance of a quantifier whose body is `e` under the blocker
`start` (`QuantificationTemplate`), where the quantified values lie in their types where `dom` holds:
`(=> start (=> dom p))`, or where negative, `(=> start (= inst (=> dom p)))` with the literal `inst`
of its instances; where its evaluation may fail (`failing`), `p` is `(or p fails)` with the literal
`fails` of its failure (`orOf`, as Inox's `Or` prints), and its failures are not asserted not to hold.
An instance is the template at the arguments of a matcher, under the blocker of the matcher, and a
counterexample is the negative template at fresh values. -/
def genQuant (o : Ops) (start e dom : SmtTerm) (inst : Option SmtTerm) (failing : Bool) (next : Nat := 0)
    (fuel : Nat := genFuel e) : Clauses × Nat :=
  let (p, s) := (rec o fuel start [] e none).run { next }
  let c := s.clauses
  let fails := o.fresh s.next "fails" .Bool
  let body := SmtTerm.imp dom (if failing then orOf [p, fails] else p)
  let (res, tag) : SmtTerm × Tag := match inst with
    | some i => (.eq i body, ("forall", "instance"))
    | none => (body, ("forall", "body"))
  ({ c with guarded := c.guarded ++ [(start, res, tag)],
            defs := if failing then c.defs else
              c.defs ++ c.failures.map fun f => (.not f, ("root", "no-failure")) }, s.next + 1)

/-! ## The ranks of the calls that may recurse -/

/-- The calls that evaluating a body reaches, with the blockers of their paths (`bodySites` of
`FunctionTemplates`): those of each guarded clause and of each path under its guard, and those of
the result under the start. The clauses of hidden tags (`hiddenTag`), which are not printed, have none:
the calls in a quantifier are those of its own template. -/
def bodySites (o : Ops) (start p : SmtTerm) (c : Clauses) : List (SmtTerm × SmtTerm) :=
  ((c.guarded.filter (!hiddenTag ·.2.2)).flatMap (fun x => (invocations o 1000 x.2.1).map (x.1, ·)) ++
    c.paths.flatMap (fun x => (invocations o 1000 x.2.2.1).map (x.2.1, ·)) ++
    (invocations o 1000 p).map (start, ·)).eraseDups

/-- The rank clauses of a body (`rankClauses`): `(=> b (or (> self r) diverges))` for each call of a
function that calls the function of the body back, whose rank at its arguments `rank` gives `r`;
`self` is the rank of the function at its parameters. -/
def rankClauses (o : Ops) (rank : SmtTerm → Option SmtTerm) (self diverges start p : SmtTerm) (c : Clauses) :
    List (SmtTerm × Tag) :=
  (bodySites o start p c).filterMap fun (b, fi) =>
    (rank fi).map fun r => (.imp b (.or (.gt self r) diverges), ("function", "rank"))

/-- The clauses of a body with its rank clauses. -/
def genBodyRanked (o : Ops) (rank : SmtTerm → Option SmtTerm) (self diverges start call e : SmtTerm)
    (failing : Bool) (next : Nat := 0) (fuel : Nat := genFuel e) : Clauses × Nat × List (SmtTerm × Tag) :=
  let (p, s) := (rec o fuel start [] e none).run { next }
  let (c, n) := genBody o start call e failing next fuel
  (c, n, rankClauses o rank self diverges start p s.clauses)

end Inox.Rules.Coverage.Gen
