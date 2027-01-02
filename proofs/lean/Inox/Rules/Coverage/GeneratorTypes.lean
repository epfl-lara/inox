/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Generator

@[expose] public section

/-!
# A model of the type clauses of Inox's template generator

`typeClauses` is what `TemplateGenerator.mkTypeClauses` of the Scala code makes of the check that a
value lies in a type: the clauses of its template, with the definitions of the blockers of its paths
and the meanings of its local symbols, and the result of the check (`Check.result`), a term over the
symbols that the clauses define. It reads the types as the template does (`Typ`): the types that
need no clauses, the refinements, sigma, pi and function types, the ADTs, tuples, maps, sets and
bags, and the type parameters, where the predicates of refinements are terms of the syntax of the
certificates (`SmtTerm`), whose clauses are those of the model of the expression generator (`rec`
of `Generator.lean`).

It is one function over all types (`trec`), with the helpers `guardedBy`, `guardedResult`,
`membershipGuard` and `elementGuard` of the Scala code. What it needs of the program and of the
encoding is a parameter (`TOps`): the sorts and the ADTs, the symbols of the selectors and of the
operations on collections, and the markers that the sources name.

The dependent tuples follow the fix of the types of their components (samarion/inox#835): the type of
each component refers to the earlier ones, which are substituted in it, and a component whose type
depends on earlier ones is checked under their checks.

The quotients (`sort.definition.isQuotient`) aren't modelled: their typings are recorded in
`Clauses.outside`, as are those that the model runs out of fuel on.

The blockers that the Scala code names `rp`, `sp`, `w`, `mapIsEmpty` and so on are all named `b`
here, the name of the blockers of the expression generator (`Good` of `GeneratorPaths.lean`): the
certificates name them by their number, so their names don't matter.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm

/-! ## Types -/

/-- Inox types as the type templates read them. The bound variables of refinements and of the
parameters of pi and sigma types are terms (the constants of the certificate that stand for
them), which the checks replace with the values that they check. -/
inductive Typ where
  /-- a type that the checks don't look into, of the sort `T`: primitives, Booleans, … -/
  | other (T : SmtType)
  /-- a type parameter -/
  | param (id : String) (T : SmtType)
  /-- `(A1, …, An) => B`, of the sort `T` -/
  | fn (dom : List Typ) (cod : Typ) (T : SmtType)
  /-- `Pi(x1: A1, …, xn: An). B` -/
  | pi (params : List (SmtTerm × Typ)) (cod : Typ) (T : SmtType)
  /-- `{x: A | p}`, of the sort of `A` -/
  | refine (x : SmtTerm) (base : Typ) (pred : SmtTerm)
  /-- `Sigma(x1: A1, …, xn: An). B` -/
  | sigma (params : List (SmtTerm × Typ)) (cod : Typ) (T : SmtType)
  /-- the ADT `sort[args]` -/
  | adt (sort : String) (args : List Typ) (T : SmtType)
  /-- `(A1, …, An)` -/
  | tuple (ts : List Typ) (T : SmtType)
  /-- `Map[A, B]` -/
  | map (dom cod : Typ) (T : SmtType)
  /-- `Set[A]` -/
  | set (base : Typ) (T : SmtType)
  /-- `Bag[A]` -/
  | bag (base : Typ) (T : SmtType)
  deriving Inhabited

mutual
/-- The type with `b` in place of `a` in its predicates (`typeOps.replaceFromSymbols`). -/
def Typ.replace (a b : SmtTerm) : Typ → Typ
  | .other T => .other T
  | .param i T => .param i T
  | .fn ds t T => .fn (Typ.replaceL a b ds) (t.replace a b) T
  | .pi ps t T => .pi (Typ.replaceP a b ps) (t.replace a b) T
  | .refine x base p => .refine x (base.replace a b) (if x == a then p else replaceT a b 1000 p)
  | .sigma ps t T => .sigma (Typ.replaceP a b ps) (t.replace a b) T
  | .adt s as T => .adt s (Typ.replaceL a b as) T
  | .tuple ts T => .tuple (Typ.replaceL a b ts) T
  | .map d t T => .map (d.replace a b) (t.replace a b) T
  | .set t T => .set (t.replace a b) T
  | .bag t T => .bag (t.replace a b) T
def Typ.replaceL (a b : SmtTerm) : List Typ → List Typ
  | [] => []
  | t :: ts => t.replace a b :: Typ.replaceL a b ts
def Typ.replaceP (a b : SmtTerm) : List (SmtTerm × Typ) → List (SmtTerm × Typ)
  | [] => []
  | (x, t) :: ps => (x, t.replace a b) :: Typ.replaceP a b ps
end

/-- The type with the substitution `σ` applied in turn. -/
def Typ.subst (σ : List (SmtTerm × SmtTerm)) (t : Typ) : Typ :=
  σ.foldl (fun t (a, b) => t.replace a b) t

mutual
/-- Whether a predicate of the type satisfies `q` (`typeOps.exists`, of the refinements). -/
def Typ.anyPred (q : SmtTerm → Bool) : Typ → Bool
  | .other _ | .param _ _ => false
  | .fn ds t _ => Typ.anyPredL q ds || t.anyPred q
  | .pi ps t _ => Typ.anyPredP q ps || t.anyPred q
  | .refine _ base p => q p || base.anyPred q
  | .sigma ps t _ => Typ.anyPredP q ps || t.anyPred q
  | .adt _ as _ => Typ.anyPredL q as
  | .tuple ts _ => Typ.anyPredL q ts
  | .map d t _ => d.anyPred q || t.anyPred q
  | .set t _ | .bag t _ => t.anyPred q
def Typ.anyPredL (q : SmtTerm → Bool) : List Typ → Bool
  | [] => false
  | t :: ts => t.anyPred q || Typ.anyPredL q ts
def Typ.anyPredP (q : SmtTerm → Bool) : List (SmtTerm × Typ) → Bool
  | [] => false
  | (_, t) :: ps => t.anyPred q || Typ.anyPredP q ps
end

/-- The type mentions the variable `x` (`typeOps.variablesOf`). -/
def Typ.mentionsVar (x : SmtTerm) (t : Typ) : Bool := t.anyPred (mentions (· == x) 1000)

/-- The name of the class of the type in lower case words (`caseName`), as the tags have it. -/
def Typ.caseName : Typ → String
  | .other _ => "type"
  | .param _ _ => "type-parameter"
  | .fn _ _ _ => "function-type"
  | .pi _ _ _ => "pi-type"
  | .refine _ _ _ => "refinement-type"
  | .sigma _ _ _ => "sigma-type"
  | .adt _ _ _ => "adttype"
  | .tuple _ _ => "tuple-type"
  | .map _ _ _ => "map-type"
  | .set _ _ => "set-type"
  | .bag _ _ => "bag-type"

def Typ.isFn : Typ → Bool
  | .fn _ _ _ | .pi _ _ _ => true
  | _ => false

/-- The sort of the values of the type (`getType`). -/
def Typ.sort : Typ → SmtType
  | .other T | .param _ T | .fn _ _ T | .pi _ _ T | .sigma _ _ T | .adt _ _ T | .tuple _ T | .map _ _ T
  | .set _ T | .bag _ T => T
  | .refine _ base _ => base.sort

/-! ## What the generator is given -/

/-- A constructor of an ADT: its tester, and its fields, each with the variable that the types of the
others refer to it by, its selector and its type. The tester and the selectors are applied to the
value (`.Apply`). -/
structure ConsDef where
  tester : SmtTerm
  fields : List (SmtTerm × SmtTerm × Typ)

/-- `isCons(x, id)`: the test of the constructor, which is true for a sort with one constructor. -/
def ConsDef.test (c : ConsDef) (one : Bool) (x : SmtTerm) : SmtTerm :=
  if one then .Boolean true else .Apply c.tester x

/-- An ADT, at its type arguments. -/
structure SortDef where
  /-- the invariant of the sort, applied to the value (`sort.invariant`) -/
  invariant : Option SmtTerm := none
  /-- the sort is recursive (`isInductive`) -/
  recursive : Bool := false
  /-- the sort is a quotient, which the model doesn't cover -/
  quotient : Bool := false
  cons : List ConsDef

/-- The unrollings of types (`TypeUnrolling`). -/
inductive Unrolling where
  | free | contract | capture | read
  deriving DecidableEq, Inhabited

/-- The generators of typings (`TypingGenerator`). -/
inductive TGen where
  | free | contract | membership | capture
  deriving DecidableEq, Inhabited

def TGen.unrolling : TGen → Unrolling
  | .free => .free
  | .contract | .membership => .contract
  | .capture => .capture

def TGen.name : TGen → String
  | .free => "free"
  | .contract => "contract"
  | .membership => "membership"
  | .capture => "capture"

/-- `typingMode`: the mode of a typing marker. -/
def typingMode (g : TGen) (inDomain ground : Bool) : String :=
  g.name ++ (if inDomain then "-domain" else "") ++ (if ground then "-ground" else "")

/-- What the type generator is given of the program and of the encoding. -/
structure TOps where
  /-- the expression generator, for the predicates of refinements -/
  ops : Ops
  /-- the ADTs, by their name, type arguments and sort -/
  sortDef : String → List Typ → SmtType → Option SortDef
  /-- the selector of the `i`-th component (from 1) of a tuple of the sort `T` (`TupleSelect`) -/
  tupleSel : SmtType → Nat → SmtTerm
  /-- `Application(f, args)`, of a function of the sort -/
  apply : SmtType → SmtTerm → List SmtTerm → SmtTerm
  /-- `MapApply(m, k)`, of a map of the sort -/
  mapApply : SmtType → SmtTerm → SmtTerm → SmtTerm
  /-- the empty map of the sort with the default `d` -/
  emptyMap : SmtType → SmtTerm → SmtTerm
  /-- `MapUpdated(m, k, v)` -/
  mapUpdated : SmtType → SmtTerm → SmtTerm → SmtTerm → SmtTerm
  /-- `ElementOfSet(e, s)`, of a set of the sort -/
  member : SmtType → SmtTerm → SmtTerm → SmtTerm
  /-- the empty set of the sort -/
  emptySet : SmtType → SmtTerm
  /-- `SetUnion(FiniteSet(Seq(e)), r)` -/
  setAdd : SmtType → SmtTerm → SmtTerm → SmtTerm
  /-- `MultiplicityInBag(e, b)`, of a bag of the sort -/
  multiplicity : SmtType → SmtTerm → SmtTerm → SmtTerm
  /-- the empty bag of the sort -/
  emptyBag : SmtType → SmtTerm
  /-- `BagUnion(FiniteBag(Seq((e, m))), r)` -/
  bagAdd : SmtType → SmtTerm → SmtTerm → SmtTerm → SmtTerm
  /-- the typing marker of `x` in the type, in the mode (`typingMarker`) -/
  marker : String → Typ → SmtTerm → SmtTerm
  /-- the marker of the reads of a collection (`typingMarker(…, reads)`) -/
  readsMarker : String → Typ → SmtTerm → SmtTerm
  /-- the symbol of the inhabitedness of a type parameter (`storeTypeParameter`) and its marker -/
  typeParam : String → SmtTerm
  inhabited : String → SmtTerm
  /-- the typings of types that mention type parameters, which other templates unfold
  (`isParameterTyping`) -/
  parameterTyping : Typ → Bool := fun _ => false
  /-- the predicates whose clauses may falsify their path (`mayFalsifyPath`) -/
  falsifies : SmtTerm → Bool := fun _ => false
  /-- the class of the representation `x` in the quotient of the sort (`quotientClass`) -/
  quotClass : SmtType → SmtTerm → SmtTerm := fun _ x => x

namespace TOps

/-- Whether the unrolling `u` unrolls the type (`TypeUnrolling.unroll`), to the depth `n`. The sorts
that are being looked at, `seen`, aren't unrolled again, as the cache of the Scala code says while
it computes their entry. -/
def unroll (t : TOps) (u : Unrolling) : Nat → List SmtType → Typ → Bool
  | 0, _, _ => false
  | n + 1, seen, tp => match tp with
    | .adt s as T => match t.sortDef s as T with
      | none => false
      | some d =>
        ((u == .free || u == .read) && (d.invariant.isSome || d.quotient)) ||
        (!seen.contains T && d.cons.any fun c => c.fields.any fun f => t.unroll u n (T :: seen) f.2.2)
    | .set b _ | .bag b _ => u == .free || u == .capture || t.unroll u n seen b
    | .fn _ cod _ => u == .free || u == .capture || t.unroll u n seen cod
    | .pi _ cod _ => u == .free || u == .capture || t.unroll u n seen cod
    | .refine _ base _ => u != .capture || t.unroll u n seen base
    | .sigma ps cod _ => ps.any (fun p => t.unroll u n seen p.2) || t.unroll u n seen cod
    | .param _ _ => u == .free
    | .tuple ts _ => ts.any (t.unroll u n seen)
    | .map d cod _ => t.unroll u n seen d || t.unroll u n seen cod
    | .other _ => false

/-- `generator unroll tpe`. -/
def unrolls (t : TOps) (g : TGen) (tp : Typ) : Bool := t.unroll g.unrolling 100 [] tp

/-- `holdsQuotient(tpe)`: whether the values of the type are or hold values of quotients, other
than those that representations hold. The sorts looked at, `seen`, aren't looked at again. -/
def holdsQ (t : TOps) : Nat → List SmtType → Typ → Bool
  | 0, _, _ => false
  | n + 1, seen, tp => match tp with
    | .adt s as T => match t.sortDef s as T with
      | none => false
      | some d => d.quotient ||
        (!seen.contains T && d.cons.any fun c => c.fields.any fun f => t.holdsQ n (T :: seen) f.2.2)
    | .fn _ _ _ | .pi _ _ _ => false
    | .refine _ base _ => t.holdsQ n seen base
    | .sigma ps cod _ => ps.any (fun p => t.holdsQ n seen p.2) || t.holdsQ n seen cod
    | .tuple ts _ => ts.any (t.holdsQ n seen)
    | .map d cod _ => t.holdsQ n seen d || t.holdsQ n seen cod
    | .set b _ | .bag b _ => t.holdsQ n seen b
    | .param _ _ | .other _ => false

/-- `ownClasses(tpe, state)`: a value of a quantifier's domain that holds values of quotients is
checked to hold the representatives of their classes. -/
def ownClasses (t : TOps) (g : TGen) (inDomain : Bool) (reps : List String) (tp : Typ) : Bool :=
  inDomain && g == .contract && reps.isEmpty && t.holdsQ 100 [] tp

/-- `unrolls(tpe, state)` of `mkTypeClauses`. -/
def unrollsIn (t : TOps) (g : TGen) (inDomain : Bool) (reps : List String) (tp : Typ) : Bool :=
  t.unrolls g tp || t.ownClasses g inDomain reps tp

/-- `mayFalsifyPath(tpe)`. -/
def mayFalsify (t : TOps) (tp : Typ) : Bool := tp.anyPred t.falsifies

end TOps

/-- The state of the recursion of a check (`RecursionState`). -/
structure RState where
  adt : Bool := true
  map : Bool := true
  set : Bool := true
  bag : Bool := true
  /-- the quotients whose representations hold the value (`representations`) -/
  reps : List String := []

/-- A check: its result, over the symbols that its clauses define, and its source (`Check`). -/
structure Check where
  result : SmtTerm
  source : SmtTerm
  deriving Inhabited

namespace Check

def trivial : Check := ⟨.Boolean true, .Boolean true⟩

/-- The assumption `(assume c b)`, marked as `markAssumes` marks it. -/
def assumeT (c b : SmtTerm) : SmtTerm := .ite (.xor c (.Boolean false)) b b

/-- `assuming`: the check where `c` holds. -/
def assuming (k : Check) (c : SmtTerm) : Check := ⟨k.result, assumeT c k.source⟩

/-- `under`: the check on the path of `guard`, the blocker of `choice`. -/
def under (k : Check) (guard choice : SmtTerm) : Check :=
  ⟨impliesC 1000 guard k.result, impliesC 1000 choice k.source⟩

/-- `Check.and`. -/
def all (ks : List Check) : Check := ⟨andC (ks.map (·.result)), andC (ks.map (·.source))⟩

/-- `this and that`. -/
def and2 (a b : Check) : Check := all [a, b]

end Check

/-! ## The helpers -/

/-- `storeDefinition`: `symbol` is `value` under `guard`, and means `meaning`. -/
def G.definition (g symbol value meaning : SmtTerm) (cs : String) : G Unit := do
  G.guarded g (.eq symbol value) (cs, "definition")
  G.meaning symbol meaning

/-- `defineBlocker`: the blocker `b` is `value`, the conditions of its path. -/
def G.defineBlocker (value b : SmtTerm) (cs : String) : G Unit := do
  G.defn (.eq value b) (cs, "equation")
  G.meaning b value

/-- `guardedBy`: a blocker that holds where `p` and `cond` do, when `needed`. -/
def guardedBy (o : Ops) (p cond : SmtTerm) (needed : Bool) (cs : String) : G SmtTerm :=
  match cond with
  | .Boolean true => pure p
  | _ => if !needed then pure p else do
    let guard ← G.fresh o "b" .Bool
    G.define p guard cond cs
    pure guard

/-- `guardedResult`: the result `res` of a check under `guard`, bound to a fresh symbol under it. -/
def guardedResult (o : Ops) (p guard cond res : SmtTerm) (pfx cs : String) : G SmtTerm :=
  if guard == p then pure res else match res with
  | .Boolean _ => pure res
  | _ => do
    let e ← G.fresh o pfx .Bool
    G.definition guard e res (.ite cond res (.Boolean false)) cs
    pure e

/-- `membershipGuard`: a blocker under `p` that the solver sets freely, with its choice. -/
def membershipGuard (o : Ops) (p : SmtTerm) (cs : String) : G (SmtTerm × SmtTerm) := do
  let choice ← G.fresh o "choice" .Bool
  let w ← G.fresh o "b" .Bool
  G.defineBlocker (andC [p, choice]) w cs
  pure (w, choice)

/-- `elementGuard`: the check `body` of an element, under a blocker that holds where `member` does. -/
def elementGuard (o : Ops) (p member : SmtTerm) (cs : String) (body : SmtTerm → G Check) : G Check := do
  let w ← G.fresh o "b" .Bool
  G.define p w member cs
  let k ← body w
  pure ⟨impliesC 1000 w k.result, impliesC 1000 member k.source⟩

/-- `storeType`: the typing of `x`, which another template unfolds, named by a fresh symbol. -/
def storeType (t : TOps) (g : TGen) (tp : Typ) (x : SmtTerm) (inDomain ground : Bool) : G Check :=
  match g with
  | .capture => pure ⟨.Boolean true, t.marker "capture" tp x⟩
  | .membership => do
    let r ← G.fresh t.ops "tp" .Bool
    let m := t.marker (typingMode .membership true false) tp x
    G.meaning r m
    pure ⟨r, m⟩
  | g => do
    let r ← G.fresh t.ops "tp" .Bool
    let domain := inDomain && (ground || !tp.isFn)
    let m := t.marker (typingMode g domain (ground && domain)) tp x
    G.meaning r m
    pure ⟨r, m⟩

/-- `storeReads`: the typing of the reads of a collection, where its elements need it. -/
def storeReads (t : TOps) (g : TGen) (tp elem : Typ) (x : SmtTerm) (inDomain : Bool) : G Check :=
  if !(g == .free || (g == .contract && !inDomain)) || !t.unroll .read 100 [] elem then pure .trivial
  else do
    let r ← G.fresh t.ops "tp" .Bool
    let m := t.readsMarker (typingMode g false false) tp x
    G.meaning r m
    pure ⟨r, m⟩

/-! ## The generator -/

/-- Where the checks of functions, maps, sets and bags are made at values that the solver picks. -/
def byMembers (g : TGen) (inDomain ground : Bool) : Bool :=
  g == .membership || (inDomain && (g == .contract || ground))

mutual
/-- `rec` of `mkTypeClauses`: the check that `x` lies in `tp` on the path `p`, by the generator `g`,
to the depth `n`. -/
def trec (t : TOps) (g : TGen) (inDomain ground : Bool) : Nat → SmtTerm → Typ → SmtTerm → RState → G Check
  | 0, _, _, x, _ => do G.outside x; pure .trivial
  | n + 1, p, tp, x, st =>
    let cs := "type-" ++ tp.caseName
    if !t.unrollsIn g inDomain st.reps tp then pure .trivial else
    if g == .free && !inDomain && t.parameterTyping tp then storeType t g tp x false false else
    match tp with
    | .fn ds cod T =>
      if byMembers g inDomain ground then
        trecFn t g inDomain ground n p (ds.map fun d => (.None, d)) false cod T x st cs
      else storeType t g tp x inDomain ground
    | .pi ps cod T =>
      if byMembers g inDomain ground then trecFn t g inDomain ground n p ps true cod T x st cs
      else storeType t g tp x inDomain ground
    | .map d cod T =>
      if !t.unrolls .contract d && byMembers g inDomain ground then do
        let (w, choice) ← membershipGuard t.ops p cs
        let key ← G.fresh t.ops "key" d.sort
        let k ← trec t g inDomain ground n w cod (t.mapApply T x key) st
        pure (k.under w choice)
      else if !st.map then storeType t g tp x inDomain ground
      else trecMap t g inDomain ground n p tp d cod T x st cs
    | .set b T =>
      if g == .membership || (inDomain && g == .contract) then do
        let e ← G.fresh t.ops "elem" b.sort
        elementGuard t.ops p (t.member T e x) cs fun w => trec t g inDomain ground n w b e st
      else if !st.set then storeType t g tp x inDomain ground
      else trecSet t g inDomain ground n p tp b T x st cs
    | .bag b T =>
      if g == .membership || (inDomain && g == .contract) then do
        let e ← G.fresh t.ops "elem" b.sort
        elementGuard t.ops p (.gt (t.multiplicity T e x) (.Numeral 0)) cs fun w =>
          trec t g inDomain ground n w b e st
      else if !st.bag then storeType t g tp x inDomain ground
      else trecBag t g inDomain ground n p tp b T x st cs
    | .param i _ =>
      if g == .free then do
        G.meaning (t.typeParam i) (t.inhabited i)
        pure ⟨t.typeParam i, t.inhabited i⟩
      else do G.outside x; pure .trivial
    | .refine v base pred => do
      let lt ← G.fresh t.ops "lt" base.sort
      G.guarded p (.eq lt x) (cs, "guarded")
      G.meaning lt x
      let kb ← trec t g inDomain ground n p base x st
      let pv ← guardedBy t.ops p kb.result (t.falsifies pred) cs
      let predV := replaceT v lt 1000 pred
      let predX := replaceT v x 1000 pred
      let assumed := g != .membership && !inDomain && base.sort != .Bool &&
        mentions (fun e => match e with | .forall .. => true | _ => false) 1000 pred
      if assumed then do
        let (w, choice) ← membershipGuard t.ops pv cs
        let q ← rec t.ops (genFuel predV) w [] predV (some true)
        G.guarded w q (cs, "assumed-refinement")
        pure (kb.and2 ((Check.mk w predX).under pv choice))
      else do
        let q ← rec t.ops (genFuel predV) pv [] predV none
        let r ← guardedResult t.ops p pv kb.result q "rr" cs
        pure (kb.and2 ⟨r, predX⟩)
    | .sigma ps cod T => do
      let (σ, ks) ← trecSigma t g inDomain ground n p ps 1 T x st [] [] cs
      let cond := (Check.all ks).result
      let tv ← guardedBy t.ops p cond (t.mayFalsify cod) cs
      let kt ← trec t g inDomain ground n tv (cod.subst σ) (.Apply (t.tupleSel T (ps.length + 1)) x) st
      let r ← guardedResult t.ops p tv cond kt.result "sr" cs
      pure (Check.all (ks ++ [⟨r, kt.source⟩]))
    | .adt s as T =>
      match t.sortDef s as T with
      | none => do G.outside x; pure .trivial
      | some d => do
        let sortInv := (if g == .free then d.invariant.map (.Apply · x) else none).toList
        let nested := st.reps.contains s
        let fst := if d.quotient then { st with reps := st.reps ++ [s] } else st
        -- a free value of a quotient, or one whose classes are checked, is the class of its
        -- representative (`abs`); what relates it to the other values of its type is a typing of
        -- the quotient templates, which makes no clause
        let quotInv ← if (g == .free && d.quotient && !nested) ||
            (d.quotient && t.ownClasses g inDomain st.reps tp) then do
          let abs ← G.fresh t.ops "abs" T
          G.definition p abs (t.quotClass T x) x cs
          pure [SmtTerm.eq x abs]
        else pure []
        let inv := andC (quotInv ++ sortInv)
        if d.quotient && !t.unrolls g tp then pure (Check.mk inv inv) else
        if d.recursive && !st.adt then do
          let k ← storeType t g tp x inDomain ground
          pure ((Check.mk inv inv).and2 k)
        else do
          let e ← G.fresh t.ops "e" .Bool
          -- a check of the value of a quotient reads the representation it is built from
          let value ← if d.quotient && !nested && (g == .contract || g == .membership) then do
            let rep ← G.fresh t.ops "rep" T
            -- the definition of the representative by its meaning, which the checker adds as a
            -- step (`addDefinitions`), as of those that `quotRep` reads; Inox prints no clause of it
            G.guarded p (.eq rep x) repTag
            G.meaning rep x
            pure rep
          else pure x
          let fst := { fst with adt := d.quotient && st.adt }
          let stored ← trecCons t g inDomain ground n p value e fst (d.cons.length == 1) d.cons cs
          let branches (f : Check → SmtTerm) : SmtTerm :=
            stored.foldr (fun (tst, k) rest => .ite tst (f k) rest) (.Boolean true)
          G.meaning e (branches (·.result))
          if stored.isEmpty then pure ((Check.mk inv inv).and2 .trivial)
          else pure ((Check.mk inv inv).and2 ⟨e, branches (·.source)⟩)
    | .tuple ts T => do
      let ks ← trecTuple t g inDomain ground n p ts T 1 x st
      pure (Check.all ks)
    | .other _ => do G.outside x; pure .trivial
  termination_by n _ _ _ _ => (n, 0, 0)

/-- The function and pi cases: the check at fresh arguments, assumed to lie in the domain under the
guard `w`, of the application. The parameters of a pi type are substituted in the later types
(`dep`). -/
def trecFn (t : TOps) (g : TGen) (inDomain ground : Bool) (n : Nat) (p : SmtTerm)
    (ps : List (SmtTerm × Typ)) (dep : Bool) (cod : Typ) (T : SmtType) (x : SmtTerm) (st : RState) (cs : String) : G Check := do
  let (w, choice) ← membershipGuard t.ops p cs
  let (args, σ, doms) ← trecParams t n w ps dep [] [] [] cs
  let k ← trec t g inDomain ground n w (cod.subst σ) (t.apply T x args) st
  pure ((doms.foldr (fun d k => k.assuming d) k).under w choice)
  termination_by (n, 3, 0)

/-- The parameters of a function or pi type: a fresh argument each, typed as a free value under
`w` (a nested `mkTypeClauses` by the `FreeGenerator`). -/
def trecParams (t : TOps) (n : Nat) (w : SmtTerm) : List (SmtTerm × Typ) → Bool → List SmtTerm →
    List (SmtTerm × SmtTerm) → List SmtTerm → String → G (List SmtTerm × List (SmtTerm × SmtTerm) × List SmtTerm)
  | [], _, args, σ, doms, _ => pure (args, σ, doms)
  | (v, T) :: ps, dep, args, σ, doms, cs => do
    let T' := T.subst σ
    let a ← G.fresh t.ops "x" T'.sort
    let q ← typeCheck t .free false false n w T' a
    G.guarded w q (cs, "guarded")
    trecParams t n w ps dep (args ++ [a]) (if dep then σ ++ [(v, a)] else σ) (doms ++ [t.marker "free" T' a]) cs
  termination_by ps _ _ _ _ _ => (n, 2, ps.length)

/-- The components of a dependent tuple but its last: the `i`-th is bound to a fresh symbol, whose
type has the earlier components in place of their variables, and is checked under their checks
where it depends on them. -/
def trecSigma (t : TOps) (g : TGen) (inDomain ground : Bool) (n : Nat) (p : SmtTerm) :
    List (SmtTerm × Typ) → Nat → SmtType → SmtTerm → RState → List (SmtTerm × SmtTerm) → List Check → String →
    G (List (SmtTerm × SmtTerm) × List Check)
  | [], _, _, _, _, σ, ks, _ => pure (σ, ks)
  | (v, T) :: ps, i, S, x, st, σ, ks, cs => do
    let sel := SmtTerm.Apply (t.tupleSel S i) x
    let lt ← G.fresh t.ops "lt" T.sort
    G.guarded p (.eq lt sel) (cs, "guarded")
    G.meaning lt sel
    let dependent := σ.any fun (a, _) => T.mentionsVar a
    let k ← if !dependent then trec t g inDomain ground n p T sel st else do
      let cond := (Check.all ks).result
      let pv ← guardedBy t.ops p cond (t.mayFalsify T) cs
      let k ← trec t g inDomain ground n pv (T.subst σ) sel st
      let r ← guardedResult t.ops p pv cond k.result "sr" cs
      pure { k with result := r }
    trecSigma t g inDomain ground n p ps (i + 1) S x st (σ ++ [(v, lt)]) (ks ++ [k]) cs
  termination_by ps _ _ _ _ _ _ _ => (n, 1, ps.length)

/-- The constructors of an ADT: those with a field to check, each under a blocker of its tester,
with the checks of its fields, which the result `e` of the check is under it. -/
def trecCons (t : TOps) (g : TGen) (inDomain ground : Bool) (n : Nat) (p x e : SmtTerm) (st : RState)
    (one : Bool) : List ConsDef → String → G (List (SmtTerm × Check))
  | [], _ => pure []
  | c :: cs', cs =>
    if c.fields.any (fun f => t.unrollsIn g inDomain st.reps f.2.2) then do
      let b ← G.fresh t.ops "b" .Bool
      G.define p b (c.test one x) cs
      let σ := c.fields.map fun (v, sel, _) => (v, SmtTerm.Apply sel x)
      let ks ← trecFields t g inDomain ground n b x σ st c.fields
      let k := Check.all ks
      G.guarded b (.eq e k.result) (cs, "guarded")
      let rest ← trecCons t g inDomain ground n p x e st one cs' cs
      pure ((c.test one x, k) :: rest)
    else do
      if inDomain then G.guarded p (.imp (c.test one x) e) (cs, "guarded")
      trecCons t g inDomain ground n p x e st one cs' cs
  termination_by l _ => (n, 2, l.length)

/-- The fields of a constructor, whose types have the fields of the value in place of their
variables. -/
def trecFields (t : TOps) (g : TGen) (inDomain ground : Bool) (n : Nat) (b x : SmtTerm)
    (σ : List (SmtTerm × SmtTerm)) (st : RState) : List (SmtTerm × SmtTerm × Typ) → G (List Check)
  | [] => pure []
  | (_, sel, T) :: fs => do
    let k ← trec t g inDomain ground n b (T.subst σ) (.Apply sel x) st
    let ks ← trecFields t g inDomain ground n b x σ st fs
    pure (k :: ks)
  termination_by l => (n, 1, l.length)

/-- The components of a tuple. -/
def trecTuple (t : TOps) (g : TGen) (inDomain ground : Bool) (n : Nat) (p : SmtTerm) :
    List Typ → SmtType → Nat → SmtTerm → RState → G (List Check)
  | [], _, _, _, _ => pure []
  | T :: ts, S, i, x, st => do
    let k ← trec t g inDomain ground n p T (.Apply (t.tupleSel S i) x) st
    let ks ← trecTuple t g inDomain ground n p ts S (i + 1) x st
    pure (k :: ks)
  termination_by l _ _ _ _ => (n, 1, l.length)

/-- A map: empty, or the update of a smaller one, picked freely. -/
def trecMap (t : TOps) (g : TGen) (inDomain ground : Bool) (n : Nat) (p : SmtTerm) (tp d cod : Typ)
    (T : SmtType) (x : SmtTerm) (st : RState) (cs : String) : G Check := do
  let b1 ← G.fresh t.ops "b" .Bool
  let b2 ← G.fresh t.ops "b" .Bool
  let c ← G.fresh t.ops "condMapEmpty" .Bool
  let r ← G.fresh t.ops "mapRes" .Bool
  let key ← G.fresh t.ops "mapKey" d.sort
  let value ← G.fresh t.ops "mapValue" cod.sort
  let dflt ← G.fresh t.ops "mapDefault" cod.sort
  let rest ← G.fresh t.ops "mapRest" tp.sort
  let isEmpty := SmtTerm.eq x (t.emptyMap T dflt)
  G.guarded p (.eq c isEmpty) (cs, "guarded")
  G.meaning c isEmpty
  G.defineBlocker (andC [p, c]) b1 cs
  G.defineBlocker (andC [p, notC c]) b2 cs
  G.guarded b1 r (cs, "guarded")
  let asm := SmtTerm.eq x (t.mapUpdated T rest key value)
  G.guarded b2 asm (cs, "assumption")
  let k1 ← trec t g inDomain ground n b2 tp rest { st with map := false }
  let k2 ← trec t g inDomain ground n b2 d key st
  let k3 ← trec t g inDomain ground n b2 cod value st
  let pts := ((k1.and2 k2).and2 k3).assuming asm
  G.definition b2 r pts.result (.ite c (.Boolean true) pts.result) cs
  let kd ← trec t g inDomain ground n p cod dflt st
  let kr ← storeReads t g tp cod x inDomain
  pure ((kd.and2 ⟨r, .ite isEmpty (.Boolean true) pts.source⟩).and2 kr)
  termination_by (n, 1, 0)

/-- A set: empty, or the union of an element and of a smaller one, picked freely. -/
def trecSet (t : TOps) (g : TGen) (inDomain ground : Bool) (n : Nat) (p : SmtTerm) (tp b : Typ)
    (T : SmtType) (x : SmtTerm) (st : RState) (cs : String) : G Check := do
  let b1 ← G.fresh t.ops "b" .Bool
  let b2 ← G.fresh t.ops "b" .Bool
  let c ← G.fresh t.ops "condSetEmpty" .Bool
  let r ← G.fresh t.ops "setRes" .Bool
  let elem ← G.fresh t.ops "setElem" b.sort
  let rest ← G.fresh t.ops "setRest" tp.sort
  let isEmpty := SmtTerm.eq x (t.emptySet T)
  G.guarded p (.eq c isEmpty) (cs, "guarded")
  G.meaning c isEmpty
  G.defineBlocker (andC [p, c]) b1 cs
  G.defineBlocker (andC [p, notC c]) b2 cs
  G.guarded b1 r (cs, "guarded")
  let asm := SmtTerm.eq x (t.setAdd T elem rest)
  G.guarded b2 asm (cs, "assumption")
  let kr ← trec t g inDomain ground n b2 tp rest { st with set := false }
  let ke ← trec t g inDomain ground n b2 b elem st
  let pts := (Check.mk (andC [kr.result, ke.result]) (andC [ke.source, kr.source])).assuming asm
  G.definition b2 r pts.result (.ite c (.Boolean true) pts.result) cs
  let kreads ← storeReads t g tp b x inDomain
  pure ((Check.mk r (.ite isEmpty (.Boolean true) pts.source)).and2 kreads)
  termination_by (n, 1, 0)

/-- A bag: empty, or the union of an element, of a positive multiplicity, and of a smaller one. -/
def trecBag (t : TOps) (g : TGen) (inDomain ground : Bool) (n : Nat) (p : SmtTerm) (tp b : Typ)
    (T : SmtType) (x : SmtTerm) (st : RState) (cs : String) : G Check := do
  let b1 ← G.fresh t.ops "b" .Bool
  let b2 ← G.fresh t.ops "b" .Bool
  let c ← G.fresh t.ops "condBagEmpty" .Bool
  let r ← G.fresh t.ops "bagRes" .Bool
  let elem ← G.fresh t.ops "bagElem" b.sort
  let mult ← G.fresh t.ops "bagMult" .Int
  let rest ← G.fresh t.ops "bagRest" tp.sort
  let isEmpty := SmtTerm.eq x (t.emptyBag T)
  G.guarded p (.eq c isEmpty) (cs, "guarded")
  G.meaning c isEmpty
  G.defineBlocker (andC [p, c]) b1 cs
  G.defineBlocker (andC [p, notC c]) b2 cs
  G.guarded b1 r (cs, "guarded")
  let asm := SmtTerm.eq x (t.bagAdd T elem mult rest)
  G.guarded b2 asm (cs, "assumption")
  let pos := SmtTerm.gt mult (.Numeral 0)
  G.guarded b2 pos (cs, "assumption")
  let k1 ← trec t g inDomain ground n b2 tp rest { st with bag := false }
  let k2 ← trec t g inDomain ground n b2 b elem st
  let k3 ← trec t g inDomain ground n b2 (.other .Int) mult st
  let pts := (((k1.and2 k2).and2 k3).assuming pos).assuming asm
  G.definition b2 r pts.result (.ite c (.Boolean true) pts.result) cs
  let kreads ← storeReads t g tp b x inDomain
  pure ((Check.mk r (.ite isEmpty (.Boolean true) pts.source)).and2 kreads)
  termination_by (n, 1, 0)

/-- `mkTypeClauses`: the result of the check that `x` lies in `tp` on the path `p`, whose source is
the meaning of its typing (`typingSource`). -/
def typeCheck (t : TOps) (g : TGen) (inDomain ground : Bool) (n : Nat) (p : SmtTerm) (tp : Typ) (x : SmtTerm) :
    G SmtTerm := do
  let k ← trec t g inDomain ground n p tp x {}
  G.meaning (t.marker (typingMode g inDomain ground) tp x) k.source
  pure k.result
  termination_by (n, 1, 0)
  decreasing_by all_goals (simp_wf; first | omega | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.right; omega) | skip)
end

/-- The depth to which the type generator walks a type. -/
def typeFuel : Nat := 64

/-- The clauses of the typing of `x` in `tp` under the blocker `start`, as `mkClauses1` makes them
(`(=> start p)`, tagged `typing/holds`): the typings of the free variables of an instance. -/
def typeClauses (t : TOps) (g : TGen) (start : SmtTerm) (tp : Typ) (x : SmtTerm) (next : Nat := 0) :
    Clauses × Nat :=
  let (p, s) := (typeCheck t g false false typeFuel start tp x).run { next }
  let c := s.clauses
  ({ c with guarded := c.guarded ++ [(start, p, ("typing", "holds"))] }, s.next)

/-- The clauses of the template of a typing (`ConstraintTemplate`), of its result `result`:
`(=> start (= result p))`, tagged `typing/result`. -/
def constraintClauses (t : TOps) (g : TGen) (inDomain ground : Bool) (start result : SmtTerm) (tp : Typ)
    (x : SmtTerm) (next : Nat := 0) : Clauses × Nat :=
  let (p, s) := (typeCheck t g inDomain ground typeFuel start tp x).run { next }
  let c := s.clauses
  ({ c with guarded := c.guarded ++ [(start, .eq result p, ("typing", "result"))] }, s.next)

end Inox.Rules.Coverage.Gen
