/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FLocal
import Inox.Joined.PiTypings
import Inox.LocalTyping
import Inox.Joined.Up

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Value → Int}

/-! ## Witnesses of existentials -/

/-- The kind of the values of a parameter of a quantifier that a variable of the query may
witness: the integers or the Booleans. -/
def witKind : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .prim
  | _ => none

/-- The kind of the values of a parameter of a quantifier that a variable of the query may
witness, which is of the value that the witness is lowered to: the integers, the Booleans, or any
values, those of a sort of closed type arguments. -/
def ewitKind : Ty → Option LK
  | .ADTType _ tps => if closedTys tps then some .any else none
  | T => witKind T

theorem ewitKind_of {T : Ty} {k : LK} (h : witKind T = some k) : ewitKind T = some k := by
  unfold ewitKind
  split
  · simp [witKind] at h
  · exact h

/-- The kinds of the components of a tuple that a variable of the query may witness. -/
def witKinds : List Ty → Option (List LK)
  | [] => some []
  | T :: Ts => match witKind (baseTy T), witKinds Ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none

/-- The kind of the values of a parameter of a quantifier that a variable of the query may
witness, where the quantifier is false: those of `witKind`, and tuples of these, which the
dependent pairs of a first component and of a second one that may depend on it are. -/
def witKindT : Ty → Option LK
  | .TupleType Ts => (witKinds Ts).map .tuple
  | .SigmaType [.Param _ A] U => (witKinds [A, U]).map .tuple
  | T => ewitKind T

/-- The type of the variable of the query that witnesses a parameter of the type `T`, where
`witKindT` gives it a kind: its components without their refinements. -/
def witTy : Ty → Ty
  | .TupleType Ts => .TupleType (Ts.map baseTy)
  | .SigmaType [.Param _ A] U => .TupleType [baseTy A, baseTy U]
  | T => T

theorem witKindT_of {U : Ty} {k : LK} (h : witKind U = some k) : witKindT U = some k := by
  cases U <;> simp [witKind] at h <;> simp [witKindT, ewitKind, witKind, h]

/-- The kind of the values of a parameter of a quantifier of function values that a variable of
the query may witness: the code of the closure, which the function of `cg` of its type applies. -/
def witFnKind (cg : List (Ty × Id)) : Ty → Option LK
  | T@(.FunctionType _ _) | T@(.PiType _ _) => (fnTyGraph cg T).map .code
  | _ => none

/-- The variable of the query that `ω` matches with the parameter `x` of the type `T`, where it
may witness it, with its kind: that of the type that `T` refines, if it is a refinement. -/
def witVar (cg : List (Ty × Id)) (ω : List (Id × Id)) (x : Id) (T : Ty) : Option (Id × LK) :=
  match ω.lookup x, witKindT (baseTy T) with
  | some y, some k => some (y, k)
  | some y, none => (witFnKind cg (baseTy T)).map (y, ·)
  | _, _ => none

/-- `Γ` under the parameters `ps` of a quantifier: each is the variable of the query that
witnesses it, or isn't lowered. -/
def wctx (Γ : Id → Option (Expr × LK)) (cg : List (Ty × Id)) (ω : List (Id × Id)) :
    List Param → Id → Option (Expr × LK)
  | [] => Γ
  | .Param x T :: ps =>
    bindCtx (wctx Γ cg ω ps) x ((witVar cg ω x T).map fun (y, k) => (.Variable y, k))

/-- The variables of the query that witness the parameters `ps`, with the values `vs`. -/
def named (cg : List (Ty × Id)) (ω : List (Id × Id)) : List Param → List Value → List (Id × Value)
  | .Param x T :: ps, v :: vs =>
    ((witVar cg ω x T).map fun (y, _) => (y, v)).toList ++ named cg ω ps vs
  | _, _ => []

/-- The variables of the query that witness the parameters `ps`, with their types. -/
def keysOf (cg : List (Ty × Id)) (ω : List (Id × Id)) : List Param → List (Id × Ty)
  | .Param x T :: ps => ((witVar cg ω x T).map fun (y, _) => (y, witTy (baseTy T))).toList ++
    keysOf cg ω ps
  | [] => []

/-- All the variables of the query that `ω` matches with `x`, the first of which is the one of
`ω.lookup`. -/
def lookAll (x : Id) : List (Id × Id) → List Id
  | [] => []
  | (a, b) :: ω => match x == a with
    | true => b :: lookAll x ω
    | false => lookAll x ω

theorem lookAll_head (x : Id) : ∀ ω : List (Id × Id), (lookAll x ω).head? = ω.lookup x
  | [] => rfl
  | (a, b) :: ω => by
    simp only [lookAll, List.lookup]
    split <;> simp [*, lookAll_head x ω]

/-- The variables of the query after the first that `ω` matches with the one parameter of a
quantifier, with its value `v`: where the body of the quantifier is a conjunction that the
generator splits, a variable witnesses the parameter in each conjunct, and all are of the value
of the one witness of the quantifier. -/
def more (ω : List (Id × Id)) : List Param → List Value → List (Id × Value)
  | [.Param x T], [v] => match witKind (baseTy T) with
    | some _ => (lookAll x ω).tail.map fun y => (y, v)
    | none => []
  | _, _ => []

/-- The variables of `more`, with their types. -/
def moreKeys (ω : List (Id × Id)) : List Param → List (Id × Ty)
  | [.Param x T] => match witKind (baseTy T) with
    | some _ => (lookAll x ω).tail.map fun y => (y, baseTy T)
    | none => []
  | _ => []

/-- The environment `env` where the parameters `ps` are of the values `vs`. -/
def extEnv (env : Env) (ps : List Param) (vs : List Value) : Env :=
  match env, bind_all (param_ids ps) vs with
  | .Env tys vars, .Ok bs => .Env tys (append_env bs vars)
  | e, _ => e

theorem extEnv_types (env : Env) (ps : List Param) (vs : List Value) :
    env_types (extEnv env ps vs) = env_types env := by
  unfold extEnv; split <;> rfl

open Classical in
/-- Values of the parameters `ps` that make `body` false, with the least fuel where some do. -/
noncomputable def witness (O : Oracle) (P : Program) (env : Env) (ps : List Param)
    (body : Expr) : List Value :=
  if h : ∃ n : Nat, ∃ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
      ftinstance noGraph O P n env ps vs body = .Ok false then
    Classical.choose (Nat.find_spec h)
  else []

/-- The variables of the query that witness the parameters of the quantifiers of `e`, with
their values: those of `e`, a quantifier, and those of its body, where it is false, under
double negations, in the conclusions of implications and in the operands of disjunctions. -/
noncomputable def wits (O : Oracle) (P : Program) (cg : List (Ty × Id)) (ω : List (Id × Id)) :
    Env → Expr → List (Id × Value)
  | env, .Forall ps body =>
    named cg ω ps (witness O P env ps body) ++ (more ω ps (witness O P env ps body) ++
      wits O P cg ω (extEnv env ps (witness O P env ps body)) body)
  | env, .Not (.Not e) => wits O P cg ω env e
  | env, .PropImplies _ r => wits O P cg ω env r
  | env, .PropOr ps => ps.attach.flatMap fun ⟨p, _⟩ => wits O P cg ω env p
  | env, .PropAnd ps => ps.attach.flatMap fun ⟨p, _⟩ => wits O P cg ω env p
  | _, _ => []

/-- The variables of the query that witness the parameters of the quantifiers of `e`, with
their types. -/
def witKeys (cg : List (Ty × Id)) (ω : List (Id × Id)) : Expr → List (Id × Ty)
  | .Forall ps body => keysOf cg ω ps ++ (moreKeys ω ps ++ witKeys cg ω body)
  | .Not (.Not e) => witKeys cg ω e
  | .PropImplies _ r => witKeys cg ω r
  | .PropOr ps => ps.attach.flatMap fun ⟨p, _⟩ => witKeys cg ω p
  | .PropAnd ps => ps.attach.flatMap fun ⟨p, _⟩ => witKeys cg ω p
  | _ => []

open Classical in
/-- The values of the arguments `es`, where they have some with some fuel. -/
noncomputable def argVals (O : Oracle) (P : Program) (env : Env) (es : List Expr) : List Value :=
  if h : ∃ n : Nat, ∃ vs, feval noGraph O P n env (.Tuple es) = .Ok (.TupleV vs) then
    Classical.choose (Classical.choose_spec h)
  else []

/-- `wits`, where a call of a function of `P` is its body, where its parameters are the values of
its arguments, and the parameters of a quantifier that it is are at the instance of the type
arguments. -/
noncomputable def witsC (O : Oracle) (P : Program) (cg : List (Ty × Id)) (ω : List (Id × Id)) (env : Env) :
    Expr → List (Id × Value)
  | .FunctionInvocation f tps es => match P with
    | .Program fns _ _ _ _ _ => match lookup_fun fns f with
      | .Ok (.FunDef _ tparams ps _ _ body) => match bind_all ps (argVals O P env es) with
        | .Ok bs => wits O P (if tps = [] then cg else []) ω
          (.Env (bind_types tparams tps (env_types env)) bs) (instQ (tparams.zip tps) body)
        | _ => []
      | _ => []
  | e => wits O P cg ω env e

/-- `witKeys`, where a call of a function of `fns` is its body. -/
def witKeysC (fns : List FunDef) (cg : List (Ty × Id)) (ω : List (Id × Id)) : Expr → List (Id × Ty)
  | .FunctionInvocation f tps _ => match lookup_fun fns f with
    | .Ok (.FunDef _ tparams _ _ _ body) =>
      witKeys (if tps = [] then cg else []) ω (instQ (tparams.zip tps) body)
    | _ => []
  | e => witKeys cg ω e

/-- `witKeysC` of the functions of `P`. -/
def witKeysP (P : Program) (cg : List (Ty × Id)) (ω : List (Id × Id)) (e : Expr) : List (Id × Ty) :=
  match P with
  | .Program fns _ _ _ _ _ => witKeysC fns cg ω e

theorem witKeysP_forall {P : Program} {cg : List (Ty × Id)} {ω : List (Id × Id)} {ps : List Param}
    {b : Expr} : witKeysP P cg ω (.Forall ps b) = witKeys cg ω (.Forall ps b) := by
  cases P; rfl

/-- `e` without the double negations around it. -/
def stripNN : Nat → Expr → Expr
  | n + 1, .Not (.Not e) => stripNN n e
  | _, e => e

/-- The refinements of the type `T`, the innermost first: the variable, the type that is refined
and the predicate of each. -/
def refsOf : Nat → Ty → List (Id × Ty × Expr)
  | n + 1, .RefinementType y U p => refsOf n U ++ [(y, U, p)]
  | _, _ => []

/-- Whether the predicates of the refinements `rs`, of the variable `k` of the query, are
lowered to the expressions `τs`, in order. -/
def typsCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (k : Id) :
    List (Id × Ty × Expr) → List Expr → Bool
  | [], [] => true
  | (y, U, p) :: rs, t :: τs =>
    lowersCheck S 1000 (wctx Γ [] [(y, k)] [.Param y U]) p t .prim && heldE S.held p &&
      typsCheck S Γ k rs τs
  | _, _ => false

theorem typsCheck_held {S : LSig} {Γ : Id → Option (Expr × LK)} {k : Id} :
    ∀ (rs : List (Id × Ty × Expr)) (τs : List Expr), typsCheck S Γ k rs τs = true →
      ∀ r ∈ rs, heldE S.held r.2.2 = true
  | [], _, _, r, hr => by simp at hr
  | (y, U, p) :: rs, t :: τs, h, r, hr => by
    simp only [typsCheck, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1.2
    · exact typsCheck_held rs τs h.2 r hr
  | _ :: _, [], h, _, _ => by simp [typsCheck] at h

/-- Whether `τ` is what the typing of the variable `k` of the query at the type `T` is lowered
to: the predicate of its refinement, or the conjunction of those of its refinements, the
innermost first. -/
def typCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (k : Id) (T : Ty) (τ : Expr) : Bool :=
  typsCheck S Γ k (refsOf 100 T) [τ] ||
    match τ with
    | .And τs => typsCheck S Γ k (refsOf 100 T) τs
    | _ => false

/-- Whether the conjunct `c` of the body of a quantifier of the parameter `x` of the type `T` is
lowered to `b`, where the variable `k` of the query witnesses `x`: under the typing of `k`, if
`T` is refined. -/
def pairCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (x : Id) (T : Ty) (k : Id) (c b : Expr) :
    Bool :=
  match refsOf 100 T with
  | [] => lowersCheck S 1000 (wctx Γ [] [(x, k)] [.Param x T]) c b .prim ||
    piPairCheck S (wctx Γ [] [(x, k)] [.Param x T]) x T c b
  | _ :: _ => match b with
    | .Implies τ b'' =>
      typCheck S Γ k T τ && lowersCheck S 1000 (wctx Γ [] [(x, k)] [.Param x T]) c b'' .prim
    | _ => false

/-- Whether the conjuncts `cs` of the body of a quantifier of the parameter `x` are lowered to
`bs`, each where the variable of `ks` at its position witnesses `x`: the generator makes a
quantifier of each conjunct, whose counterexample has a variable of its own. -/
def splitCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (x : Id) (T : Ty) :
    List Id → List Expr → List Expr → Bool
  | [], [], [] => true
  | k :: ks, c :: cs, b :: bs => pairCheck S Γ x T k c b && splitCheck S Γ x T ks cs bs
  | _, _, _ => false

/-- The constructors of the sort `s` of the constructors `cs`, with their fields, as
`lookup_ctor` finds them. -/
def sortCtors (cs : List Constructor) (s : Id) : List (Id × List Param) :=
  cs.filterMap fun
    | .Constructor c _ _ => match lookup_ctor cs c with
      | .Ok (.Constructor _ s' fs) => if s' = s then some (c, fs) else none
      | _ => none

/-- The type parameters of the sort `s` of the sorts `ss` with the type arguments `tps`. -/
def sortSub (ss : List ADTSort) (s : Id) (tps : List Ty) : List (Id × Ty) :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => tparams.zip tps
  | _ => []

/-- The variable and the predicate of the refinement of the integers that the type `T` of a field
is, or the type argument of `σ` of its type parameter. -/
def fieldRef (σ : List (Id × Ty)) : Option Ty → Option (Id × Expr)
  | some (.RefinementType y .IntegerType q) => some (y, q)
  | some (.TypeParameter a) => match σ.lookup a with
    | some (.RefinementType y .IntegerType q) => some (y, q)
    | _ => none
  | _ => none

/-- What the conjunct `a` of the typing of a variable of the query, of the field `f` of the
fields `fs` where the type parameters are those of `σ`, is lowered from: `true`, or the
refinement of the field, of the integers by a predicate of `pIntKind`, where its variable is the
selection of the field of `x`. -/
def refIn (x : Id) (σ : List (Id × Ty)) (fs : List Param) (f : Id) : Expr → Option Expr
  | .BooleanLiteral true => some (.BooleanLiteral true)
  | _ => match fieldRef σ (fieldTy fs f) with
    | some (y, q) =>
      if pIntKind y q = some false then some (.Let y (.ADTSelector (.Variable x) f) q) else none
    | none => none

/-- The invariant of the sort without type parameters of the field `g` of the fields `fs`, at
`e'`: none where the field is of no such sort. -/
def fieldInv (ss : List ADTSort) (fs : List Param) (g : Id) (e' : Expr) : Option Expr :=
  match fieldTy fs g with
  | some (.ADTType s' []) => match lookup_sort ss s' with
    | .Ok (.Sort _ [] (some f) _) => some (.FunctionInvocation f [] [e'])
    | _ => none
  | _ => none

/-- What the conjunct `a` of the typing of a variable of the query, of the field `f` of the
fields `fs` where the type parameters are those of `σ`, is lowered from: `true`, the invariant of
the sort of the field that `a` applies its invariant to, which `Fd` matches with the field of
`a`, or `refIn`. -/
def fieldIn (Fd : Id → Option Id) (ss : List ADTSort) (x : Id) (σ : List (Id × Ty))
    (fs : List Param) (f : Id) : Expr → Option Expr
  | .BooleanLiteral true => some (.BooleanLiteral true)
  | .FunctionInvocation _ _ [.ADTSelector _ f'] =>
    match fs.find? (fun p => Fd (paramName p) == some f') with
    | some p => fieldInv ss fs (paramName p) (.ADTSelector (.Variable x) (paramName p))
    | none => none
  | _ => match fieldRef σ (fieldTy fs f) with
    | some (y, q) =>
      if pIntKind y q = some false then some (.Let y (.ADTSelector (.Variable x) f) q) else none
    | none => none

/-- What the typing `a` of the fields `fs` of a constructor, of a variable of the query, is
lowered from: the conjunction of `fieldIn` of each field, or that of the one field. -/
def bodyIn (Fd : Id → Option Id) (ss : List ADTSort) (x : Id) (σ : List (Id × Ty))
    (fs : List Param) : Expr → Option Expr
  | .And as => if as.length = fs.length then
      ((fs.zip as).mapM fun (p, a) => fieldIn Fd ss x σ fs (paramName p) a).map .And
    else none
  | a => match fs with
    | [p] => fieldIn Fd ss x σ fs (paramName p) a
    | _ => none

/-- What the typing `τ` of a variable of the query of what the variable `x` of the sort `s` of
the type arguments `tps` is lowered to is lowered from: the conditional on the constructors of
`x` whose fields are refined, which `K` matches with those of `τ`, of `bodyIn` of their fields,
or of those of the one constructor of `s`, after the invariant of `x` where `s` has one and no
type parameters. -/
def typIn (K Fd : Id → Option Id) (cs : List Constructor) (ss : List ADTSort) (x s : Id)
    (tps : List Ty) : Nat → Expr → Option Expr
  | _, .BooleanLiteral true => some (.BooleanLiteral true)
  | n + 1, .IfExpr (.IsConstructor _ c') a r =>
    match (sortCtors cs s).find? (fun (c, _) => K c == some c') with
    | some (c, fs) => (bodyIn Fd ss x (sortSub ss s tps) fs a).bind fun a' =>
        (typIn K Fd cs ss x s tps n r).map fun r' => .IfExpr (.IsConstructor (.Variable x) c) a' r'
    | none => none
  | _, .IfExpr (.BooleanLiteral true) a (.BooleanLiteral true) =>
    match sortCtors cs s with
    | [(_, fs)] => (bodyIn Fd ss x (sortSub ss s tps) fs a).map fun a' =>
        .IfExpr (.BooleanLiteral true) a' (.BooleanLiteral true)
    | _ => none
  | n + 1, .And [.FunctionInvocation _ _ [_], r] =>
    match lookup_sort ss s, tps with
    | .Ok (.Sort _ [] (some f) _), [] => (typIn K Fd cs ss x s tps n r).map fun r' =>
        .And [.FunctionInvocation f [] [.Variable x], r']
    | _, _ => none
  -- the invariant alone, where no constructor of `s` has refined fields
  | _, .FunctionInvocation _ _ [_] =>
    match lookup_sort ss s, tps with
    | .Ok (.Sort _ [] (some f) _), [] => some (.FunctionInvocation f [] [.Variable x])
    | _, _ => none
  | _, _ => none

/-- The guard `τ` of the query is lowered from the refinements of a parameter of the type
`.SigmaType [.Param a A] U`, which the variable `k` of the query witnesses, of the kinds `ka`
and `kb` of its components: the refinement of `A`, of its first component, or that of `U`, of its
second one, where `a` is the first component, or the conjunction of both. -/
def sigGuardOk (S : LSig) (Γ : Id → Option (Expr × LK)) (k : Id) (ka kb : LK) (a : Id) (A U : Ty)
    (τ : Expr) : Bool :=
  let s1 := Expr.TupleSelect (.Variable k) 1
  let s2 := Expr.TupleSelect (.Variable k) 2
  match A, U, τ with
  | .RefinementType a' _ q, .RefinementType b _ p, .And [q', p'] =>
    (heldE S.held q && lowersCheck S 1000 (bindCtx Γ a' (some (s1, ka))) q q' .prim) &&
      (heldE S.held p &&
        lowersCheck S 1000 (bindCtx (bindCtx Γ a (some (s1, ka))) b (some (s2, kb))) p p' .prim)
  | .RefinementType a' _ q, _, q' =>
    heldE S.held q && lowersCheck S 1000 (bindCtx Γ a' (some (s1, ka))) q q' .prim
  | _, .RefinementType b _ p, p' =>
    heldE S.held p &&
      lowersCheck S 1000 (bindCtx (bindCtx Γ a (some (s1, ka))) b (some (s2, kb))) p p' .prim
  | _, _, _ => false

/-- `Γ` where the variable of the query that `ω` matches with the parameter `x` of the sort `s`
witnesses it as a value of the datatype of `s`. -/
def dataCtx (Γ : Id → Option (Expr × LK)) (ω : List (Id × Id)) (x s : Id) :
    Id → Option (Expr × LK) :=
  bindCtx Γ x ((ω.lookup x).map fun y => (.Variable y, .data s))

/-- A witness of a parameter of the type `.ADTType s tps` is related to the variable of the query
that witnesses it as a value of the datatype of `s`: `s` is of `dsorts`, at these type arguments. -/
def dataWit (S : LSig) (s : Id) (tps : List Ty) : Bool :=
  S.dsorts s && tysEqB (erase_all tps) (S.dtargs s) && closedTys tps

/-- The refinements of a chain of refinements of the integers, innermost first. -/
def refChain : Ty → Option (List (Id × Expr))
  | .IntegerType => some []
  | .RefinementType y t p => (refChain t).map (· ++ [(y, p)])
  | _ => none

/-- The conjuncts of a conjunction. -/
def chainAnds : Expr → List Expr
  | .And gs => gs
  | _ => []

/-- What the predicates of the refinements `rs` are lowered to, given the guard `g` of the
quantifier: `g` itself for one refinement, and the conjuncts of `g` otherwise. -/
def chainGuards {α : Type} (rs : List α) (g : Expr) : List Expr :=
  if rs.length = 1 then [g] else chainAnds g

/-- The conjunction of the guards `gs`: the guard itself where there is one. -/
def andOfE : List Expr → Expr
  | [g] => g
  | gs => .And gs

/-- The guard `g` of a refinement after the guards `pg` of those before it in a chain: Inox
checks a predicate that may fail only where the predicates before it hold, `(ite c g' false)`,
where `c` is their conjunction, which is `g'` where they hold. -/
def unwrapGuard (pg : List Expr) (g : Expr) : Expr :=
  match g with
  | .IfExpr c g' (.BooleanLiteral false) => if exprEq 1000 c (andOfE pg) then g' else g
  | _ => g

/-- `e` without the assumptions at its top: `assume c b` has the value of `b` where it has one. -/
def stripAssumes : Expr → Expr
  | .Assume _ b => stripAssumes b
  | e => e

/-- Whether each refinement of a chain is related to its guard by `chk`, given the guards `pg` of
those before it, where the guard of each may be checked only where these hold (`unwrapGuard`). -/
def chainAll (chk : Id × Expr → Expr → Bool) : List Expr → List ((Id × Expr) × Expr) → Bool
  | _, [] => true
  | pg, (a, gi) :: rest => chk a (unwrapGuard pg gi) && chainAll chk (pg ++ [gi]) rest

/-- Whether the predicate `p` of a refinement is a call of a function of the input that `gfuns`
answers by a free function `g` of the query, at held arguments of primitive kinds, and `g'` is
the call of `g` at what they are lowered to: the semantics gives the call its value, which the
query reads from the graph of `g`, without the evaluator of the proofs. -/
def gfPredCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (p g' : Expr) : Bool :=
  match p, g' with
  | .FunctionInvocation f _ as, .FunctionInvocation g _ as' =>
    match S.gfuns f with
    | some (g0, ks, kr) => g0 == g && kr.primLike && ks.all LK.primLike && heldE S.held (.Tuple as) &&
        lowersCheck S 1000 Γ (.Tuple as) (.Tuple as') (.tuple ks)
    | none => false
  | _, _ => false

/-- Whether `e`, where it is false, is lowered to `b'`, which is then false, where the
parameters of its quantifiers are the variables of the query that witness them. An implication
from `true` is false where its conclusion is, and one from the typing of a variable of the query
that witnesses a parameter of a sort, of the program `Pi` of the input, where its conclusion is
(`typIn`). -/
def falseCheck (S : LSig) (Pi : Program) (cg : List (Ty × Id)) (ω : List (Id × Id)) :
    Nat → (Id → Option (Expr × LK)) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, b' => lowersCheck S 1000 Γ e b' .prim ||
    (match e with
    | .Forall ps body => falseCheck S Pi cg ω n (wctx Γ cg ω ps) body b'
    | .Not (.Not e) => falseCheck S Pi cg ω n Γ e b'
    | _ => false) ||
    (match e, b' with
    | .Forall [.Param x (.RefinementType y U p)] body, .Implies τ b'' =>
      match witVar cg ω x (.RefinementType y U p) with
      | some (k, _) => lowersCheck S 1000 (wctx Γ [] [(y, k)] [.Param y U]) p τ .prim &&
          heldE S.held p &&
          falseCheck S Pi cg ω n (wctx Γ cg ω [.Param x (.RefinementType y U p)]) body b''
      | none => false
    | .Forall [.Param x (.SigmaType [.Param a A] U)] body, .Implies τ b'' =>
      match witVar cg ω x (.SigmaType [.Param a A] U) with
      | some (k, .tuple [ka, kb]) => sigGuardOk S Γ k ka kb a A U τ &&
          falseCheck S Pi cg ω n (wctx Γ cg ω [.Param x (.SigmaType [.Param a A] U)]) body b''
      | _ => false
    | .Forall [.Param x T] body, .And bs =>
      match stripNN 1000 body with
      | .And cs => (witKind (baseTy T)).isSome && splitCheck S Γ x T (lookAll x ω) cs bs
      | _ => false
    | _, _ => false) ||
    (match b' with
    | .Implies (.BooleanLiteral true) b'' => falseCheck S Pi cg ω n Γ e b''
    | _ => false) ||
    (match e, b' with
    | .Forall [.Param x (.ADTType s tps)] body, .Implies τ b'' =>
      (match typIn S.ctors S.fields (Inox.Simplified.ctorsOf Pi) (Inox.Simplified.sortsOf Pi) x s
          tps 100 τ with
        | some τi => lowersCheck S 1000 (wctx Γ cg ω [.Param x (.ADTType s tps)]) τi τ .prim ||
          (dataWit S s tps && lowersCheck S 1000 (dataCtx Γ ω x s) τi τ .prim)
        | none => false) &&
      (falseCheck S Pi cg ω n (wctx Γ cg ω [.Param x (.ADTType s tps)]) body b'' ||
        dataWit S s tps && falseCheck S Pi cg ω n (dataCtx Γ ω x s) body b'')
    | _, _ => false) ||
    -- a quantifier over a chain of refinements of the integers, whose guard is the conjunction
    -- of what their predicates, without the assumptions at their top, are lowered to, each maybe
    -- checked only where those before it hold, as Inox encodes them
    (match e, b' with
    | .Forall [.Param x T] body, .Implies τ b'' =>
      match witVar cg ω x T, refChain T with
      | some (k, _), some rs => !rs.isEmpty && (chainGuards rs τ).length == rs.length &&
          chainAll (fun a g' => heldE S.held a.2 &&
            lowersCheck S 1000 (wctx Γ [] [(a.1, k)] [.Param a.1 .IntegerType]) (stripAssumes a.2) g'
              .prim ||
            gfPredCheck S (wctx Γ [] [(a.1, k)] [.Param a.1 .IntegerType]) a.2 g')
            [] (rs.zip (chainGuards rs τ)) &&
          falseCheck S Pi cg ω n (wctx Γ cg ω [.Param x T]) body b''
      | _, _ => false
    | _, _ => false) ||
    match e, b' with
    | .Forall [.Param x T] (.Not (.Not c)), .Implies _ _ =>
      piPairCheck S (wctx Γ cg ω [.Param x T]) x T c b'
    | _, _ => false

theorem finstance_mono {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {n m : Int} (h : n ≤ m)
    (env : Env) (ps : List Param) (vs : List Value) (body : Expr) :
    Inox.Bridge.Le (finstance G O P n env ps vs body) (finstance G O P m env ps vs body) := by
  cases env with
  | Env tys vars =>
    simp only [finstanceA]
    split
    · exact Inox.FMono.feval_mono_all hO h _ _
    · exact Inox.Bridge.Le.refl _
    · exact Inox.Bridge.Le.refl _

theorem finst_ok {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ps : List Param} {vs : List Value} {body : Expr} {r : Bool}
    (h : ftinstance G O P fuel env ps vs body = .Ok r) :
    ftruth G O P fuel (extEnv env ps vs) body = .Ok r ∧
      ∃ tys vars bs, env = .Env tys vars ∧ bind_all (param_ids ps) vs = .Ok bs ∧
        extEnv env ps vs = .Env tys (append_env bs vars) := by
  cases env with
  | Env tys vars =>
    simp only [ftinstanceA] at h
    split at h
    · next bs hbs =>
      simp only [extEnv, hbs]
      exact ⟨h, tys, vars, bs, rfl, rfl, rfl⟩
    · cases h
    · cases h

open Classical in
/-- The witness of a quantifier that fails is of the types of its parameters, and its instance
at it fails, with enough fuel. -/
theorem witness_spec {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {ps : List Param} {body : Expr}
    (h : ∃ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
      ∃ m, ftinstance noGraph O P m env ps vs body = .Ok false) :
    O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) (witness O P env ps body) ps = true ∧
      ∃ N : Int, 0 ≤ N ∧
        ftinstance noGraph O P N env ps (witness O P env ps body) body = .Ok false := by
  have h' : ∃ n : Nat, ∃ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
      ftinstance noGraph O P n env ps vs body = .Ok false := by
    obtain ⟨vs, hvs, m, hm⟩ := h
    exact ⟨m.toNat, vs, hvs, (Inox.FMono.ftinstance_mono hO (Asm.Le.refl _)
      (Int.self_le_toNat m) _ _ _ _).ok hm⟩
  unfold witness
  rw [dite_eq_left h']
  have hs := Classical.choose_spec (Nat.find_spec h')
  exact ⟨hs.1, _, Int.natCast_nonneg _, hs.2⟩

/-- A quantifier that fails has an instance, at values of the types of its parameters, that
fails. -/
theorem forall_false {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {env : Env} {ps : List Param} {body : Expr}
    (h : ftruth G O P fuel env (.Forall ps body) = .Ok false) :
    ∃ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
      ∃ m, ftinstance G O P m env ps vs body = .Ok false := by
  rw [Inox.FMono.ftruth_forall] at h
  obtain ⟨vs, -, hvs, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 h
  exact ⟨vs, hvs, hm⟩

theorem named_sub (cg : List (Ty × Id)) (ω : List (Id × Id)) : ∀ (ps : List Param) (vs : List Value),
    List.Sublist ((named cg ω ps vs).map Prod.fst) ((keysOf cg ω ps).map Prod.fst)
  | [], _ => by simp [named]
  | .Param _ _ :: ps, [] => by simp [named]
  | .Param x T :: ps, v :: vs => by
    simp only [named, keysOf, List.map_append]
    refine List.Sublist.append ?_ (named_sub cg ω ps vs)
    cases witVar cg ω x T <;> simp

/-- The values of the witnesses of parameters of the integers or the Booleans, or of tuples of
these. -/
def WitV : Value → Ty → Prop
  | .IntV _, .IntegerType => True
  | .BoolV _, .BooleanType => True
  | .TupleV vs, .TupleType Ts => List.Forall₂ WitV0 vs Ts
  | _, _ => False
where
  /-- `WitV` of a component. -/
  WitV0 : Value → Ty → Prop
  | .IntV _, .IntegerType => True
  | .BoolV _, .BooleanType => True
  | _, _ => False

/-- The types of function values that `witFnKind` gives a kind. -/
def FnShape (T : Ty) : Prop := (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W

/-- The values of the witnesses: of the integers or the Booleans, of a sort of closed type
arguments, in some environment, or of a type of function values, in an environment without
variables of types. -/
def AWitV (O : Oracle) (Q : Program) (v : Value) (T : Ty) : Prop :=
  WitV v T ∨ (∃ s tps E, T = .ADTType s tps ∧ closedTys tps = true ∧ O.has_type Q E v T = true) ∨
    FnShape T ∧ ∃ vars, O.has_type Q (.Env [] vars) v T = true

/-- A type that `witFnKind` gives a kind is one of function values, which `witTy` leaves, and the
kind is the code of a closure that the function of `cg` of the type applies. -/
@[simp] theorem witFnKind_nil (U : Ty) : witFnKind [] U = none := by
  cases U <;> rfl

theorem witFnKind_shape {cg : List (Ty × Id)} {U : Ty} {k : LK} (h : witFnKind cg U = some k) :
    FnShape U ∧ witTy U = U ∧ ∃ g, k = .code g ∧ fnTyGraph cg U = some g := by
  cases U <;> simp only [witFnKind, reduceCtorEq] at h
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨.inl ⟨_, _, rfl⟩, rfl, g, rfl, hg⟩
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨.inr ⟨_, _, rfl⟩, rfl, g, rfl, hg⟩

theorem ewitKind_awit {O : Oracle} (hO : O.Sound) {Q : Program} {E : Env} {T : Ty} {k : LK}
    {v : Value} (hk : ewitKind T = some k) (ht : O.has_type Q E v T = true) : AWitV O Q v T := by
  unfold ewitKind at hk
  split at hk
  · split at hk
    · exact .inr (.inl ⟨_, _, E, rfl, ‹_›, ht⟩)
    · cases hk
  · left
    cases T <;> simp [witKind] at hk <;> (rw [hO.has_type] at ht <;> try twf) <;> cases v <;> simp_all [WitV]

/-- The kinds of witnesses are of no dispatcher and no data. -/
theorem ewitKind_nc {T : Ty} {k : LK} (hk : ewitKind T = some k) :
    (∀ h, k ≠ .code h) ∧ ∀ s, k ≠ .data s := by
  unfold ewitKind at hk
  split at hk
  · split at hk
    · cases hk; simp
    · cases hk
  · unfold witKind at hk
    split at hk <;> cases hk <;> simp

/-- The kind of a witness relates it as `VR` does to the value of the variable of the query. -/
theorem ewitKind_has {O : Oracle} (hO : O.Sound) {Q : Program} {E : Env} {T : Ty} {k : LK}
    {v : Value} {Kt : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    (hk : ewitKind T = some k) (ht : O.has_type Q E v T = true) :
    Has Kt Cd k v ∧ k.plain = true := by
  unfold ewitKind at hk
  split at hk
  · split at hk
    · cases hk; exact ⟨.any v, rfl⟩
    · cases hk
  · cases T <;> simp [witKind] at hk <;> subst hk <;> (rw [hO.has_type] at ht <;> try twf) <;> cases v <;>
      simp at ht
    · exact ⟨.int _, rfl⟩
    · exact ⟨.prim rfl, rfl⟩

theorem witV0_prim {v : Value} {T : Ty} (h : WitV.WitV0 v T) : IsPrim v = true := by
  cases v <;> cases T <;> simp_all [WitV.WitV0, IsPrim]

theorem vrs_witV0 {K : Id → Option Id} {C : Codes} {vs vs' : List Value} {Ts : List Ty}
    (hw : List.Forall₂ WitV.WitV0 vs Ts) (hs : VRs K C vs vs') : vs' = vs := by
  induction hw generalizing vs' with
  | nil => cases hs; rfl
  | cons hv _ ih =>
    cases hs with
    | cons h1 h2 => rw [vr_prim h1 (witV0_prim hv), ih h2]

/-- A witness of the integers, the Booleans or tuples of these is lowered only to itself. -/
theorem vr_witV {K : Id → Option Id} {C : Codes} {v v' : Value} {T : Ty} (hw : WitV v T)
    (h : VR K C v v') : v' = v := by
  cases v <;> cases T <;> simp only [WitV] at hw
  · exact vr_prim h rfl
  · exact vr_prim h rfl
  · cases h with
    | prim hp => rfl
    | tuple hs => rw [vrs_witV0 hw hs]

/-- A value of a type of `witKind` is an integer or a Boolean of it, of its kind, and is lowered
to itself. -/
theorem wit0_spec {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound)
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {K : Id → Option Id}
    {C : Codes} {U : Ty} {k : LK} (hk : witKind U = some k) {v : Value}
    (ht : O.has_type Q E v U = true) :
    WitV.WitV0 v U ∧ Has T Cd k v ∧ VK K C k v v CT ∧ IsPrim v = true ∧ k.plain = true := by
  cases U <;> simp [witKind] at hk <;> subst hk <;> (rw [hO.has_type] at ht <;> try twf) <;> cases v <;>
    simp at ht
  · exact ⟨trivial, .int _, vk_prim rfl rfl, rfl, rfl⟩
  · exact ⟨trivial, .prim rfl, vk_prim rfl rfl, rfl, rfl⟩

/-- `wit0_spec` of the components of a tuple. -/
theorem wits0_spec {O : Oracle} {Q : Program} (hO : O.Sound) (hTW : O.TypingWF Q)
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {K : Id → Option Id}
    {C : Codes} : ∀ {Us : List Ty} {ks : List LK} {vs : List Value}, witKinds Us = some ks →
    List.Forall₂ (fun v U => ∃ E, O.has_type Q E v U = true) vs Us →
    List.Forall₂ WitV.WitV0 vs (Us.map baseTy) ∧ Has T Cd (.tuple ks) (.TupleV vs) ∧
      VKs K C ks vs vs CT
  | [], ks, [], hk, _ => by
    simp only [witKinds, Option.some.injEq] at hk
    subst hk
    exact ⟨.nil, .tupleNil, trivial⟩
  | U :: Us, ks, v :: vs, hk, .cons ⟨E, h1⟩ h2 => by
    simp only [witKinds] at hk
    split at hk
    · next k ks' h1' h2' =>
      simp only [Option.some.injEq] at hk
      subst hk
      obtain ⟨a1, a2, a3, -⟩ := wit0_spec (T := T) (Cd := Cd) (K := K) (C := C) hO h1'
        (has_type_base hO hTW _ h1)
      obtain ⟨b1, b2, b3⟩ := wits0_spec (T := T) (Cd := Cd) (K := K) (C := C) hO hTW h2' h2
      exact ⟨.cons a1 b1, .tupleCons a2 b2, a3, b3⟩
    · cases hk

/-- A value of a type of `witKindT` is of the type of its witness, of its kind, and is lowered to
itself. -/
theorem witT_spec {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) (hTW : O.TypingWF Q)
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {K : Id → Option Id}
    {C : Codes} {U : Ty} {k : LK} (hk : witKindT U = some k) {v : Value}
    (ht : O.has_type Q E v U = true) :
    AWitV O Q v (witTy U) ∧ Has T Cd k v ∧ ∀ {v'}, VR K C v v' → VK K C k v v' CT := by
  unfold witKindT at hk
  split at hk
  · next Us =>
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
    (rw [(hTW.so hO).has_type] at ht <;> try twf)
    cases v <;> simp at ht
    have hf : ∀ {vs : List Value} {Us : List Ty}, O.have_types Q E vs Us = true →
        List.Forall₂ (fun v U => ∃ E, O.has_type Q E v U = true) vs Us := by
      intro vs Us h
      induction vs generalizing Us with
      | nil => cases Us <;> simp (disch := twf) [(hTW.so hO).have_types] at h; exact .nil
      | cons v vs ih =>
        cases Us with
        | nil => simp (disch := twf) [(hTW.so hO).have_types] at h
        | cons U Us =>
          (rw [(hTW.so hO).have_types] at h <;> try twf)
          simp only [Bool.and_eq_true] at h
          exact .cons ⟨E, h.1⟩ (ih h.2)
    obtain ⟨a1, a2, a3⟩ := wits0_spec (T := T) (Cd := Cd) (K := K) (C := C) hO hTW hks (hf ht)
    have hw : WitV (.TupleV _) (witTy (.TupleType Us)) := a1
    exact ⟨.inl hw, a2, fun hr => by rw [vr_witV hw hr]; exact a3⟩
  · next a A U' =>
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
    (rw [(hTW.so hO).has_type] at ht <;> try twf)
    cases v <;> simp at ht
    next vs =>
    (rw [(hTW.so hO).sigma_has_type] at ht <;> try twf)
    match vs, ht with
    | [va, vb], ht =>
      simp only [Bool.and_eq_true] at ht
      have h2 : O.has_type Q (env_bind E a va) vb U' = true := by
        have := ht.2
        (rw [(hTW.so hO).sigma_has_type] at this <;> try twf);
        simpa using this
      obtain ⟨a1, a2, a3⟩ := wits0_spec (T := T) (Cd := Cd) (K := K) (C := C)
        (Us := [A, U']) (vs := [va, vb]) hO hTW hks (.cons ⟨E, ht.1⟩ (.cons ⟨_, h2⟩ .nil))
      have hw : WitV (.TupleV [va, vb]) (witTy (.SigmaType [.Param a A] U')) := a1
      exact ⟨.inl hw, a2, fun hr => by rw [vr_witV hw hr]; exact a3⟩
    | [], ht => simp at ht
    | [_], ht => simp (disch := twf) [(hTW.so hO).sigma_has_type] at ht
    | _ :: _ :: _ :: _, ht => simp (disch := twf) [(hTW.so hO).sigma_has_type] at ht
  · have hw : witTy U = U := by unfold witTy; split <;> simp_all
    obtain ⟨h1, h2⟩ := ewitKind_has (Kt := T) (Cd := Cd) hO hk ht
    exact ⟨by rw [hw]; exact ewitKind_awit hO hk ht, h1,
      fun hr => vk_of_vr_nc h2 (ewitKind_nc hk).1 (ewitKind_nc hk).2 hr⟩

theorem awit_witV {O : Oracle} {Q : Program} {v : Value} {T : Ty} (h : AWitV O Q v T)
    (hT : T = .IntegerType ∨ T = .BooleanType) : WitV v T := by
  rcases h with h | ⟨s, tps, E, rfl, _⟩ | ⟨hs, -⟩
  · exact h
  · rcases hT with h | h <;> cases h
  · rcases hT with rfl | rfl <;> rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- The variable `p.1` of the query is of a value that the value `p.2` of the input is lowered
to. -/
def WitL (K : Id → Option Id) (C : Codes) (env' : Env) (p : Id × Value)
    (cg : List (Ty × Id) := []) (_ω : List (Id × Id) := []) (CT : DCodes := DCodes.all) : Prop :=
  ∃ v', lookup_var (env_vars env') p.1 = .Ok v' ∧ VR K C p.2 v' ∧
    (CT.plain = true ∨
      ∀ T g, CT.wk.lookup p.1 = some T → witFnKind cg T = some (.code g) → DF CT (.code g) p.2 v')

/-- The witness keys `ks` of function types are those of `CT.wk`, where the codes are checked. -/
def KeysIn (CT : DCodes) (ks : List (Id × Ty)) : Prop :=
  CT.plain = true ∨ ∀ k ∈ ks, FnShape k.2 → CT.wk.lookup k.1 = some k.2

theorem KeysIn.mono {CT : DCodes} {ks ks' : List (Id × Ty)} (h : KeysIn CT ks)
    (hs : ∀ k ∈ ks', k ∈ ks) : KeysIn CT ks' :=
  h.imp id fun h k hk => h k (hs k hk)

theorem witL_of_eq {K : Id → Option Id} {C : Codes} {env' : Env} {p : Id × Value}
    (h : lookup_var (env_vars env') p.1 = .Ok p.2) (hp : IsPrim p.2 = true) :
    WitL K C env' p cg ω CT :=
  have hn : has_closure p.2 = false := by
    cases hv : p.2 <;> rw [hv] at hp <;> simp_all [IsPrim, has_closure]
  ⟨p.2, h, .prim hp, .inr fun _ _ _ _ => .noClo hn⟩

/-- A witness of a parameter of the integers or the Booleans is a primitive value. -/
theorem witKind_prim {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {E : Env} {T : Ty} {k : LK}
    {v : Value} (hk : witKind (baseTy T) = some k) (ht : O.has_type Q E v T = true) :
    IsPrim v = true := by
  have hb := has_type_base hO hTW _ ht
  cases hT : baseTy T <;> rw [hT] at hk hb <;> simp [witKind] at hk <;> (rw [(hTW.so hO).has_type] at hb <;> try twf) <;>
    cases v <;> simp_all [IsPrim]

theorem named_ty {O : Oracle} {Q : Program} (hO : O.Sound) (hTW : O.TypingWF Q) (cg : List (Ty × Id)) (ω : List (Id × Id)) :
    ∀ {ps : List Param} {vs : List Value} {E : Env}, cg = [] ∨ env_types E = [] →
      O.params_have_types Q E vs ps = true →
      ∀ p ∈ named cg ω ps vs, ∃ T, (p.1, T) ∈ keysOf cg ω ps ∧ AWitV O Q p.2 T
  | [], _, _, _, _, _, hp => by simp [named] at hp
  | .Param _ _ :: _, [], _, _, _, _, hp => by simp [named] at hp
  | .Param x T :: ps, v :: vs, E, hE, h, p, hp => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    simp only [named, List.mem_append] at hp
    rcases hp with hp | hp
    · unfold witVar at hp
      split at hp
      · next y k _ hk =>
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hp
        subst hp
        refine ⟨witTy (baseTy T), ?_, ?_⟩
        · simp [keysOf, witVar, *]
        · exact (witT_spec (T := fun _ => none) (Cd := fun _ _ => True) (K := fun _ => none)
            (C := fun _ => none) (CT := DCodes.all) hO hTW hk (has_type_base hO hTW _ h.1)).1
      · next y _ _ =>
        cases hf : witFnKind cg (baseTy T) with
        | none => simp [hf] at hp
        | some k =>
          simp only [hf, Option.map_some, Option.toList_some, List.mem_singleton] at hp
          subst hp
          obtain ⟨hs, hw, -⟩ := witFnKind_shape hf
          refine ⟨baseTy T, by simp [keysOf, witVar, *], .inr (.inr ⟨hs, ?_⟩)⟩
          rcases hE with hE | hE
          · subst hE; simp at hf
          cases E with
          | Env tys vars =>
            simp only [env_types] at hE
            subst hE
            exact ⟨vars, has_type_base hO hTW _ h.1⟩
      · simp at hp
    · obtain ⟨U, hU, hw⟩ := named_ty hO hTW cg ω (hE.imp id fun hE => by cases E; simpa [env_bind, env_types] using hE)
        h.2 p hp
      exact ⟨U, by simp [keysOf, hU], hw⟩

theorem witKindT_nc {T : Ty} {k : LK} (hk : witKindT T = some k) : ∀ g, k ≠ .code g := by
  intro g hg
  subst hg
  unfold witKindT at hk
  split at hk
  · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hk; cases h
  · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hk; cases h
  · exact (ewitKind_nc hk).1 g rfl

theorem witVar_nil_code {ω : List (Id × Id)} {x : Id} {U : Ty} {y g : Id} :
    witVar [] ω x U ≠ some (y, .code g) := by
  intro h
  unfold witVar at h
  split at h
  · rename_i k hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact witKindT_nc hk g h.2
  · obtain ⟨k, hf, -⟩ := Option.map_eq_some_iff.mp h
    unfold witFnKind at hf
    split at hf <;> simp [fnTyGraph] at hf
  · cases h

/-- The variables that witness the parameters `ps` of function types are of these types in
`CT.wk`, where the codes are checked. -/
def FnKeys (CT : DCodes) (cg : List (Ty × Id)) (ω : List (Id × Id)) (ps : List Param) : Prop :=
  CT.plain = true ∨ ∀ x U y g, .Param x U ∈ ps → witVar cg ω x U = some (y, .code g) →
    CT.wk.lookup y = some (baseTy U)

theorem fnKeys_nil {CT : DCodes} {ω : List (Id × Id)} {ps : List Param} : FnKeys CT [] ω ps :=
  .inr fun _ _ _ _ _ h => absurd h witVar_nil_code

theorem witVar_code {cg : List (Ty × Id)} {ω : List (Id × Id)} {x : Id} {U : Ty} {y g : Id}
    (h : witVar cg ω x U = some (y, .code g)) :
    (y, witTy (baseTy U)) ∈ keysOf cg ω [.Param x U] ∧ FnShape (baseTy U) ∧
      witTy (baseTy U) = baseTy U := by
  have hk : (y, witTy (baseTy U)) ∈ keysOf cg ω [.Param x U] := by simp [keysOf, h]
  refine ⟨hk, ?_⟩
  have h' := h
  unfold witVar at h'
  split at h'
  · rename_i k hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    exact absurd h'.2 (witKindT_nc hk g)
  · obtain ⟨k, hf, -⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨hS, hw, -⟩ := witFnKind_shape hf
    exact ⟨hS, hw⟩
  · cases h'

theorem keysOf_mem {cg : List (Ty × Id)} {ω : List (Id × Id)} {x : Id} {U : Ty} {k : Id × Ty} :
    ∀ {ps : List Param}, .Param x U ∈ ps → k ∈ keysOf cg ω [.Param x U] → k ∈ keysOf cg ω ps
  | [], hx, _ => by cases hx
  | .Param z V :: ps, hx, hk => by
    rcases List.mem_cons.mp hx with hx | hx
    · cases hx
      simp only [keysOf, List.mem_append] at hk ⊢
      exact .inl (by simpa using hk)
    · simp only [keysOf, List.mem_append]; exact .inr (keysOf_mem hx hk)

theorem fnKeys_of {CT : DCodes} {cg : List (Ty × Id)} {ω : List (Id × Id)} {ps : List Param}
    (h : KeysIn CT (keysOf cg ω ps)) : FnKeys CT cg ω ps := by
  refine h.imp id fun h x U y g hx hw => ?_
  obtain ⟨hk, hS, hwt⟩ := witVar_code hw
  have hm := keysOf_mem hx hk
  have := h _ hm (by rw [hwt]; exact hS)
  rwa [hwt] at this

/-- A witness of a variable is one where no dispatcher reads it. -/
theorem witL_nil {K : Id → Option Id} {env' : Env} {p : Id × Value} {cg : List (Ty × Id)}
    {ω ω' : List (Id × Id)} (h : WitL K C env' p cg ω CT) : WitL K C env' p [] ω' CT :=
  let ⟨v', h1, h2, h3⟩ := h
  ⟨v', h1, h2, h3.imp id fun _ _ _ _ hw => by simp at hw⟩

theorem envOk_wctx {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)}
    {cg : List (Ty × Id)} {ω : List (Id × Id)} {env' : Env} {tys : List TypeBinding} {O' : Oracle} {Q : Program}
    (hO : O'.Sound) (hTW : O'.TypingWF Q)
    (hCg : ∀ U g, witFnKind cg U = some (.code g) → ∀ vars v,
      O'.has_type Q (.Env [] vars) v U = true → Cd g v) :
    ∀ {ps : List Param} {vs : List Value} {bs vars : List Binding} {E : Env}, env_types E = [] →
    EnvOk G O P K C T Cd B Γ (.Env tys vars) env' CT →
    O'.params_have_types Q E vs ps = true → bind_all (param_ids ps) vs = .Ok bs →
    (∀ p ∈ named cg ω ps vs, WitL K C env' p cg ω CT) → FnKeys CT cg ω ps →
    EnvOk G O P K C T Cd B (wctx Γ cg ω ps) (.Env tys (append_env bs vars)) env' CT
  | [], [], bs, vars, _, _, h, _, hb, _, _ => by
    simp only [param_ids, bind_all, Result.Ok.injEq] at hb
    subst hb
    exact h
  | [], _ :: _, _, _, _, _, _, hp, _, _, _ => by (rw [(hTW.so hO).params_have_types] at hp <;> try twf); simp at hp
  | .Param _ _ :: _, [], _, _, _, _, _, hp, _, _, _ => by (rw [(hTW.so hO).params_have_types] at hp <;> try twf); simp at hp
  | .Param x U :: ps, v :: vs, bs, vars, E, hE, h, hp, hb, hn, hK => by
    (rw [(hTW.so hO).params_have_types] at hp <;> try twf)
    simp only [Bool.and_eq_true] at hp
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs' =>
      simp only [Result.Ok.injEq] at hb
      subst hb
      have ih := envOk_wctx hO hTW hCg (by cases E; simpa [env_bind, env_types] using hE) h hp.2
        hbs' (fun p hp' => hn p (by
        simp only [named, List.mem_append]; exact .inr hp'))
        (hK.imp id fun h x U y g hx => h x U y g (List.mem_cons_of_mem _ hx))
      intro z y k hz
      simp only [wctx, bindCtx] at hz
      by_cases hzx : z = x
      · subst hzx
        simp only [ite_true] at hz
        obtain ⟨⟨y0, k0⟩, hw, he⟩ := Option.map_eq_some_iff.mp hz
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hl := hn (y0, v) (by simp [named, hw])
        have ht := has_type_base hO hTW _ hp.1
        have hw0 := hw
        unfold witVar at hw
        split at hw
        · next y1 k1 _ hk =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          obtain ⟨-, hk', hvk⟩ := witT_spec (T := T) (Cd := Cd) (K := K) (C := C) (CT := CT) hO hTW hk ht
          obtain ⟨v', hl, hr, -⟩ := hl
          exact ⟨v, by simp [env_vars, append_env, lookup_var], hk', v', hvk hr,
            fun _ _ => by simp only [fevalA]; exact hl⟩
        · next y1 _ _ =>
          obtain ⟨k1, hf, he⟩ := Option.map_eq_some_iff.mp hw
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hFS, hwt, g, rfl, -⟩ := witFnKind_shape hf
          obtain ⟨v', hl, hr, hd⟩ := hl
          have hKy := hK.imp id fun h => h _ _ _ g List.mem_cons_self hw0
          cases E with
          | Env tys' vars' =>
            simp only [env_types] at hE
            subst hE
            exact ⟨v, by simp [env_vars, append_env, lookup_var], .code (hCg _ _ hf vars' v ht), v',
              vk_code.mpr ⟨hr, hd.elim .inl fun h => hKy.imp id fun hk => h _ _ hk hf⟩,
              fun _ _ => by simp only [fevalA]; exact hl⟩
        · cases hw
      · simp only [hzx, ite_false] at hz
        obtain ⟨w, h1, h2, w', h3, h4⟩ := ih z y k hz
        refine ⟨w, ?_, h2, w', h3, h4⟩
        simp only [env_vars, append_env, lookup_var, hzx, dite_false] at h1 ⊢
        exact h1
    · cases hb
    · cases hb

/-- `EnvOk` of `dataCtx`, where the witness `v` of `x` is of the datatype of `s` and the variable
of the query that `ω` matches with `x` is of a value related to it. -/
theorem envOk_dctx {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)}
    {ω : List (Id × Id)} {env' : Env} {tys : List TypeBinding} {vars : List Binding} {x s : Id}
    {v : Value} (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) env' CT)
    (hv : Has T Cd (.data s) v) (hnc : has_closure v = false)
    (hw : ∀ y, ω.lookup x = some y → WitL K C env' (y, v) cg ω CT) :
    EnvOk G O P K C T Cd B (dataCtx Γ ω x s) (.Env tys (append_env [.Binding x v] vars)) env' CT := by
  intro z y k hz
  simp only [dataCtx, bindCtx] at hz
  by_cases hzx : z = x
  · subst hzx
    simp only [ite_true] at hz
    obtain ⟨y0, hl, he⟩ := Option.map_eq_some_iff.mp hz
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨v', h1, h2, -⟩ := hw y0 hl
    exact ⟨v, by simp [env_vars, append_env, lookup_var], hv, v',
      vk_data.mpr ⟨h2, .inr (.noClo hnc)⟩,
      fun _ _ => by simp only [fevalA]; exact h1⟩
  · simp only [hzx, ite_false] at hz
    obtain ⟨w, h1, h2, w', h3, h4⟩ := h z y k hz
    refine ⟨w, ?_, h2, w', h3, h4⟩
    simp only [env_vars, append_env, lookup_var, hzx, dite_false] at h1 ⊢
    exact h1

theorem not_not_false {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} {e : Expr}
    (h : feval G O P fuel env (.Not (.Not e)) = .Ok (.BoolV false)) :
    feval G O P fuel env e = .Ok (.BoolV false) := by
  obtain ⟨b, hb, hv⟩ := not_ok h
  obtain ⟨c, hc, hc'⟩ := not_ok hb
  cases hc'
  cases c <;> simp_all

theorem implies_false_of {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {a b : Expr} (ha : feval G O P f env a = .Ok (.BoolV true))
    (hb : feval G O P f env b = .Ok (.BoolV false)) :
    feval G O P f env (.Implies a b) = .Ok (.BoolV false) := by
  simp [fevalA, feval_boolA, ha, hb]

theorem one_param {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {env : Env} {vs : List Value}
    {x : Id} {T : Ty} (h : O.params_have_types Q env vs [.Param x T] = true) :
    ∃ v, vs = [v] ∧ O.has_type Q env v T = true := by
  (rw [(hTW.so hO).params_have_types] at h <;> try twf)
  match vs, h with
  | [], h => simp at h
  | [v], h =>
    simp (disch := twf) only [(hTW.so hO).params_have_types, Bool.and_true] at h
    exact ⟨v, rfl, h⟩
  | _ :: _ :: _, h => simp (disch := twf) [(hTW.so hO).params_have_types] at h

theorem stripNN_false {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (n : Nat) (e : Expr), feval G O P fuel env e = .Ok (.BoolV false) →
      feval G O P fuel env (stripNN n e) = .Ok (.BoolV false)
  | 0, e, h => by simpa [stripNN] using h
  | n + 1, e, h => by
    unfold stripNN
    split
    · exact stripNN_false _ _ (not_not_false h)
    · exact h

theorem and_all_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval G O P f env e = .Ok (.BoolV true)) →
      feval_and G O P f env es = .Ok (.BoolV true)
  | [], _ => by simp [feval_andA]
  | e :: es, h => by
    rw [feval_andA]
    simp only [feval_boolA, h e List.mem_cons_self]
    simpa using and_all_true fun e' he' => h e' (List.mem_cons_of_mem _ he')

/-- A value of a type satisfies the predicates of its refinements. -/
theorem refs_spec {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.TypingWF Ps)
    {B : List Id} (hRH : RefsHeld O Ps B) {tys : List TypeBinding}
    {vars : List Binding} {v : Value} :
    ∀ (n : Nat) (T : Ty), O.has_type Ps (.Env tys vars) v T = true →
      (∀ r ∈ refsOf n T, heldE B r.2.2 = true) → ∀ r ∈ refsOf n T, O.has_type Ps (.Env tys vars) v r.2.1 = true ∧
        ∃ (f0 : Int) (w : Value), feval noGraph O Ps f0 (.Env tys (.Binding r.1 v :: vars))
          r.2.2 = .Ok w ∧ value_holds O Ps w = true
  | 0, _, _, _, r, hr => by simp [refsOf] at hr
  | n + 1, T, h, hb, r, hr => by
    cases T
    case RefinementType y U p =>
      simp only [refsOf] at hb hr
      have h0 := h
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      obtain ⟨hU, hp⟩ := h
      rcases List.mem_append.mp hr with hr | hr
      · exact refs_spec hO hTW hRH _ _ hU (fun r' h' => hb r' (List.mem_append_left _ h')) r hr
      · simp only [List.mem_singleton] at hr
        subst hr
        refine ⟨hU, ?_⟩
        rw [(hTW.so hO).holds _ _ _ (hTW.wf hp)] at hp
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hp
        obtain ⟨f0, w, hf0, hw⟩ := hp
        have hf0 := hRH _ _ (hb _ (List.mem_append_right _ List.mem_cons_self)) _ _ hf0
        exact ⟨f0, w, by simpa [env_bind] using hf0, hw⟩
    all_goals simp [refsOf] at hr

section Split
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {env' : Env}
  {tys : List TypeBinding} {vars : List Binding} {Γ : Id → Option (Expr × LK)}
  {Good : (Id → Option (Expr × LK)) → Env → Prop} {v : Value}

/-- Where the predicates of the refinements `rs` hold of `v`, what `typsCheck` lowers them to
holds. -/
theorem typs_sound
    (hL : ∀ Γ0 env0 e t (fl : Int) (w : Value), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .prim = true → feval noGraph O Ps fl env0 e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    (hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
      lookup_var (env_vars env') k = .Ok v →
      Good (wctx Γ [] [(z, k)] [.Param z U]) (.Env tys (.Binding z v :: vars)))
    {k : Id} (hk : lookup_var (env_vars env') k = .Ok v) :
    ∀ (rs : List (Id × Ty × Expr)) (τs : List Expr), typsCheck S Γ k rs τs = true →
      (∀ r ∈ rs, O.has_type Ps (.Env tys vars) v r.2.1 = true ∧
        ∃ (f0 : Int) (w : Value), feval noGraph O Ps f0 (.Env tys (.Binding r.1 v :: vars))
          r.2.2 = .Ok w ∧ value_holds O Ps w = true) →
      ∃ B' : Int, ∀ f, B' ≤ f → ∀ t ∈ τs, feval G O P f env' t = .Ok (.BoolV true)
  | [], [], _, _ => ⟨0, by simp⟩
  | (y, U, p) :: rs, t :: τs, hc, hr => by
    simp only [typsCheck, Bool.and_eq_true] at hc
    obtain ⟨hU, f0, w, hf0, hw⟩ := hr (y, U, p) List.mem_cons_self
    have hL1 := hL _ _ p t f0 w (hX y k U hU hk) hc.1.1 hf0
    obtain ⟨B1, h1⟩ := hL1.2 true (holds_true hL1.1 hw)
    obtain ⟨B2, h2⟩ := typs_sound hL hX hk rs τs hc.2 fun r hr' => hr r (List.mem_cons_of_mem _ hr')
    refine ⟨max B1 B2, fun f hf t' ht' => ?_⟩
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact h1 f (le_trans (le_max_left _ _) hf)
    · exact h2 f (le_trans (le_max_right _ _) hf) t' ht'
  | [], _ :: _, hc, _ => by simp [typsCheck] at hc
  | _ :: _, [], hc, _ => by simp [typsCheck] at hc

/-- What `typCheck` lowers the typing of a value of the type `T` to holds. -/
theorem typ_sound (hO : O.Sound) (hTW : O.TypingWF Ps) (hRH : RefsHeld O Ps S.held)
    (hL : ∀ Γ0 env0 e t (fl : Int) (w : Value), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .prim = true → feval noGraph O Ps fl env0 e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    (hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
      lookup_var (env_vars env') k = .Ok v →
      Good (wctx Γ [] [(z, k)] [.Param z U]) (.Env tys (.Binding z v :: vars)))
    {k : Id} (hk : lookup_var (env_vars env') k = .Ok v) {T : Ty} {τ : Expr}
    (hT : O.has_type Ps (.Env tys vars) v T = true) (hc : typCheck S Γ k T τ = true) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true) := by
  unfold typCheck at hc
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · obtain ⟨B', h⟩ := typs_sound hL hX hk _ _ hc (refs_spec hO hTW hRH 100 T hT (typsCheck_held _ _ hc))
    exact ⟨B', fun f hf => h f hf τ List.mem_cons_self⟩
  · split at hc
    · next τs =>
      obtain ⟨B', h⟩ := typs_sound hL hX hk _ _ hc (refs_spec hO hTW hRH 100 T hT (typsCheck_held _ _ hc))
      exact ⟨B', fun f hf => by rw [fevalA]; exact and_all_true (h f hf)⟩
    · cases hc

/-- A conjunct of the body of a quantifier has, at the witness `v` of its parameter, the value
of what `pairCheck` lowers it to. -/
theorem pair_sound (hO : O.Sound) (hTW : O.TypingWF Ps) (hRH : RefsHeld O Ps S.held)
    (hL : ∀ Γ0 env0 e t (fl : Int) (w : Value), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .prim = true → feval noGraph O Ps fl env0 e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    (hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
      lookup_var (env_vars env') k = .Ok v →
      Good (wctx Γ [] [(z, k)] [.Param z U]) (.Env tys (.Binding z v :: vars)))
    {x k : Id} (hk : lookup_var (env_vars env') k = .Ok v) {T : Ty} {c b : Expr} {fuel : Int}
    {β : Bool} (hT : O.has_type Ps (.Env tys vars) v T = true)
    (hc : pairCheck S Γ x T k c b = true)
    (he : feval noGraph O Ps fuel (.Env tys (.Binding x v :: vars)) c = .Ok (.BoolV β)) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b = .Ok (.BoolV β) := by
  unfold pairCheck at hc
  split at hc
  · rcases Bool.or_eq_true_iff.mp hc with hc | hc
    · exact (hL _ _ c b fuel _ (hX x k T hT hk) hc he).2 β rfl
    · exact piPair_sound hO hTW hRH
        (fun e t fl w hc he => hL _ _ e t fl w (hX x k T hT hk) hc he) hT hc he
  · split at hc
    · next τ b'' =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨B1, h1⟩ := typ_sound hO hTW hRH hL hX hk hT hc.1
      obtain ⟨B2, h2⟩ := (hL _ _ c b'' fuel _ (hX x k T hT hk) hc.2 he).2 β rfl
      exact ⟨max B1 B2, fun f hf => implies_of_true (h1 f (le_trans (le_max_left _ _) hf))
        (h2 f (le_trans (le_max_right _ _) hf))⟩
    · cases hc

/-- Where the conjunction of `cs` is false at the witness `v` of the parameter `x`, the
conjunction of what `splitCheck` lowers them to is false, where the variables `ks` are of the
value `v`. -/
theorem split_sound (hO : O.Sound) (hTW : O.TypingWF Ps) (hRH : RefsHeld O Ps S.held)
    (hL : ∀ Γ0 env0 e t (fl : Int) (w : Value), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .prim = true → feval noGraph O Ps fl env0 e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    (hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
      lookup_var (env_vars env') k = .Ok v →
      Good (wctx Γ [] [(z, k)] [.Param z U]) (.Env tys (.Binding z v :: vars)))
    {x : Id} {T : Ty} {fuel : Int} (hT : O.has_type Ps (.Env tys vars) v T = true) :
    ∀ (ks : List Id) (cs bs : List Expr),
      (∀ k ∈ ks, lookup_var (env_vars env') k = .Ok v) →
      splitCheck S Γ x T ks cs bs = true →
      feval_and noGraph O Ps fuel (.Env tys (.Binding x v :: vars)) cs = .Ok (.BoolV false) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval_and G O P f env' bs = .Ok (.BoolV false)
  | [], [], [], _, _, he => by simp [feval_andA] at he
  | k :: ks, c :: cs, b :: bs, hk, hc, he => by
    simp only [splitCheck, Bool.and_eq_true] at hc
    rw [feval_andA] at he
    ok_split he
    rename_i β hβ
    obtain ⟨B1, h1⟩ := pair_sound hO hTW hRH hL hX (hk k List.mem_cons_self) hT hc.1
      (Inox.Bridge.eval_bool_ok hβ)
    split at he
    · next hβt =>
      subst hβt
      obtain ⟨B2, h2⟩ := split_sound hO hTW hRH hL hX hT ks cs bs
        (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) hc.2 he
      refine ⟨max B1 B2, fun f hf => ?_⟩
      rw [feval_andA]
      simp only [feval_boolA, h1 f (le_trans (le_max_left _ _) hf)]
      simpa using h2 f (le_trans (le_max_right _ _) hf)
    · next hβf =>
      have hβ' : β = false := by simpa using hβf
      subst hβ'
      refine ⟨B1, fun f hf => ?_⟩
      rw [feval_andA]
      simp [feval_boolA, h1 f hf]
  | [], [], _ :: _, _, hc, _ => by simp [splitCheck] at hc
  | [], _ :: _, _, _, hc, _ => by simp [splitCheck] at hc
  | _ :: _, [], _, _, hc, _ => by simp [splitCheck] at hc
  | _ :: _, _ :: _, [], _, hc, _ => by simp [splitCheck] at hc

end Split

theorem sortCtors_mem {cs : List Constructor} {s c : Id} {fs : List Param}
    (h : (c, fs) ∈ sortCtors cs s) : lookup_ctor cs c = .Ok (.Constructor c s fs) := by
  unfold sortCtors at h
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp h
  cases k with
  | Constructor c0 s0 fs0 =>
    simp only at hk
    split at hk
    · next c1 s' fs' hl =>
      split at hk
      · next hs =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        subst hs
        obtain ⟨-, _, _, he⟩ := lookup_ctor_mem hl
        cases he
        exact hl
      · cases hk
    · cases hk

theorem sortCtors_of {cs : List Constructor} {s c c' : Id} {fs : List Param}
    (h : lookup_ctor cs c = .Ok (.Constructor c' s fs)) : (c, fs) ∈ sortCtors cs s := by
  obtain ⟨hm, _, _, he⟩ := lookup_ctor_mem h
  cases he
  unfold sortCtors
  exact List.mem_filterMap.mpr ⟨_, hm, by simp [h]⟩

/-- A value of a sort is a construction of a constructor of the sort, of fields of their types
where the type parameters of the sort are its type arguments. -/
theorem has_type_adt {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} (hTW : O.TypingWF (.Program fns cs ss is eqs ft)) {E : Env} {v : Value}
    {s : Id} {tps : List Ty}
    (h : O.has_type (.Program fns cs ss is eqs ft) E v (.ADTType s tps) = true) :
    ∃ c vtps vs fs tparams, v = .ADTV c vtps vs ∧ lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      sortSub ss s tps = tparams.zip tps ∧
      O.params_have_types (.Program fns cs ss is eqs ft)
        (.Env (bind_types tparams tps (env_types E)) []) vs fs = true := by
  (rw [(hTW.so hO).has_type] at h <;> try twf)
  cases v with
  | ADTV c vtps vs =>
    simp only at h
    split at h
    · next c' s2 fs hc =>
      split at h
      · next s' tparams inv eq hs =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hs2, -⟩, hp, -⟩ := h
        subst hs2
        obtain ⟨_, _, _, hk⟩ := lookup_ctor_mem hc
        cases hk
        exact ⟨c, vtps, vs, fs, tparams, rfl, hc, by simp [sortSub, hs], hp⟩
      · simp at h
    · simp at h
  | _ => simp at h

/-- The first field `f` of fields of the types of their parameters is of the type of its
parameter, in an environment of the same types. -/
theorem select_field_ty {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ {fs : List Param} {vs : List Value} {E : Env} {f : Id} {T : Ty},
    O.params_have_types P E vs fs = true → fieldTy fs f = some T →
    ∃ u E', select_field fs vs f = .Ok u ∧ env_types E' = env_types E ∧
      O.has_type P E' u T = true
  | [], _, _, _, _, _, h => by simp [fieldTy] at h
  | .Param g U :: fs, [], E, f, T, hp, _ => by (rw [(hTW.so hO).params_have_types] at hp <;> try twf); simp at hp
  | .Param g U :: fs, w :: vs, E, f, T, hp, hf => by
    (rw [(hTW.so hO).params_have_types] at hp <;> try twf)
    simp only [Bool.and_eq_true] at hp
    simp only [fieldTy] at hf
    by_cases hg : g = f
    · subst hg
      simp only [ite_true, Option.some.injEq] at hf
      subst hf
      exact ⟨w, E, by simp [select_field], rfl, hp.1⟩
    · simp only [hg, ite_false] at hf
      obtain ⟨u, E', h1, h2, h3⟩ := select_field_ty hO hTW hp.2 hf
      exact ⟨u, E', by simp [select_field, hg, h1], by
        rw [h2, Inox.Simplified.env_types_bind], h3⟩

/-- An integer of a refinement by a predicate of `pIntKind` makes the predicate true wherever
the variable of the refinement is that integer. -/
theorem ref_field_true {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E env : Env} {u : Value}
    {y : Id} {q : Expr} (hq : pIntKind y q = some false)
    (hu : O.has_type P E u (.RefinementType y .IntegerType q) = true)
    (hy : lookup_var (env_vars env) y = .Ok u) (fuel : Int) :
    feval noGraph O P fuel env q = .Ok (.BoolV true) := by
  (rw [(hTW.so hO).has_type] at hu <;> try twf)
  simp only [Bool.and_eq_true] at hu
  obtain ⟨hi, hh⟩ := hu
  rw [(hTW.so hO).holds _ _ _ (hTW.wf hh)] at hh
  (rw [(hTW.so hO).has_type] at hi <;> try twf)
  cases u <;> simp at hi
  rename_i i
  obtain ⟨w, hw, -, hb⟩ := peval_of_kind y i q false hq
  obtain ⟨b, rfl⟩ := hb rfl
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
  obtain ⟨f0, w0, hf0, hw0⟩ := hh
  have hyE : lookup_var (env_vars (env_bind E y (.IntV i))) y = .Ok (.IntV i) := by
    cases E; simp [env_bind, env_vars, lookup_var]
  have h1 := peval_sound (O := O) hO (P := P) (fuel := f0) hyE q hw
  rw [h1] at hf0
  cases hf0
  simp only [value_holds] at hw0
  subst hw0
  exact Inox.Bridge.fpeval_sound hO hy q hw

theorem lookup_type_bind (tenv : List TypeBinding) : ∀ (tps : List Id) (args : List Ty) {a : Id}
    {T : Ty}, (tps.zip args).lookup a = some T →
      lookup_type (bind_types tps args tenv) a = some (.TypeBinding a T tenv)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, t :: ts, a, T, h => by
    simp only [List.zip_cons_cons, List.lookup] at h
    simp only [bind_types, lookup_type]
    by_cases hx : a = x
    · subst hx
      simp only [BEq.rfl] at h
      cases h
      simp
    · have : (a == x) = false := by simpa using hx
      simp only [this] at h
      simp only [hx, ↓reduceDIte]
      exact lookup_type_bind tenv xs ts h

/-- A value of a field type that `fieldRef` gives a refinement of, where the type parameters are
those of `σ`, is of that refinement. -/
theorem fieldRef_ty {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {u : Value}
    {tparams : List Id} {tps : List Ty} {tenv : List TypeBinding}
    (henv : env_types E = bind_types tparams tps tenv) {T : Ty} {y : Id} {q : Expr}
    (hr : fieldRef (tparams.zip tps) (some T) = some (y, q)) (hu : O.has_type P E u T = true) :
    ∃ E', O.has_type P E' u (.RefinementType y .IntegerType q) = true := by
  cases T with
  | RefinementType y' U q' =>
    cases U <;> simp [fieldRef] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨E, hu⟩
  | TypeParameter a =>
    simp only [fieldRef] at hr
    split at hr
    · next y' q' hl =>
      cases hr
      (rw [(hTW.so hO).has_type] at hu <;> try twf)
      simp only [henv, lookup_type_bind tenv tparams tps hl] at hu
      exact ⟨_, hu⟩
    · cases hr
  | _ => simp [fieldRef] at hr

/-- What `fieldIn` gives is true where `x` is a construction of fields `vs` of the types of the
fields `fs`, where the type parameters are those of `σ`. -/
theorem refIn_true {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} (hTW : O.TypingWF (.Program fns cs ss is eqs ft)) {env E' : Env} {x c s : Id}
    {vtps : List Ty} {vs : List Value} {fs : List Param} {tparams : List Id} {tps : List Ty}
    {tenv : List TypeBinding}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c vtps vs))
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (henv : env_types E' = bind_types tparams tps tenv)
    (hp : O.params_have_types (.Program fns cs ss is eqs ft) E' vs fs = true)
    {f : Id} {a e : Expr} (h : refIn x (tparams.zip tps) fs f a = some e) (fuel : Int) :
    feval noGraph O (.Program fns cs ss is eqs ft) fuel env e = .Ok (.BoolV true) := by
  unfold refIn at h
  split at h
  · cases h; simp [fevalA]
  · split at h
    · next y q hr =>
      split at h
      · next hq =>
        cases h
        cases hft : fieldTy fs f with
        | none => rw [hft] at hr; simp [fieldRef] at hr
        | some T =>
        rw [hft] at hr
        obtain ⟨u, E'', hsel, he, hu⟩ := select_field_ty hO hTW hp hft
        obtain ⟨E3, hu3⟩ := fieldRef_ty hO hTW (he.trans henv) hr hu
        have hs : feval noGraph O (.Program fns cs ss is eqs ft) fuel env
            (.ADTSelector (.Variable x) f) = .Ok u := by
          simp only [fevalA, hx, hc]; exact hsel
        have hyu : lookup_var (env_vars (env_bind env y u)) y = .Ok u := by
          cases env; simp [env_bind, env_vars, lookup_var]
        rw [fevalA]
        simp only [hs]
        exact ref_field_true hO hTW hq hu3 hyu fuel
      · cases h
    · cases h

theorem feval_and_true {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval G O P fuel env e = .Ok (.BoolV true)) →
      feval_and G O P fuel env es = .Ok (.BoolV true)
  | [], _ => by rw [feval_andA]
  | e :: es, h => by
    rw [feval_andA]
    simp only [feval_boolA, h e List.mem_cons_self, dite_true]
    exact feval_and_true fun e' he => h e' (List.mem_cons_of_mem _ he)

theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ b ∈ r, ∃ a ∈ l, f a = some b
  | [], r, h, b, hb => by simp at h; subst h; cases hb
  | a :: l, r, h, b, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b0, h0, rs, hrs, rfl⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h0⟩
    · obtain ⟨a', ha', hf⟩ := mapM_some hrs b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hf⟩

theorem bind_types_nil (ids : List Id) (tenv : List TypeBinding) : bind_types ids [] tenv = [] := by
  cases ids <;> rfl

theorem call_nil_tenv {O : Oracle} {P : Program} (n : Int) (f : Id) (t1 t2 : List TypeBinding)
    (vs : List Value) : call O P true n f [] t1 vs = call O P true n f [] t2 vs := by
  unfold call
  simp only [bind_types_nil]

theorem fcall_nil_tenv {O : Oracle} {P : Program} (n : Int) (f : Id) (t1 t2 : List TypeBinding)
    (vs : List Value) : fcall noGraph O P n f [] t1 vs = fcall noGraph O P n f [] t2 vs := by
  unfold fcallA
  simp only [bind_types_nil]

theorem inv_true {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft} (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (hBI : InvsBool O (.Program fns cs ss is eqs ft))
    (hIH : InvsHeld O (.Program fns cs ss is eqs ft)) {env E : Env} {e : Expr}
    {u : Value} {s f s0 : Id} {eq : Option Id}
    (he : ∀ fuel, feval noGraph O (.Program fns cs ss is eqs ft) fuel env e = .Ok u)
    (hu : O.has_type (.Program fns cs ss is eqs ft) E u (.ADTType s []) = true)
    (hs : lookup_sort ss s = .Ok (.Sort s0 [] (some f) eq)) :
    ∃ N : Int, ∀ m, N ≤ m → feval noGraph O (.Program fns cs ss is eqs ft) m env
      (.FunctionInvocation f [] [e]) = .Ok (.BoolV true) := by
  have hu0 := hu
  (rw [(hTW.so hO).has_type] at hu <;> try twf)
  cases u with
  | ADTV c tps vs =>
    simp only at hu
    split at hu
    · next _ _ _ hcu =>
      rw [hs] at hu
      have hwi := hTW.wf_adt_inv hO hu0 hcu hs
      simp (disch := exact hwi) only [Bool.and_eq_true, (hTW.so hO).invariant_holds,
        decide_eq_true_eq] at hu
      obtain ⟨_, _, N, r, hN, hr⟩ := hu
      obtain rfl := holds_bool (hBI _ _ _ _ _ hs _ _ _ _ _ hN) hr
      refine ⟨N, fun m hm => ?_⟩
      have hcall := (Inox.FMono.fcall_mono_all hO (G := noGraph) (O := O)
        (P := .Program fns cs ss is eqs ft) hm f [] (env_types E) [.ADTV c tps vs]).ok
        (hIH _ _ _ _ _ hs _ _ _ _ _ hN)
      have hem := he m
      rw [fcall_nil_tenv m f (env_types E) (env_types env)] at hcall
      simp [fevalA, feval_listA, hem, hcall]
    · simp at hu
  | _ => simp at hu

theorem bound_allE {p : Expr → Int → Prop} :
    ∀ {es : List Expr}, (∀ e ∈ es, ∃ N : Int, ∀ m, N ≤ m → p e m) →
      ∃ N : Int, ∀ m, N ≤ m → ∀ e ∈ es, p e m
  | [], _ => ⟨0, fun _ _ e he => by cases he⟩
  | e :: es, h => by
    obtain ⟨N1, h1⟩ := h e List.mem_cons_self
    obtain ⟨N2, h2⟩ := bound_allE (es := es) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨max N1 N2, fun m hm e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h1 m (by omega)
    · exact h2 m (by omega) e' he'

theorem fieldIn_true {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft} (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (hBI : InvsBool O (.Program fns cs ss is eqs ft)) (hIH : InvsHeld O (.Program fns cs ss is eqs ft)) {env E' : Env} {x c s : Id}
    {vtps : List Ty} {vs : List Value} {fs : List Param} {tparams : List Id} {tps : List Ty}
    {tenv : List TypeBinding} {Fd : Id → Option Id}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c vtps vs))
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (henv : env_types E' = bind_types tparams tps tenv)
    (hp : O.params_have_types (.Program fns cs ss is eqs ft) E' vs fs = true)
    {f : Id} {a e : Expr} (h : fieldIn Fd ss x (tparams.zip tps) fs f a = some e) :
    ∃ N : Int, ∀ fuel, N ≤ fuel →
      feval noGraph O (.Program fns cs ss is eqs ft) fuel env e = .Ok (.BoolV true) := by
  unfold fieldIn at h
  split at h
  · cases h; exact ⟨0, fun _ _ => by simp [fevalA]⟩
  · split at h
    · next p _ =>
      unfold fieldInv at h
      split at h
      · next s' hft =>
        split at h
        · next s0 f0 eq0 hs =>
          cases h
          obtain ⟨u, E'', hsel, -, hu⟩ := select_field_ty hO hTW hp hft
          exact inv_true hO hTW hBI hIH (e := .ADTSelector (.Variable x) (paramName p)) (fun fuel => by
            simp only [fevalA, hx, hc]; exact hsel) hu hs
        · cases h
      · cases h
    · cases h
  · exact ⟨0, fun fuel _ => refIn_true hO hTW hx hc henv hp (a := .IntegerLiteral 0)
      (by unfold refIn; exact h) fuel⟩

theorem bodyIn_true {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft} (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (hBI : InvsBool O (.Program fns cs ss is eqs ft)) (hIH : InvsHeld O (.Program fns cs ss is eqs ft)) {env E' : Env} {x c s : Id}
    {vtps : List Ty} {vs : List Value} {fs : List Param} {tparams : List Id} {tps : List Ty}
    {tenv : List TypeBinding} {Fd : Id → Option Id}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c vtps vs))
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (henv : env_types E' = bind_types tparams tps tenv)
    (hp : O.params_have_types (.Program fns cs ss is eqs ft) E' vs fs = true)
    {a e : Expr} (h : bodyIn Fd ss x (tparams.zip tps) fs a = some e) :
    ∃ N : Int, ∀ fuel, N ≤ fuel →
      feval noGraph O (.Program fns cs ss is eqs ft) fuel env e = .Ok (.BoolV true) := by
  unfold bodyIn at h
  split at h
  · next as =>
    split at h
    · obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨N, hN⟩ := bound_allE
        (p := fun e m => feval noGraph O (.Program fns cs ss is eqs ft) m env e = .Ok (.BoolV true))
        (es := es) fun e he => by
          obtain ⟨⟨p, a⟩, -, hf⟩ := mapM_some hes e he
          exact fieldIn_true hO hTW hBI hIH hx hc henv hp hf
      exact ⟨N, fun fuel hf => by rw [fevalA]; exact feval_and_true (hN fuel hf)⟩
    · cases h
  · split at h
    · exact fieldIn_true hO hTW hBI hIH hx hc henv hp h
    · cases h

theorem typIn_true {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft} (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (hBI : InvsBool O (.Program fns cs ss is eqs ft)) (hIH : InvsHeld O (.Program fns cs ss is eqs ft)) {K Fd : Id → Option Id}
    {env : Env} {x s : Id} {tps : List Ty} {v : Value} (hx : lookup_var (env_vars env) x = .Ok v)
    {E : Env} (hv : O.has_type (.Program fns cs ss is eqs ft) E v (.ADTType s tps) = true) :
    ∀ (n : Nat) (τ τi : Expr), typIn K Fd cs ss x s tps n τ = some τi → ∃ N : Int, ∀ fuel,
      N ≤ fuel → feval noGraph O (.Program fns cs ss is eqs ft) fuel env τi = .Ok (.BoolV true) := by
  have hv0 := hv
  obtain ⟨c0, vtps, vs, fs0, tparams, rfl, hc0, hσ, hp⟩ := has_type_adt hO hTW hv
  have hone : ∀ a τi, (match sortCtors cs s with
      | [(_, fs)] => (bodyIn Fd ss x (sortSub ss s tps) fs a).map fun a' =>
        Expr.IfExpr (.BooleanLiteral true) a' (.BooleanLiteral true)
      | _ => none) = some τi → ∃ N : Int, ∀ fuel, N ≤ fuel →
      feval noGraph O (.Program fns cs ss is eqs ft) fuel env τi = .Ok (.BoolV true) := by
    intro a τi h
    have hm := sortCtors_of hc0
    split at h
    · next c1 fs hs =>
      obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [hs] at hm
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨-, rfl⟩ := hm
      rw [hσ] at ha'
      obtain ⟨N, hN⟩ := bodyIn_true hO hTW hBI hIH hx hc0 rfl hp ha'
      refine ⟨N, fun fuel hf => ?_⟩
      rw [fevalA]
      simp only [feval_boolA, fevalA, dite_true]
      exact hN fuel hf
    · cases h
  have hinvc : ∀ τi, (match lookup_sort ss s, tps with
      | .Ok (.Sort _ [] (some f) _), [] => some (Expr.FunctionInvocation f [] [.Variable x])
      | _, _ => none) = some τi → ∃ N : Int, ∀ fuel, N ≤ fuel →
      feval noGraph O (.Program fns cs ss is eqs ft) fuel env τi = .Ok (.BoolV true) := by
    intro τi h
    split at h
    · next s0 f eq0 hs =>
      cases h
      exact inv_true hO hTW hBI hIH (env := env) (e := .Variable x) (fun fuel => by simp [fevalA, hx]) hv0 hs
    · cases h
  intro n
  induction n with
  | zero =>
    intro τ τi h
    unfold typIn at h
    split at h
    · cases h; exact ⟨0, fun _ _ => by simp [fevalA]⟩
    · exfalso; omega
    · exact hone _ τi h
    · exfalso; omega
    · split at h
      · next s0 f eq0 hs =>
        cases h
        exact inv_true hO hTW hBI hIH (env := env) (e := .Variable x)
          (fun fuel => by simp [fevalA, hx]) hv0 hs
      · cases h
    · cases h
  | succ n ih =>
    intro τ τi h
    unfold typIn at h
    split at h
    · cases h; exact ⟨0, fun _ _ => by simp [fevalA]⟩
    · next n' _ c' a r heq =>
      have hn : n' = n := by omega
      subst hn
      split at h
      · next c fs hf =>
        obtain ⟨a', ha', h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
        have hcond : ∀ fuel, feval_bool noGraph O (.Program fns cs ss is eqs ft) fuel env
            (.IsConstructor (.Variable x) c) = .Ok (decide (c = c0)) := by
          intro fuel; simp [feval_boolA, fevalA, hx]
        by_cases hcc : c = c0
        · subst hcc
          have hm := sortCtors_mem (List.mem_of_find?_eq_some hf)
          rw [hc0] at hm
          cases hm
          rw [hσ] at ha'
          obtain ⟨N, hN⟩ := bodyIn_true hO hTW hBI hIH hx hc0 rfl hp ha'
          refine ⟨N, fun fuel hfu => ?_⟩
          rw [fevalA]
          simp only [hcond, decide_true, dite_true]
          exact hN fuel hfu
        · obtain ⟨N, hN⟩ := ih r r' hr'
          refine ⟨N, fun fuel hfu => ?_⟩
          rw [fevalA]
          simp only [hcond, hcc, decide_false]
          exact hN fuel hfu
      · cases h
    · exact hone _ τi h
    · next n' a1 a2 a3 r heq =>
      have hn : n' = n := by omega
      subst hn
      split at h
      · next s0 f eq0 hs =>
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨N1, h1⟩ := inv_true hO hTW hBI hIH (env := env) (e := .Variable x) (fun fuel => by simp [fevalA, hx]) hv0 hs
        obtain ⟨N2, h2⟩ := ih r r' hr'
        refine ⟨max N1 N2, fun fuel hfu => ?_⟩
        rw [fevalA]
        refine feval_and_true fun e he => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact h1 fuel (by omega)
        · exact h2 fuel (by omega)
      · cases h
    · split at h
      · next s0 f eq0 hs =>
        cases h
        exact inv_true hO hTW hBI hIH (env := env) (e := .Variable x)
          (fun fuel => by simp [fevalA, hx]) hv0 hs
      · cases h
    · cases h

theorem tsel_eval {G : Graph} {O : Oracle} {P : Program} {env' : Env} {k : Id} {va vb : Value}
    (hk : lookup_var (env_vars env') k = .Ok (.TupleV [va, vb])) (fuel : Int) :
    feval G O P fuel env' (.TupleSelect (.Variable k) 1) = .Ok va ∧
      feval G O P fuel env' (.TupleSelect (.Variable k) 2) = .Ok vb := by
  simp [fevalA, hk, nth]

set_option hygiene false in
/-- The environment of `hty`, with more variables, binds no type parameters. -/
macro "ety" : tactic => `(tactic| first
  | exact hty
  | (simp only [env_types, append_env, env_bind] at hty ⊢; exact hty)
  | (subst_vars; simp_all [env_types, append_env, env_bind])
  | simp_all [env_types])

/-- The guard that `sigGuardOk` lowers from the refinements of a dependent pair holds where the
variable of the query that witnesses it is a value of the pair. -/
theorem sigGuard_sound {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {env' : Env}
    (hO : O.Sound) (hTW : O.TypingWF Ps) (hRH : RefsHeld O Ps S.held) {B : Int}
    (hL : ∀ Γ0 env0 e t (fl : Int) (w : Value),
      EnvOk G O P S.ctors C S.kinds Cd B Γ0 env0 env' CT → env_types env0 = [] →
      lowersCheck S 1000 Γ0 e t .prim = true →
      feval noGraph O Ps fl env0 e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    {Γ : Id → Option (Expr × LK)} {E : Env} (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ E env' CT)
    (hty : env_types E = [])
    {k a : Id} {ka kb : LK} {A U : Ty} {τ : Expr} (h : sigGuardOk S Γ k ka kb a A U τ = true)
    {va vb : Value} (hva : O.has_type Ps E va A = true)
    (hvb : O.has_type Ps (env_bind E a va) vb U = true)
    (hka : Has S.kinds Cd ka va) (hkb : Has S.kinds Cd kb vb)
    (hra : VK S.ctors C ka va va CT) (hrb : VK S.ctors C kb vb vb CT)
    (hk : lookup_var (env_vars env') k = .Ok (.TupleV [va, vb])) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true) := by
  obtain ⟨tys0, vars0⟩ := E
  simp only [env_types] at hty
  subst hty
  have hq : ∀ {a' A0 q q'}, A = .RefinementType a' A0 q → heldE S.held q = true →
      lowersCheck S 1000 (bindCtx Γ a' (some (.TupleSelect (.Variable k) 1, ka))) q q' .prim = true →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true) := by
    intro a' A0 q q' hA hq hc
    subst hA
    have hva0 := hva
    (rw [(hTW.so hO).has_type] at hva <;> try twf)
    simp only [Bool.and_eq_true] at hva
    have hh := hva.2
    rw [(hTW.so hO).holds _ _ _ (hTW.wf hh)] at hh
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
    obtain ⟨f0, w, hf0, hw⟩ := hh
    have hf0 := hRH _ _ hq _ _ hf0
    refine (fun hL1 => hL1.2 true (holds_true hL1.1 hw)) (hL _ _ _ _ f0 w
      (envOk_letIn hE hka hra (fun f _ => (tsel_eval hk f).1)) rfl hc hf0)
  have hp : ∀ {b B0 p p'}, U = .RefinementType b B0 p → heldE S.held p = true →
      lowersCheck S 1000 (bindCtx (bindCtx Γ a (some (.TupleSelect (.Variable k) 1, ka))) b
        (some (.TupleSelect (.Variable k) 2, kb))) p p' .prim = true →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' p' = .Ok (.BoolV true) := by
    intro b B0 p p' hU hp hc
    subst hU
    have hvb0 := hvb
    (rw [(hTW.so hO).has_type] at hvb <;> try twf)
    simp only [Bool.and_eq_true] at hvb
    have hh := hvb.2
    rw [(hTW.so hO).holds _ _ _ (hTW.wf hh)] at hh
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
    obtain ⟨f0, w, hf0, hw⟩ := hh
    have hf0 := hRH _ _ hp _ _ hf0
    refine (fun hL1 => hL1.2 true (holds_true hL1.1 hw)) (hL _ _ _ _ f0 w
      (envOk_letIn (envOk_letIn hE hka hra (fun f _ => (tsel_eval hk f).1)) hkb hrb
        (fun f _ => (tsel_eval hk f).2)) rfl hc hf0)
  unfold sigGuardOk at h
  split at h
  · next a' A0 q b B0 p q' p' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨B1, h1⟩ := hq rfl h.1.1 h.1.2
    obtain ⟨B2, h2⟩ := hp rfl h.2.1 h.2.2
    refine ⟨max B1 B2, fun f hf => ?_⟩
    have e1 := h1 f (le_trans (le_max_left _ _) hf)
    have e2 := h2 f (le_trans (le_max_right _ _) hf)
    simp [fevalA, feval_andA, feval_boolA, e1, e2]
  · next a' A0 q _ q' _ =>
    simp only [Bool.and_eq_true] at h
    exact hq rfl h.1 h.2
  · next _ b B0 p p' _ =>
    simp only [Bool.and_eq_true] at h
    exact hp rfl h.1 h.2
  · cases h

/-- Where `e` is false, what `falseCheck` lowers it to is false, where the variables of the
query that witness the parameters of its quantifiers are of the values of their witnesses. -/
theorem feval_not_bool {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} {e : Expr}
    {v : Value} (h : feval G O P fuel env (.Not e) = .Ok v) : ∃ c, v = .BoolV c := by
  simp only [fevalA] at h
  split at h <;> first | (cases h; exact ⟨_, rfl⟩) | cases h

/-- What `stripNN` makes a conjunction of evaluates to Booleans. -/
theorem stripNN_bool {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {n : Nat} {e : Expr} {cs : List Expr} (h : stripNN n e = .And cs) {v : Value}
    (hv : feval G O P fuel env e = .Ok v) : ∃ c, v = .BoolV c := by
  cases n with
  | zero =>
    simp only [stripNN] at h
    subst h
    simp only [fevalA] at hv
    exact Inox.Lowered.feval_and_bool _ hv
  | succ n =>
    unfold stripNN at h
    split at h
    · exact feval_not_bool hv
    · subst h
      simp only [fevalA] at hv
      exact Inox.Lowered.feval_and_bool _ hv

/-- A conjunction of guards that eventually hold eventually holds. -/
theorem andA_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {env : Env} :
    ∀ gs : List Expr, (∀ g ∈ gs, ∃ N, ∀ f, N ≤ f → feval_boolA A G O P f env g = .Ok true) →
      ∃ N, ∀ f, N ≤ f → feval_andA A G O P f env gs = .Ok (.BoolV true)
  | [], _ => ⟨0, fun f _ => by simp [feval_andA]⟩
  | g :: gs, h => by
    obtain ⟨N1, h1⟩ := h g (by simp)
    obtain ⟨N2, h2⟩ := andA_true gs fun g' hg => h g' (by simp [hg])
    exact ⟨max N1 N2, fun f hf => by
      rw [feval_andA]; simp [h1 f (by omega), h2 f (by omega)]⟩

/-- Where the guards `pg` eventually hold, `g` eventually has the value of `unwrapGuard pg g`. -/
theorem unwrap_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {env : Env} {pg : List Expr}
    (hpg : ∀ g ∈ pg, ∃ N, ∀ f, N ≤ f → feval_boolA A G O P f env g = .Ok true) (g : Expr) :
    ∃ N, ∀ f, N ≤ f → feval_boolA A G O P f env g = feval_boolA A G O P f env (unwrapGuard pg g) := by
  unfold unwrapGuard
  split
  · next c g' =>
    split
    · next hc =>
      obtain rfl := exprEq_eq _ _ _ hc
      have ht : ∃ N, ∀ f, N ≤ f → feval_boolA A G O P f env (andOfE pg) = .Ok true := by
        match pg, hpg with
        | [g1], hpg => exact hpg g1 (by simp)
        | [], hpg =>
          obtain ⟨N, hN⟩ := andA_true (A := A) (G := G) (O := O) (P := P) (env := env) [] hpg
          exact ⟨N, fun f hf => by simp [andOfE, feval_boolA, fevalA, hN f hf]⟩
        | g1 :: g2 :: gs, hpg =>
          obtain ⟨N, hN⟩ := andA_true (A := A) (G := G) (O := O) (P := P) (env := env) _ hpg
          exact ⟨N, fun f hf => by simp [andOfE, feval_boolA, fevalA, hN f hf]⟩
      obtain ⟨N, hN⟩ := ht
      exact ⟨N, fun f hf => by
        conv => lhs; rw [feval_boolA, fevalA]
        simp only [hN f hf, ↓reduceDIte]
        rw [feval_boolA]⟩
    · exact ⟨0, fun _ _ => rfl⟩
  · exact ⟨0, fun _ _ => rfl⟩

theorem stripAssumes_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ (e : Expr) {w : Value}, fevalA A G O P f env e = .Ok w →
      fevalA A G O P f env (stripAssumes e) = .Ok w
  | e, w, h => by
    cases e with
    | Assume c b =>
      simp only [stripAssumes]
      apply stripAssumes_eval b
      simp only [fevalA] at h
      split at h
      · split at h
        · exact h
        · cases h
      · cases h
      · cases h
    | _ => simpa [stripAssumes] using h

/-- The guards of a chain that `chainAll` relates to its refinements eventually hold, where each
guard that `chk` relates to a refinement of `R` eventually does. -/
theorem chainAll_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {env : Env}
    {chk : Id × Expr → Expr → Bool} {R : List (Id × Expr)}
    (hpart : ∀ a g', a ∈ R → chk a g' = true →
      ∃ N, ∀ f, N ≤ f → feval_boolA A G O P f env g' = .Ok true) :
    ∀ (pg : List Expr) (zs : List ((Id × Expr) × Expr)), chainAll chk pg zs = true →
      (∀ a ∈ zs, a.1 ∈ R) →
      (∀ g ∈ pg, ∃ N, ∀ f, N ≤ f → feval_boolA A G O P f env g = .Ok true) →
      ∀ g ∈ zs.map Prod.snd, ∃ N, ∀ f, N ≤ f → feval_boolA A G O P f env g = .Ok true
  | _, [], _, _, _ => by simp
  | pg, (a, gi) :: rest, h, hR, hpg => by
    simp only [chainAll, Bool.and_eq_true] at h
    obtain ⟨N1, h1⟩ := hpart a _ (hR (a, gi) (by simp)) h.1
    obtain ⟨N0, h0⟩ := unwrap_eval hpg gi
    have hgi : ∃ N, ∀ f, N ≤ f → feval_boolA A G O P f env gi = .Ok true :=
      ⟨max N0 N1, fun f hf => by rw [h0 f (by omega)]; exact h1 f (by omega)⟩
    have ih := chainAll_true hpart (pg ++ [gi]) rest h.2 (fun b hb => hR b (by simp [hb]))
      (fun g hg => by
        rcases List.mem_append.mp hg with hg | hg
        · exact hpg g hg
        · simp at hg; subst hg; exact hgi)
    intro g hg
    simp only [List.map_cons, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hgi
    · exact ih g hg

/-- A value of a chain of refinements of the integers is an integer, and of each refinement of
the chain. -/
theorem refChain_types {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.TypingWF Ps)
    {env : Env} {v : Value} :
    ∀ (T : Ty) (rs : List (Id × Expr)), refChain T = some rs → O.has_type Ps env v T = true →
      O.has_type Ps env v .IntegerType = true ∧
        ∀ a ∈ rs, ∃ U, O.has_type Ps env v (.RefinementType a.1 U a.2) = true
  | T, rs, h, ht => by
    cases T with
    | IntegerType =>
      simp only [refChain, Option.some.injEq] at h
      subst h
      exact ⟨ht, by simp⟩
    | RefinementType y t p =>
      simp only [refChain, Option.map_eq_some_iff] at h
      obtain ⟨rs', h', rfl⟩ := h
      have ht0 := ht
      (rw [(hTW.so hO).has_type] at ht <;> try twf)
      simp only [Bool.and_eq_true] at ht
      obtain ⟨i1, i2⟩ := refChain_types hO hTW t rs' h' ht.1
      refine ⟨i1, fun a ha => ?_⟩
      rcases List.mem_append.mp ha with ha | ha
      · exact i2 a ha
      · simp at ha; subst ha; exact ⟨t, ht0⟩
    | _ => simp [refChain] at h

/-- A value of a kind of primitive values that holds or fails is the Boolean that says so. -/
theorem vt_prim_bool {O : Oracle} {P : Program} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} {v : Value} {r : Bool}
    (hh : Has T Cd .prim v) (hvt : Inox.Closures.VT (O := O) (P := P) v r) : v = .BoolV r := by
  rcases hvt with rfl | ⟨p, e0, k, rfl, -⟩
  · rfl
  · rcases Inox.Lowered.has_prop_any hh with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h

theorem false_sound {G : Graph} {O : Oracle} {Ps P Pc : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
    (hS0 : S.tenv = []) (hPc : Inox.Simplified.ctorsOf Pc = Inox.Simplified.ctorsOf Ps ∧
      Inox.Simplified.sortsOf Pc = Inox.Simplified.sortsOf Ps)
    (hDK : ∀ s tps E v, S.dsorts s = true → erase_all tps = S.dtargs s → closedTys tps = true →
      O.has_type Ps E v (.ADTType s tps) = true →
      Has S.kinds Cd (.data s) v ∧ has_closure v = false)
    (hBI : InvsBool O Ps) (hIH : InvsHeld O Ps) (hRH : RefsHeld O Ps S.held)
    (hGFs : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) → call O Ps true fuel f tps tenv vs = .Ok v →
      Has S.kinds Cd k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    {cg : List (Ty × Id)} {ω : List (Id × Id)} {B : Int} {env' : Env}
    (hCg : ∀ U g, witFnKind cg U = some (.code g) → ∀ vars v,
      O.has_type Ps (.Env [] vars) v U = true → Cd g v) :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (env : Env) (e b' : Expr) (fuel : Int),
      0 ≤ fuel → env_types env = [] → EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
      falseCheck S Pc cg ω n Γ e b' = true →
      ftruth noGraph O Ps fuel env e = .Ok false →
      (∀ p ∈ wits O Ps cg ω env e, WitL S.ctors C env' p cg ω CT) → KeysIn CT (witKeys cg ω e) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b' = .Ok (.BoolV false)
  | 0, _, _, _, _, _, _, _, _, h, _, _, _ => by simp [falseCheck] at h
  | n + 1, Γ, env, e, b', fuel, h0, hty, hE, h, he, hw, hK => by
    unfold falseCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with (((((h | h) | h) | h) | h) | h) | h
    · obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt he
      obtain ⟨hh, v', rv, B', -, hm⟩ :=
        lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fuel.toNat ((lowers_sound _
            1000).1 _ _ _
            _ h)
        B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ hev
      obtain rfl := vt_prim_bool hh hvt
      rw [vr_bool rv] at hm
      exact ⟨max fuel B', fun f hf => hm f hf⟩
    · split at h
      · next ps body =>
        obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
        obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
        simp only [wits, List.mem_append] at hw
        have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simpa [capture, env_types] using hty) hE hp hbs (fun p hp' => hw p (.inl hp'))
            (fnKeys_of (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk))
        rw [hx] at hb hw
        exact false_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hCg n _ _ body b' Nw hNw (by ety) hE'
            h hb
          (fun p hp' => hw p (.inr (.inr hp')))
            (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
      · next e =>
        exact false_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hCg n _ _ e b' fuel h0 hty hE h
            (Inox.FMono.ftruth_of_bool
              (not_not_false (Inox.FMono.ftruth_bool he fun _ hv => feval_not_bool hv)))
          (by simpa [wits] using hw) (by simpa [witKeys] using hK)
      · cases h
    · split at h
      · next x y U p body τ b'' =>
        split at h
        · next k kd hk =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hτ, hph⟩, hb''⟩ := h
          obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
          obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
          simp only [wits, List.mem_append] at hw
          have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simpa [capture, env_types] using hty) hE hp hbs (fun p hp' => hw p (.inl hp'))
              (fnKeys_of (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk))
          obtain ⟨v, hvs, hvt⟩ := one_param hO hTW hp
          have hvt := Inox.Local.has_type_uncapture hO hTW hvt
          have hvt0 := hvt
          have hkv : WitL S.ctors C env' (k, v) cg ω CT :=
            hw (k, v) (.inl (by rw [hvs]; simp [named, hk]))
          (rw [(hTW.so hO).has_type] at hvt <;> try twf)
          simp only [Bool.and_eq_true] at hvt
          obtain ⟨hvU, hvp⟩ := hvt
          rw [(hTW.so hO).holds _ _ _ (hTW.wf hvp)] at hvp
          simp only [decide_eq_true_eq, Bool.and_eq_true] at hvp
          obtain ⟨f0, w0, hf0, hw0⟩ := hvp
          have hf0 := hRH _ _ hph _ _ hf0
          have hEy := envOk_wctx (cg := []) (ω := [(y, k)]) (ps := [.Param y U]) (vs := [v])
            (bs := [.Binding y v]) (Q := Ps) (E := .Env tys vars) hO hTW (by simp) hty hE
            (hTW.params_cons_up hO hvU (hO.params_of_det Oracle.Det.params_nil))
            (by simp [param_ids, bind_all])
            (fun q hq => by
              have hq' : q = (k, v) := by
                simp only [named, List.append_nil] at hq
                unfold witVar at hq
                split at hq
                · next k' _ hl _ =>
                  simp [List.lookup] at hl; subst hl; simpa using hq
                all_goals simp at hq
              subst hq'; exact witL_nil hkv) fnKeys_nil
          simp only [append_env] at hEy
          obtain ⟨hh, v', rv, B', -, hm⟩ :=
            lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 f0.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ hτ) B _ env' hEy (.inl (by ety)) f0 (Int.self_le_toNat f0) _
              (by simpa [env_bind] using hf0)
          obtain rfl := holds_true (fun a b h => by (subst h; rcases Inox.Lowered.has_prop_any hh with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h)) hw0
          rw [vr_bool rv] at hm
          rw [hx] at hb hw
          obtain ⟨B1, h1⟩ := false_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hCg n _ _
            body b'' Nw hNw (by ety) hE' hb'' hb (fun p hp' => hw p (.inr (.inr hp')))
              (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
          exact ⟨max (max f0 B') B1, fun f hf =>
            implies_false_of (hm f (by omega)) (h1 f (by omega))⟩
        · cases h
      · next x a A U body τ b'' =>
        split at h
        · next k ka kb hk =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨hτ, hb''⟩ := h
          obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
          obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
          simp only [wits, List.mem_append] at hw
          have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simpa [capture, env_types] using hty) hE hp hbs (fun p hp' => hw p (.inl hp'))
              (fnKeys_of (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk))
          obtain ⟨v, hvs, hvt⟩ := one_param hO hTW hp
          have hvt := Inox.Local.has_type_uncapture hO hTW hvt
          have hkT : witKindT (.SigmaType [.Param a A] U) = some (.tuple [ka, kb]) := by
            unfold witVar at hk
            split at hk
            · next _ k1 _ hk1 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hk
              obtain ⟨-, rfl⟩ := hk
              exact hk1
            all_goals simp [witFnKind, baseTy] at hk
          obtain ⟨hA, hH, hV⟩ := witT_spec (T := S.kinds) (Cd := Cd) (K := S.ctors) (C := C) (CT := CT) hO hTW hkT
            hvt
          have hW : WitV v (witTy (.SigmaType [.Param a A] U)) := by
            rcases hA with hA | ⟨_, _, _, h, -⟩ | ⟨⟨_, _, h⟩ | ⟨_, _, h⟩, -⟩
            · exact hA
            all_goals cases h
          obtain ⟨v', hkv, hr, -⟩ := hw (k, v) (.inl (by rw [hvs]; simp [named, hk]))
          rw [vr_witV hW hr] at hkv hr
          have hV := hV hr
          have hvt' := hvt
          (rw [(hTW.so hO).has_type] at hvt' <;> try twf)
          cases v with
          | TupleV vs =>
            simp only at hvt'
            (rw [(hTW.so hO).sigma_has_type] at hvt' <;> try twf)
            match vs, hvt', hH, hV, hkv with
            | [va, vb], hvt', hH, hV, hkv =>
              simp only [Bool.and_eq_true] at hvt'
              have hvb : O.has_type Ps (env_bind (.Env tys vars) a va) vb U = true := by
                have := hvt'.2
                (rw [(hTW.so hO).sigma_has_type] at this <;> try twf);
                simpa using this
              cases hH with
              | tupleCons hka hr =>
              cases hr with
              | tupleCons hkb _ =>
              simp only [VK, VKs] at hV
              obtain ⟨hra, hrb, -⟩ := hV
              have hL : ∀ Γ0 env0 e t (fl : Int) (w : Value),
                  EnvOk G O P S.ctors C S.kinds Cd B Γ0 env0 env' CT → env_types env0 = [] →
                  lowersCheck S 1000 Γ0 e t .prim = true →
                  feval noGraph O Ps fl env0 e = .Ok w →
                  (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
                    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β) := by
                intro Γ0 env0 e t fl w hE0 hty0 hc hev
                obtain ⟨hh, v', rv, B', -, hm⟩ :=
                  lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fl.toNat
                    ((lowers_sound _ 1000).1 _ _ _ _ hc) B env0 env' hE0 (.inl hty0) fl (Int.self_le_toNat fl) _
                    hev
                refine ⟨fun a b h => by (subst h; rcases Inox.Lowered.has_prop_any hh with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h), fun β hβ => ?_⟩
                subst hβ
                rw [vr_bool rv] at hm
                exact ⟨max fl B', fun f hf => hm f hf⟩
              obtain ⟨B', hg⟩ := sigGuard_sound hO hTW hRH hL hE (by ety) hτ hvt'.1 hvb hka hkb hra hrb hkv
              rw [hx] at hb hw
              obtain ⟨B1, h1⟩ := false_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs
                hCg n _ _ body b'' Nw hNw (by ety) hE' hb'' hb (fun p hp' => hw p (.inr (.inr hp')))
                  (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
              exact ⟨max B' B1, fun f hf =>
                implies_false_of (hg f (by omega)) (h1 f (by omega))⟩
            | [], hvt', _, _, _ => simp at hvt'
            | [_], hvt', _, _, _ => simp (disch := twf) [(hTW.so hO).sigma_has_type] at hvt'
            | _ :: _ :: _ :: _, hvt', _, _, _ => simp (disch := twf) [(hTW.so hO).sigma_has_type] at hvt'
          | _ => simp at hvt'
        · cases h
      · next x T body bs =>
        split at h
        · next cs hs =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨hkd, hsc⟩ := h
          obtain ⟨kd, hkd'⟩ := Option.isSome_iff_exists.mp hkd
          obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
          obtain ⟨hb, tys, vars, bs0, rfl, hbs, hx⟩ := finst_ok hi
          simp only [wits, List.mem_append] at hw
          obtain ⟨v, hvs, hvt⟩ := one_param hO hTW hp
          have hvt := Inox.Local.has_type_uncapture hO hTW hvt
          rw [hx] at hb
          rw [hvs] at hbs hw
          simp only [param_ids, bind_all, Result.Ok.injEq] at hbs
          subst hbs
          simp only [append_env] at hb
          have hcs := stripNN_false 1000 body
            (Inox.FMono.ftruth_bool hb fun _ hv => stripNN_bool hs hv)
          rw [hs, fevalA] at hcs
          have hks : ∀ k ∈ lookAll x ω, lookup_var (env_vars env') k = .Ok v := by
            intro k hk
            have hh := lookAll_head x ω
            cases hl : lookAll x ω with
            | nil => rw [hl] at hk; cases hk
            | cons k0 t =>
              rw [hl] at hk hh
              simp only [List.head?_cons] at hh
              have hpv := witKind_prim hO hTW hkd' hvt
              rcases List.mem_cons.mp hk with rfl | hk
              · obtain ⟨v', h1, h2, -⟩ :=
                  hw (k, v) (.inl (by simp [named, witVar, ← hh, witKindT_of hkd']))
                rw [vr_prim h2 hpv] at h1
                exact h1
              · obtain ⟨v', h1, h2, -⟩ := hw (k, v) (.inr (.inl (by simp [more, hkd', hl, hk])))
                rw [vr_prim h2 hpv] at h1
                exact h1
          have hL : ∀ Γ0 env0 e t (fl : Int) (w : Value),
              EnvOk G O P S.ctors C S.kinds Cd B Γ0 env0 env' CT ∧ env_types env0 = [] →
              lowersCheck S 1000 Γ0 e t .prim = true →
              feval noGraph O Ps fl env0 e = .Ok w →
              (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
                ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β) := by
            intro Γ0 env0 e t fl w ⟨hE0, hty0⟩ hc hev
            obtain ⟨hh, v', rv, B', -, hm⟩ :=
              lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fl.toNat
                ((lowers_sound _ 1000).1 _ _ _ _ hc) B env0 env' hE0 (.inl hty0) fl (Int.self_le_toNat fl) _ hev
            refine ⟨fun a b h => by (subst h; rcases Inox.Lowered.has_prop_any hh with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h), fun β hβ => ?_⟩
            subst hβ
            rw [vr_bool rv] at hm
            exact ⟨max fl B', fun f hf => hm f hf⟩
          have hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
              lookup_var (env_vars env') k = .Ok v →
              EnvOk G O P S.ctors C S.kinds Cd B (wctx Γ [] [(z, k)] [.Param z U])
                (.Env tys (.Binding z v :: vars)) env' CT ∧
                env_types (.Env tys (.Binding z v :: vars)) = [] := by
            intro z k U hU hkv
            have hEz := envOk_wctx (cg := []) (ω := [(z, k)]) (ps := [.Param z U]) (vs := [v])
              (bs := [.Binding z v]) (Q := Ps) (E := .Env tys vars) hO hTW (by simp) hty hE
              (hTW.params_cons_up hO hU (hO.params_of_det Oracle.Det.params_nil))
              (by simp [param_ids, bind_all])
              (fun q hq => by
                have hq' : q = (k, v) := by
                  simp only [named, List.append_nil] at hq
                  unfold witVar at hq
                  split at hq
                  · next k' _ hl _ =>
                    simp [List.lookup] at hl; subst hl; simpa using hq
                  all_goals simp at hq
                subst hq'; exact witL_of_eq hkv (witKind_prim hO hTW hkd' hvt)) fnKeys_nil
            exact ⟨by simpa only [append_env] using hEz, by ety⟩
          obtain ⟨B', hB'⟩ := split_sound
            (Good := fun Γ0 env0 => EnvOk G O P S.ctors C S.kinds Cd B Γ0 env0 env' CT ∧
              env_types env0 = [])
            hO hTW hRH hL hX hvt _ cs bs hks hsc hcs
          exact ⟨B', fun f hf => by rw [fevalA]; exact hB' f hf⟩
        · cases h
      · cases h
    · split at h
      · next b'' =>
        obtain ⟨B1, h1⟩ := false_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hCg n Γ env
          e b'' fuel h0 hty hE h he hw (by simpa [witKeys] using hK)
        exact ⟨B1, fun f hf => implies_false_of (by simp [fevalA]) (h1 f hf)⟩
      · cases h
    · split at h
      · next x s tps body τ b'' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hτ, hb''⟩ := h
        split at hτ
        · next τi hti =>
          obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
          obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
          simp only [wits, List.mem_append] at hw
          have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simpa [capture, env_types] using hty) hE hp hbs (fun p hp' => hw p (.inl hp'))
              (fnKeys_of (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk))
          obtain ⟨v, hvs, hvt⟩ := one_param hO hTW hp
          have hvt := Inox.Local.has_type_uncapture hO hTW hvt
          rw [hvs] at hbs
          simp only [param_ids, bind_all, Result.Ok.injEq] at hbs
          subst hbs
          obtain ⟨N, hτi⟩ : ∃ N : Int, ∀ f, N ≤ f →
              feval noGraph O Ps f (.Env tys (append_env [.Binding x v] vars)) τi =
                .Ok (.BoolV true) := by
            rw [hPc.1, hPc.2] at hti
            cases Ps with
            | Program fns cs ss is eqs ft =>
              exact typIn_true hO hTW hBI hIH (by simp [env_vars, append_env, lookup_var]) hvt 100 τ τi hti
          have hlow : ∀ Γ0, EnvOk G O P S.ctors C S.kinds Cd B Γ0
              (.Env tys (append_env [.Binding x v] vars)) env' CT →
              lowersCheck S 1000 Γ0 τi τ .prim = true →
              ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true) := by
            intro Γ0 hE0 hc
            obtain ⟨hh, v', rv, B', -, hm⟩ :=
              lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 (max fuel N).toNat
                ((lowers_sound _ 1000).1 _ _ _ _ hc) B _ env' hE0 (.inl (by ety)) (max fuel N)
                (Int.self_le_toNat _) _ (hτi _ (le_max_right _ _))
            rw [vr_bool rv] at hm
            exact ⟨max (max fuel N) B', fun f hf => hm f hf⟩
          have hdE : dataWit S s tps = true →
              EnvOk G O P S.ctors C S.kinds Cd B (dataCtx Γ ω x s)
                (.Env tys (append_env [.Binding x v] vars)) env' CT := by
            intro hdw
            simp only [dataWit, Bool.and_eq_true] at hdw
            obtain ⟨⟨hds, hta⟩, hcl⟩ := hdw
            refine envOk_dctx (cg := cg) hE (hDK s tps _ v hds (tysEqB_eq hta) hcl hvt).1
              (hDK s tps _ v hds (tysEqB_eq hta) hcl hvt).2 fun y hy => ?_
            exact hw (y, v) (.inl (by
              rw [hvs]; simp [named, witVar, hy, witKindT, ewitKind, baseTy, hcl]))
          obtain ⟨B', hm⟩ : ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true) := by
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hτ
            rcases hτ with hτ | ⟨hdw, hτ⟩
            · exact hlow _ hE' hτ
            · exact hlow _ (hdE hdw) hτ
          rw [hx] at hb hw
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hb''
          obtain ⟨B1, h1⟩ : ∃ B1 : Int, ∀ f, B1 ≤ f → feval G O P f env' b'' = .Ok (.BoolV false) := by
            rcases hb'' with hb'' | ⟨hdw, hb''⟩
            · exact false_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hCg n _ _
                body b'' Nw hNw (by ety) hE' hb'' hb (fun p hp' => hw p (.inr (.inr hp')))
                  (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
            · exact false_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hCg n _ _
                body b'' Nw hNw (by ety) (hdE hdw) hb'' hb (fun p hp' => hw p (.inr (.inr hp')))
                  (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
          exact ⟨max (max fuel B') B1, fun f hf =>
            implies_false_of (hm f (by omega)) (h1 f (by omega))⟩
        · cases hτ
      · cases h
    · split at h
      · next x T body τ b'' =>
        split at h
        · next k kd rs hk hrs =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
          obtain ⟨⟨⟨hne, hlen⟩, hch⟩, hb''⟩ := h
          obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
          obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
          simp only [wits, List.mem_append] at hw
          have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simpa [capture, env_types] using hty) hE hp hbs (fun p hp' => hw p (.inl hp'))
              (fnKeys_of (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk))
          obtain ⟨v, hvs, hvt⟩ := one_param hO hTW hp
          have hvt := Inox.Local.has_type_uncapture hO hTW hvt
          have hkv : WitL S.ctors C env' (k, v) cg ω CT :=
            hw (k, v) (.inl (by rw [hvs]; simp [named, hk]))
          obtain ⟨hvI, hparts⟩ := refChain_types hO hTW T rs hrs hvt
          -- each guard eventually holds
          have hpart : ∀ (a : Id × Expr) (g' : Expr), a ∈ rs →
              (heldE S.held a.2 && lowersCheck S 1000 (wctx Γ [] [(a.1, k)] [.Param a.1 .IntegerType])
                (stripAssumes a.2) g' .prim ||
                gfPredCheck S (wctx Γ [] [(a.1, k)] [.Param a.1 .IntegerType]) a.2 g') = true →
              ∃ N, ∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' g' = .Ok true := by
            rintro ⟨y, p⟩ g' ha hc
            obtain ⟨U, hU⟩ := hparts _ ha
            (rw [(hTW.so hO).has_type] at hU <;> try twf)
            simp only [Bool.and_eq_true] at hU
            obtain ⟨-, hvp⟩ := hU
            rw [(hTW.so hO).holds _ _ _ (hTW.wf hvp)] at hvp
            simp only [decide_eq_true_eq, Bool.and_eq_true] at hvp
            obtain ⟨f0, w0, hf0, hw0⟩ := hvp
            have hEy := envOk_wctx (cg := []) (ω := [(y, k)]) (ps := [.Param y .IntegerType]) (vs := [v])
              (bs := [.Binding y v]) (Q := Ps) (E := .Env tys vars) hO hTW (by simp) hty hE
              (hTW.params_cons_up hO hvI (hO.params_of_det Oracle.Det.params_nil))
              (by simp [param_ids, bind_all])
              (fun q hq => by
                have hq' : q = (k, v) := by
                  simp only [named, List.append_nil] at hq
                  unfold witVar at hq
                  split at hq
                  · next k' _ hl _ =>
                    simp [List.lookup] at hl; subst hl; simpa using hq
                  all_goals simp at hq
                subst hq'; exact witL_nil hkv) fnKeys_nil
            simp only [append_env] at hEy
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
            rcases hc with ⟨hph, hτ⟩ | hc
            · have hf0 := hRH _ _ hph _ _ hf0
              have hs := stripAssumes_eval p hf0
              obtain ⟨hh, v', rv, B', -, hm⟩ :=
                lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 f0.toNat
                  ((lowers_sound _ 1000).1 _ _ _ _ hτ) B _ env' hEy (.inl (by ety)) f0
                  (Int.self_le_toNat f0) _ (by simpa [env_bind] using hs)
              obtain rfl := holds_true (fun a b h => by (subst h; rcases Inox.Lowered.has_prop_any hh with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h)) hw0
              rw [vr_bool rv] at hm
              exact ⟨max f0 B', fun f hf => by simp [feval_boolA, hm f (by omega)]⟩
            · -- a call that `gfuns` answers: its value in the semantics is that of the graph
              unfold gfPredCheck at hc
              split at hc
              · next f tps as g tps' as' =>
                split at hc
                · next g0 ks kr hgf =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc
                  obtain ⟨⟨⟨⟨rfl, hkp⟩, hks⟩, hha⟩, hlow⟩ := hc
                  rw [eval] at hf0
                  split at hf0
                  · next ws hws =>
                    have htup := hRH _ _ hha _ _ (show eval O Ps true f0 _ (.Tuple as) = .Ok (.TupleV ws) by
                      rw [eval, hws])
                    obtain ⟨hh, t', rt, B', -, hm⟩ :=
                      lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 f0.toNat
                        ((lowers_sound _ 1000).1 _ _ _ _ hlow) B _ env' hEy (.inl (by ety)) f0
                        (Int.self_le_toNat f0) _ (by simpa [env_bind] using htup)
                    obtain ⟨ws', rfl, hvrs⟩ := vk_tuple_inv rt
                    have hws' : ws' = ws := vks_primLike_eq hks hh hvrs
                    subst hws'
                    obtain ⟨hkr, gg, hgg, hggv⟩ := hGFs f _ ks kr hgf f0 tps _ ws' w0 hh hf0
                    have hpv := has_primLike hkp hkr
                    obtain rfl := holds_true (fun a b h => by subst h; simp [IsPrim] at hpv) hw0
                    refine ⟨max 1 (max f0 B'), fun f hf => ?_⟩
                    have es := eval_tuple_inv (hm f (by omega))
                    simp only [feval_boolA, fevalA, es]
                    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
                    simp only [hggv]
                  · cases hf0
                  · cases hf0
                · cases hc
              · cases hc
          have hall := chainAll_true hpart [] _ hch
            (fun a ha => (List.of_mem_zip ha).1) (by simp)
          have hsnd : (rs.zip (chainGuards rs τ)).map Prod.snd = chainGuards rs τ :=
            List.map_snd_zip (by omega)
          rw [hsnd] at hall
          obtain ⟨B', hm⟩ : ∃ B' : Int, ∀ f, B' ≤ f →
              feval_boolA (asmC G O P) G O P f env' τ = .Ok true := by
            by_cases h1 : rs.length = 1
            · exact hall τ (by simp [chainGuards, h1])
            · rw [show chainGuards rs τ = chainAnds τ by simp [chainGuards, h1]] at hall hlen
              cases τ with
              | And gs =>
                obtain ⟨N, hN⟩ := andA_true gs (fun g hg => hall g (by simpa [chainAnds] using hg))
                exact ⟨N, fun f hf => by simp [feval_boolA, fevalA, hN f hf]⟩
              | _ =>
                simp [chainAnds] at hlen
                exact absurd (List.length_eq_zero_iff.1 hlen.symm) (by simpa using hne)
          rw [hx] at hb hw
          obtain ⟨B1, h1⟩ := false_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hCg n _ _
            body b'' Nw hNw (by ety) hE' hb'' hb (fun p hp' => hw p (.inr (.inr hp')))
              (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
          exact ⟨max B' B1, fun f hf =>
            implies_false_of (Inox.Lowered.eval_bool_ok (hm f (by omega))) (h1 f (by omega))⟩
        · cases h
      · cases h
    · split at h
      · next x T c τ b'' =>
        obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
        obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
        simp only [wits, List.mem_append] at hw
        have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simpa [capture, env_types] using hty) hE hp hbs (fun p hp' => hw p (.inl hp'))
            (fnKeys_of (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk))
        obtain ⟨v, hvs, hvt⟩ := one_param hO hTW hp
        have hvt := Inox.Local.has_type_uncapture hO hTW hvt
        rw [hvs] at hbs
        simp only [param_ids, bind_all, Result.Ok.injEq] at hbs
        subst hbs
        rw [hx] at hb
        simp only [append_env] at hb hE'
        have hc := not_not_false
          (Inox.FMono.ftruth_bool hb fun _ hv => feval_not_bool hv)
        exact piPair_sound hO hTW hRH (fun e t fl w hct hev => by
            obtain ⟨hh, v', rv, B', -, hm⟩ :=
              lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fl.toNat
                ((lowers_sound _ 1000).1 _ _ _ _ hct) B _ env' hE' (.inl (by ety)) fl
                (Int.self_le_toNat fl) _ hev
            refine ⟨fun a b h => by (subst h; rcases Inox.Lowered.has_prop_any hh with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h), fun β hβ => ?_⟩
            subst hβ
            rw [vr_bool rv] at hm
            exact ⟨max fl B', fun f hf => hm f hf⟩)
          hvt h hc
      · cases h

end Inox.Joined
