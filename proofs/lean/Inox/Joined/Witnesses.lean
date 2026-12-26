/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Evaluated
public import Inox.FLocal
public import Inox.Joined.PiTypings
public import Inox.LocalTyping
public import Inox.Joined.Up
public import Inox.Joined.CollWit
public import Inox.Joined.SplitConjuncts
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

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)
open Inox.Lowered.Evaluated (noFail noFail_false FailsOf bool_ok)

variable {Gs : Graph}

variable {fe : FunctionEquality} {cd : Value → Int}

/-! ## Witnesses of existentials -/

/-- The kind of the values of a parameter of a quantifier that a variable of the query may
witness: the primitive types whose values are lowered to themselves (`keptTy`). -/
def witKind (T : Ty) : Option LK := if keptTy T then some (primK T) else none

theorem witKind_spec {T : Ty} {k : LK} (h : witKind T = some k) :
    keptTy T = true ∧ k = primK T := by
  unfold witKind at h
  split at h
  · next hk => cases h; exact ⟨hk, rfl⟩
  · cases h

theorem witKind_isSome {T : Ty} : (witKind T).isSome = keptTy T := by
  cases h : keptTy T <;> simp [witKind, h]

theorem witKind_kept {T : Ty} (h : keptTy T = true) : ∃ k, witKind T = some k :=
  Option.isSome_iff_exists.mp (witKind_isSome.trans h)

/-- The kind of the values of a parameter of a quantifier that a variable of the query may
witness, which is of the value that the witness is lowered to: those of `witKind`, or any
values, those of a sort of closed type arguments. -/
def ewitKind : Ty → Option LK
  | .ADTType _ tps => if closedTys tps then some .any else none
  | T => witKind T

/-- The kinds of the components of a tuple that a variable of the query may witness. -/
def witKinds : List Ty → Option (List LK)
  | [] => some []
  | T :: Ts => match witKind (baseTy T), witKinds Ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none

/-- The kind of the values of a parameter of a quantifier that a variable of the query may
witness, where the quantifier is false: those of `witKind`, and tuples of these, which the
dependent pairs of a first component and of a second one that may depend on it are, and sets and
maps of primitive values (`collWit`). -/
def witKindT : Ty → Option LK
  | .TupleType Ts => (witKinds Ts).map .tuple
  | .SigmaType [.Param _ A] U => (witKinds [A, U]).map .tuple
  | .SetType A => (collWit (.SetType A)).map (·.2)
  | .MapType A B => (collWit (.MapType A B)).map (·.2)
  | T => ewitKind T

/-- The type of the variable of the query that witnesses a parameter of the type `T`, where
`witKindT` gives it a kind: its components, or its elements, without their refinements. -/
def witTy : Ty → Ty
  | .TupleType Ts => .TupleType (Ts.map baseTy)
  | .SigmaType [.Param _ A] U => .TupleType [baseTy A, baseTy U]
  | .SetType A => .SetType (baseTy A)
  | .MapType A B => .MapType (baseTy A) (baseTy B)
  | T => T

theorem witKindT_of {U : Ty} {k : LK} (h : witKind U = some k) : witKindT U = some k := by
  have hk := (witKind_spec h).1
  cases U <;> simp [keptTy] at hk <;> simpa [witKindT, ewitKind] using h

/-- What the link says of the variables of the query that witness parameters of quantifiers. -/
structure Wits where
  /-- The functions that apply the function values of the types, with whether functions are total
  (`witGraph`). -/
  fns : List (Ty × Id × Bool) := []
  /-- The kinds of the values of the other types whose values are lowered by their types, those of
  elements (`ekOf`), where `witKindT` gives none, and of the datatypes whose values are lowered along
  the types of their fields. -/
  ek : Ty → Option LK := fun _ => none
  ek_wit : ∀ U, (witKindT U).isSome = true → (∀ s tps, U ≠ .ADTType s tps) →
    ek U = none ∧ ek (witTy U) = none := by simp
  ek_fn : ∀ As B, ek (.FunctionType As B) = none := by simp
  ek_pi : ∀ ps B, ek (.PiType ps B) = none := by simp
  /-- The instances of the sorts, at type arguments, whose values are lowered by their types. -/
  dk : Id → List Ty → Option Id := fun _ _ => none
  /-- Whether the variables of the query witness the parameters of datatypes at type arguments
  with type parameters, at any values (`freeAdt`): where the type environment is empty, as at the
  top of the input, where these type parameters are the input's own (`InputRead.freeTenv`). -/
  free : Bool := false

/-- A datatype at type arguments that the empty type environment resolves to themselves, with
type parameters, which `ewitKind` gives no kind. -/
def freeAdt : Ty → Bool
  | .ADTType _ tps => unboundTys tps
  | _ => false

/-- The type of the variable of the query that witnesses a parameter of the type `U` without its
refinements: that of `witTy`, or `U`, where `witKindT` gives it no kind. -/
def witKeyTy (U : Ty) : Ty := if (witKindT U).isSome then witTy U else U

/-- The kind of the values of a parameter of a quantifier of function values that a variable of
the query may witness: the code of the closure, which the function of `cg` of its type applies
(`witGraph`). -/
def witFnKind (cg : Wits) : Ty → Option LK
  | T@(.FunctionType _ _) | T@(.PiType _ _) => (witGraph cg.fns T).map .code
  | _ => none

/-- The kind that `witKindT` gives the type, where `cg` gives it none. -/
def witKindW (cg : Wits) (U : Ty) : Option LK := if (cg.ek U).isSome then none else witKindT U

theorem witKindW_none {cg : Wits} {U : Ty} (h : cg.ek U = none) : witKindW cg U = witKindT U := by
  simp [witKindW, h]

@[simp] theorem witKindW_nil {U : Ty} : witKindW {} U = witKindT U := rfl

theorem witKindW_some {cg : Wits} {U : Ty} {k : LK} (h : witKindW cg U = some k) :
    witKindT U = some k ∧ cg.ek U = none := by
  unfold witKindW at h
  split at h
  · cases h
  · next hn => exact ⟨h, by simpa using hn⟩

/-- `cg` gives the types of `witKindT` that are no datatypes no kind. -/
theorem witKindW_eq {cg : Wits} {U : Ty} (h : ∀ s tps, U ≠ .ADTType s tps) :
    witKindW cg U = witKindT U := by
  cases hk : witKindT U with
  | none => simp [witKindW, hk]
  | some k => rw [witKindW_none (cg.ek_wit U (by simp [hk]) h).1, hk]

/-- The key of a type that isn't witnessed at the kind of `witKindT` is the type. -/
theorem witKeyTy_W {cg : Wits} {U : Ty} (h : witKindW cg U = none) : witKeyTy U = U := by
  by_cases hA : ∃ s tps, U = .ADTType s tps
  · obtain ⟨s, tps, rfl⟩ := hA; unfold witKeyTy; split <;> rfl
  · rw [witKindW_eq fun s tps he => hA ⟨s, tps, he⟩] at h
    simp [witKeyTy, h]

/-- The variable of the query that `ω` matches with the parameter `x` of the type `T`, where it
may witness it, with its kind: that of the type that `T` refines, if it is a refinement. -/
def witVar (cg : Wits) (ω : List (Id × Id)) (x : Id) (T : Ty) : Option (Id × LK) :=
  match ω.lookup x, witKindW cg (baseTy T) with
  | some y, some k => some (y, k)
  | some y, none => (((witFnKind cg (baseTy T)).or (cg.ek (baseTy T))).or
      (if cg.free && freeAdt (baseTy T) then some .any else none)).map (y, ·)
  | _, _ => none

/-- The variable of a witness is that of `ω`, of the kind of `witKindT`, of the function values of
the type, or of the elements of the type. -/
theorem witVar_cases {cg : Wits} {ω : List (Id × Id)} {x y : Id} {T : Ty} {k : LK}
    (h : witVar cg ω x T = some (y, k)) : ω.lookup x = some y ∧
      (witKindT (baseTy T) = some k ∧ cg.ek (baseTy T) = none ∨
      witKindW cg (baseTy T) = none ∧ (witFnKind cg (baseTy T) = some k ∨
        witFnKind cg (baseTy T) = none ∧ (cg.ek (baseTy T) = some k ∨
          cg.ek (baseTy T) = none ∧ cg.free = true ∧ freeAdt (baseTy T) = true ∧ k = .any))) := by
  unfold witVar at h
  split at h
  · next hy hk => cases h; exact ⟨hy, .inl (witKindW_some hk)⟩
  · next hy hk =>
    obtain ⟨k', hk', he⟩ := Option.map_eq_some_iff.mp h
    cases he
    refine ⟨hy, .inr ⟨hk, ?_⟩⟩
    cases hf : witFnKind cg (baseTy T) with
    | some _ => rw [hf] at hk'; exact .inl (by simpa using hk')
    | none =>
      rw [hf] at hk'
      cases he : cg.ek (baseTy T) with
      | some _ => rw [he] at hk'; exact .inr ⟨rfl, .inl (by simpa using hk')⟩
      | none =>
        rw [he] at hk'
        simp only [Option.none_or] at hk'
        split at hk'
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          cases hk'; exact .inr ⟨rfl, .inr ⟨rfl, hc.1, hc.2, rfl⟩⟩
        · cases hk'
  · cases h

/-- `Γ` under the parameters `ps` of a quantifier: each is the variable of the query that
witnesses it, or isn't lowered. -/
def wctx (Γ : Id → Option (Expr × LK)) (cg : Wits) (ω : List (Id × Id)) :
    List Param → Id → Option (Expr × LK)
  | [] => Γ
  | .Param x T :: ps =>
    bindCtx (wctx Γ cg ω ps) x ((witVar cg ω x T).map fun (y, k) => (.Variable y, k))

/-- The variables of the query that witness the parameters `ps`, with the values `vs`. -/
def named (cg : Wits) (ω : List (Id × Id)) : List Param → List Value → List (Id × Value)
  | .Param x T :: ps, v :: vs =>
    ((witVar cg ω x T).map fun (y, _) => (y, v)).toList ++ named cg ω ps vs
  | _, _ => []

/-- The variables of the query that witness the parameters `ps`, with their types. -/
def keysOf (cg : Wits) (ω : List (Id × Id)) : List Param → List (Id × Ty)
  | .Param x T :: ps => ((witVar cg ω x T).map fun (y, _) => (y, witKeyTy (baseTy T))).toList ++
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

/-- The kind of the values of a parameter of a quantifier that several variables of the query may
witness, each in a conjunct of its body: those of `witKindT` whose values are lowered to
themselves, the integers, the Booleans and tuples of these. -/
def moreKind : Ty → Option LK
  | .ADTType _ _ | .SetType _ | .MapType _ _ => none
  | T => witKindT T

theorem moreKind_adt {T : Ty} {k : LK} (h : moreKind T = some k) (s : Id) (tps : List Ty) :
    T ≠ .ADTType s tps := by
  rintro rfl; cases h

theorem moreKind_of {T : Ty} {k : LK} (h : moreKind T = some k) : witKindT T = some k := by
  unfold moreKind at h
  split at h <;> first | exact h | cases h

/-- The variables of the query after the first that `ω` matches with the one parameter of a
quantifier, with its value `v`: where the body of the quantifier is a conjunction that the
generator splits, a variable witnesses the parameter in each conjunct, and all are of the value
of the one witness of the quantifier. -/
def more (cg : Wits) (ω : List (Id × Id)) : List Param → List Value → List (Id × Value)
  | [.Param x T], vs => (lookAll x ω).tail.flatMap fun y => named cg [(x, y)] [.Param x T] vs
  | _, _ => []

/-- The variables of `more`, with their types. -/
def moreKeys (cg : Wits) (ω : List (Id × Id)) : List Param → List (Id × Ty)
  | [.Param x T] => (lookAll x ω).tail.flatMap fun y => keysOf cg [(x, y)] [.Param x T]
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
noncomputable def witness (Gs : Graph) (O : Oracle) (P : Program) (env : Env) (ps : List Param)
    (body : Expr) : List Value :=
  if h : ∃ n : Nat, ∃ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
      ftinstance Gs O P n env ps vs body = .Ok false then
    Classical.choose (Nat.find_spec h)
  else []

/-- The variables of the query that witness the parameters of the quantifiers of `e`, with
their values: those of `e`, a quantifier, and those of its body, where it is false, under
double negations, in the conclusions of implications and in the operands of disjunctions. -/
noncomputable def wits (Gs : Graph) (O : Oracle) (P : Program) (cg : Wits) (ω : List (Id × Id)) :
    Env → Expr → List (Id × Value)
  | env, .Forall ps body =>
    named cg ω ps (witness Gs O P env ps body) ++ (more cg ω ps (witness Gs O P env ps body) ++
      wits Gs O P cg ω (extEnv env ps (witness Gs O P env ps body)) body)
  | env, .Not (.Not e) => wits Gs O P cg ω env e
  | env, .PropImplies _ r => wits Gs O P cg ω env r
  | env, .PropOr ps => ps.attach.flatMap fun ⟨p, _⟩ => wits Gs O P cg ω env p
  | env, .PropAnd ps => ps.attach.flatMap fun ⟨p, _⟩ => wits Gs O P cg ω env p
  | _, _ => []

/-- The variables of the query that witness the parameters of the quantifiers of `e`, with
their types. -/
def witKeys (cg : Wits) (ω : List (Id × Id)) : Expr → List (Id × Ty)
  | .Forall ps body => keysOf cg ω ps ++ (moreKeys cg ω ps ++ witKeys cg ω body)
  | .Not (.Not e) => witKeys cg ω e
  | .PropImplies _ r => witKeys cg ω r
  | .PropOr ps => ps.attach.flatMap fun ⟨p, _⟩ => witKeys cg ω p
  | .PropAnd ps => ps.attach.flatMap fun ⟨p, _⟩ => witKeys cg ω p
  | _ => []

open Classical in
/-- The values of the arguments `es`, where they have some with some fuel. -/
noncomputable def argVals (Gs : Graph) (O : Oracle) (P : Program) (env : Env) (es : List Expr) : List Value :=
  if h : ∃ n : Nat, ∃ vs, feval Gs O P n env (.Tuple es) = .Ok (.TupleV vs) then
    Classical.choose (Classical.choose_spec h)
  else []

/-- `wits`, where a call of a function of `P` is its body, where its parameters are the values of
its arguments, and the parameters of a quantifier that it is are at the instance of the type
arguments. -/
noncomputable def witsC (Gs : Graph) (O : Oracle) (P : Program) (cg : Wits) (ω : List (Id × Id)) (env : Env) :
    Expr → List (Id × Value)
  | .FunctionInvocation f tps es => match P with
    | .Program fns _ _ _ _ _ => match lookup_fun fns f with
      | .Ok (.FunDef _ tparams ps _ _ body) => match bind_all ps (argVals Gs O P env es) with
        | .Ok bs => wits Gs O P (if tps = [] then cg else {}) ω
          (.Env (bind_types tparams tps (env_types env)) bs) (instQ (tparams.zip tps) body)
        | _ => []
      | _ => []
  | e => wits Gs O P cg ω env e

/-- `witKeys`, where a call of a function of `fns` is its body. -/
def witKeysC (fns : List FunDef) (cg : Wits) (ω : List (Id × Id)) : Expr → List (Id × Ty)
  | .FunctionInvocation f tps _ => match lookup_fun fns f with
    | .Ok (.FunDef _ tparams _ _ _ body) =>
      witKeys (if tps = [] then cg else {}) ω (instQ (tparams.zip tps) body)
    | _ => []
  | e => witKeys cg ω e

/-- `witKeysC` of the functions of `P`. -/
def witKeysP (P : Program) (cg : Wits) (ω : List (Id × Id)) (e : Expr) : List (Id × Ty) :=
  match P with
  | .Program fns _ _ _ _ _ => witKeysC fns cg ω e

theorem witKeysP_forall {P : Program} {cg : Wits} {ω : List (Id × Id)} {ps : List Param}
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

/-- The guard `g` of a refinement after the guards `pg` of those before it in a chain: Inox
checks a predicate that may fail only where the predicates before it hold, `(ite c g' false)`,
where `c` is their conjunction, which is `g'` where they hold. -/
def unwrapGuard (pg : List Expr) (g : Expr) : Expr :=
  match g with
  | .IfExpr c g' (.BooleanLiteral false) => if exprEq 1000 c (andOfE pg) then g' else g
  | _ => g

/-- Whether the predicates of the refinements `rs`, of the variable `k` of the query, are
lowered to the expressions `τs`, in order, each of which may be checked only where the ones
before it, `pg` and those of `τs`, hold (`unwrapGuard`). -/
def typsCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (k : Id) :
    List Expr → List (Id × Ty × Expr) → List Expr → Bool
  | _, [], [] => true
  | pg, (y, U, p) :: rs, t :: τs =>
    lowersCheck S 1000 (wctx Γ {} [(y, k)] [.Param y U]) p (unwrapGuard pg t) .prim &&
      truthOk S p && typsCheck S Γ k (pg ++ [t]) rs τs
  | _, _, _ => false

theorem typsCheck_held {S : LSig} {Γ : Id → Option (Expr × LK)} {k : Id} :
    ∀ (pg : List Expr) (rs : List (Id × Ty × Expr)) (τs : List Expr),
      typsCheck S Γ k pg rs τs = true → ∀ r ∈ rs, truthOk S r.2.2 = true
  | _, [], _, _, r, hr => by simp at hr
  | pg, (y, U, p) :: rs, t :: τs, h, r, hr => by
    simp only [typsCheck, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1.2
    · exact typsCheck_held _ rs τs h.2 r hr
  | _, _ :: _, [], h, _, _ => by simp [typsCheck] at h

/-- Whether `τ` is what the typing of the variable `k` of the query at the type `T` is lowered
to: the predicate of its refinement, or the conjunction of those of its refinements, the
innermost first. -/
def typCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (k : Id) (T : Ty) (τ : Expr) : Bool :=
  typsCheck S Γ k [] (refsOf 100 T) [τ] ||
    match τ with
    | .And τs => typsCheck S Γ k [] (refsOf 100 T) τs
    | _ => false

/-- The guard `τ` of the query is lowered from the refinements of a parameter of the type
`.SigmaType [.Param a A] U`, which the variable `k` of the query witnesses, of the kinds `ka`
and `kb` of its components: the refinement of `A`, of its first component, or that of `U`, of its
second one, where `a` is the first component, or the conjunction of both, where the second may be
checked only where the first holds (`unwrapGuard`). -/
def sigGuardOk (S : LSig) (Γ : Id → Option (Expr × LK)) (k : Id) (ka kb : LK) (a : Id) (A U : Ty)
    (τ : Expr) : Bool :=
  let s1 := Expr.TupleSelect (.Variable k) 1
  let s2 := Expr.TupleSelect (.Variable k) 2
  match A, U, τ with
  | .RefinementType a' _ q, .RefinementType b _ p, .And [q', p'] =>
    (truthOk S q && lowersCheck S 1000 (bindCtx Γ a' (some (s1, ka))) q q' .prim) &&
      (truthOk S p &&
        lowersCheck S 1000 (bindCtx (bindCtx Γ a (some (s1, ka))) b (some (s2, kb))) p
          (unwrapGuard [q'] p') .prim)
  | .RefinementType a' _ q, _, q' =>
    truthOk S q && lowersCheck S 1000 (bindCtx Γ a' (some (s1, ka))) q q' .prim
  | _, .RefinementType b _ p, p' =>
    truthOk S p &&
      lowersCheck S 1000 (bindCtx (bindCtx Γ a (some (s1, ka))) b (some (s2, kb))) p p' .prim
  | _, _, _ => false

/-- Whether the conjunct `c` of the body of a quantifier of the parameter `x` of the type `T` is
lowered to `b`, where the variable `k` of the query witnesses `x`: under the typing of `k`, if
`T` is refined, or a dependent pair of refined components. -/
def pairCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (x : Id) (T : Ty) (k : Id) (c b : Expr) :
    Bool :=
  match refsOf 100 T with
  | [] => lowersCheck S 1000 (wctx Γ {} [(x, k)] [.Param x T]) c b .prim ||
    piPairCheck S (wctx Γ {} [(x, k)] [.Param x T]) x T c b ||
    (match T, witKindT T, b with
    | .SigmaType [.Param a A] U, some (.tuple [ka, kb]), .Implies τ b'' =>
      sigGuardOk S Γ k ka kb a A U τ &&
        lowersCheck S 1000 (wctx Γ {} [(x, k)] [.Param x T]) c b'' .prim
    | _, _, _ => false)
  | _ :: _ => match b with
    | .Implies τ b'' =>
      typCheck S Γ k T τ && lowersCheck S 1000 (wctx Γ {} [(x, k)] [.Param x T]) c b'' .prim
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

/-- The kinds of the variables of a predicate on `y`, of the type `b`. -/
def varK (y : Id) (b : Ty) : Id → Option ValK := fun z => if z = y then some (valKOf b) else none

/-- The variable, the base and the predicate of the refinement, of a chain over a type of `keptTy`,
that the type `T` of a field is, or the type argument of `σ` of its type parameter. -/
def fieldRef (σ : List (Id × Ty)) : Option Ty → Option (Id × Ty × Expr)
  | some (.RefinementType y U q) => (refChainB U).map fun r => (y, r.1, q)
  | some (.TypeParameter a) => match σ.lookup a with
    | some (.RefinementType y U q) => (refChainB U).map fun r => (y, r.1, q)
    | _ => none
  | _ => none

/-- What the conjunct `a` of the typing of a variable of the query, of the field `f` of the
fields `fs` where the type parameters are those of `σ`, is lowered from: `true`, or the
refinement of the field by a predicate with a value of `pkind`, where its variable is the
selection of the field of `x`. -/
def refIn (x : Id) (σ : List (Id × Ty)) (fs : List Param) (f : Id) : Expr → Option Expr
  | .BooleanLiteral true => some (.BooleanLiteral true)
  | _ => match fieldRef σ (fieldTy fs f) with
    | some (y, b, q) =>
      if pkind (varK y b) q = some .bool then some (.Let y (.ADTSelector (.Variable x) f) q) else none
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
    | some (y, b, q) =>
      if pkind (varK y b) q = some .bool then some (.Let y (.ADTSelector (.Variable x) f) q) else none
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

/-- The constructors of the sort `s` have no field of a quotient, whose selections the graph of the
input may answer. -/
def quotFreeSort (S : LSig) (cs : List Constructor) (s : Id) : Bool :=
  (sortCtors cs s).all fun (_, fs) => S.plainFields fs

theorem plainFields_mem {S : LSig} {fs : List Param} (h : S.plainFields fs = true) {p : Param}
    (hp : p ∈ fs) : S.quotf (paramName p) = false := by
  cases p
  simpa [LSig.plainFields, paramName] using (List.all_eq_true.1 h) _ hp

theorem fieldTy_sel {G : Graph} : ∀ {fs : List Param} {f : Id} {T : Ty},
    (∀ p ∈ fs, G.sel (paramName p) = none) → fieldTy fs f = some T → G.sel f = none
  | .Param g U :: fs, f, T, h, hf => by
    simp only [fieldTy] at hf
    split at hf
    · next he => subst he; exact h _ List.mem_cons_self
    · exact fieldTy_sel (fun p hp => h p (List.mem_cons_of_mem _ hp)) hf
  | [], _, _, _, hf => by simp [fieldTy] at hf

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

/-- `Γ` where the variable of the query that `ω` matches with the parameter `x` of the sort `s`
witnesses it as a value of the datatype of the instance `s`. -/
def dataCtx (Γ : Id → Option (Expr × LK)) (ω : List (Id × Id)) (x s : Id) :
    Id → Option (Expr × LK) :=
  bindCtx Γ x ((ω.lookup x).map fun y => (.Variable y, .data s))

/-- A witness of a parameter of the type `.ADTType s tps` is related to the variable of the query
that witnesses it as a value of the datatype of its instance: `s` is of `dsorts`, at these type
arguments. -/
def dataWit (S : LSig) (s : Id) (tps : List Ty) : Bool :=
  S.dsorts s (erase_all tps) && closedTys tps

/-- The instance of the sort `s` at the type arguments `tps`, where `dataWit` accepts it. -/
def dataWitI (S : LSig) (s : Id) (tps : List Ty) : Option Id :=
  if dataWit S s tps then some (S.instOf s (erase_all tps)) else none

theorem dataWitI_eq {S : LSig} {s : Id} {tps : List Ty} (h : dataWit S s tps = true) :
    dataWitI S s tps = some (S.instOf s (erase_all tps)) := by simp only [dataWitI, h, ite_true]

/-- The instance of the sort `s` at the type arguments `tps`, where `dataWit` accepts it, or that of
`dk`. -/
def witInst (S : LSig) (dk : Id → List Ty → Option Id) (s : Id) (tps : List Ty) : Option Id :=
  (dataWitI S s tps).or (dk s tps)

theorem witInst_eq {S : LSig} {dk : Id → List Ty → Option Id} {s : Id} {tps : List Ty}
    (h : dataWit S s tps = true) : witInst S dk s tps = some (S.instOf s (erase_all tps)) := by
  simp only [witInst, dataWitI_eq h, Option.some_or]

/-- The sorts of `dk`, for the witnesses of `e`: no sort where `e` is a call with type arguments, whose
witnesses may be of types that mention them. -/
def exDK (dk : Id → List Ty → Option Id) : Expr → Id → List Ty → Option Id
  | .FunctionInvocation _ (_ :: _) _ => fun _ _ => none
  | _ => dk

/-- The variable of the query that witnesses the parameter `x` of the type `T`, with its kind:
the values of the instance that `dk` gives, where `T` refines a type of closed type arguments, and
that of `witVar` otherwise. -/
def witVarK (dk : Id → List Ty → Option Id) (cg : Wits) (ω : List (Id × Id)) (x : Id)
    (T : Ty) : Option (Id × LK) :=
  match baseTy T with
  | .ADTType s tps =>
    match dk s tps with
    | some i => if closedTys tps then (ω.lookup x).map fun y => (y, .data i) else witVar cg ω x T
    | none => witVar cg ω x T
  | _ => witVar cg ω x T

/-- `wctx`, where the parameters are witnessed as `witVarK` gives it. -/
def wctxK (dk : Id → List Ty → Option Id) (Γ : Id → Option (Expr × LK)) (cg : Wits)
    (ω : List (Id × Id)) : List Param → Id → Option (Expr × LK)
  | [] => Γ
  | .Param x T :: ps =>
    bindCtx (wctxK dk Γ cg ω ps) x ((witVarK dk cg ω x T).map fun (y, k) => (.Variable y, k))

/-- `wctx`, where the parameters of the sorts of `dataWit`, and of those that `cg` gives an instance, are
witnessed as values of their datatypes. -/
def wctxD (S : LSig) (Γ : Id → Option (Expr × LK)) (cg : Wits) (ω : List (Id × Id))
    (ps : List Param) : Id → Option (Expr × LK) := wctxK (witInst S cg.dk) Γ cg ω ps

/-- The operands of a conjunction, or the expression itself. -/
def guardConjs : Expr → List Expr
  | .And gs => gs
  | g => [g]

/-- The checks of whether an expression of the query holds where a variable of the input, in a
context, has a value of a type. -/
abbrev TypGuards := (Id → Option (Expr × LK)) → Id → Ty → Expr → Bool

/-- Whether the guard `τ` of a quantifier over `ps` says that the parameters are of their types, as
`τok` checks it of each of its conjuncts, for one of the parameters. -/
def typedGuardsOk (τok : TypGuards) (Γ : Id → Option (Expr × LK)) (ps : List Param) (τ : Expr) : Bool :=
  decide (param_ids ps).Nodup &&
    (guardConjs τ).all fun g => ps.any fun | .Param x T => τok Γ x T g

/-- The conjuncts of a conjunction. -/
def chainAnds : Expr → List Expr
  | .And gs => gs
  | _ => []

/-- What the predicates of the refinements `rs` are lowered to, given the guard `g` of the
quantifier: `g` itself for one refinement, and the conjuncts of `g` otherwise. -/
def chainGuards {α : Type} (rs : List α) (g : Expr) : List Expr :=
  if rs.length = 1 then [g] else chainAnds g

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
the call of `g` at what they are lowered to, or the application of a variable of function values,
or a call of an uninterpreted function without type arguments, at held arguments, and `g'` is the
call of the function `g` of `apps` that applies its code: the semantics gives the call its value,
which the query reads from the graph of `g`, without the evaluator of the proofs. -/
def gfPredCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (p g' : Expr) : Bool :=
  match p, g' with
  | .FunctionInvocation f _ as, .FunctionInvocation g _ as' =>
    match S.gfuns f with
    | some (g0, ks, kr) => g0 == g && kr.primLike && ks.all LK.primLike && truthOk S (.Tuple as) &&
        lowersCheck S 1000 Γ (.Tuple as) (.Tuple as') (.tuple ks)
    | none => false
  | .Application (.Variable x) as, .FunctionInvocation g _ (f' :: as') =>
    match S.apps g with
    | some (ks, kr) => kr.primLike && truthOk S (.Tuple as) &&
        lowersCheck S 1000 Γ (.Variable x) f' (.code g) &&
        lowersCheck S 1000 Γ (.Tuple as) (.Tuple as') (.tuple ks)
    | none => false
  | .UninterpretedCall u [] as, .FunctionInvocation g _ (.FunctionInvocation c _ [] :: as') =>
    match S.unints u, S.apps g with
    | some (c0, g0), some (ks, kr) => c0 == c && g0 == g && kr.primLike && truthOk S (.Tuple as) &&
        lowersCheck S 1000 Γ (.Tuple as) (.Tuple as') (.tuple ks)
    | _, _ => false
  | _, _ => false

/-- The assumptions at the top of `e`, which hold where it has a value. -/
def topAssumes : Expr → List Expr
  | .Assume p b => p :: topAssumes b
  | _ => []

/-- The assumptions that hold where `e`, whose variables `Γ` lowers, has a value, with the lowering
of their variables: those at its top, and, where it is a call of a function without type
parameters, those at the top of the body of the function. -/
def heldAssumes (S : LSig) (Γ : Id → Option (Expr × LK)) (e : Expr) :
    List ((Id → Option (Expr × LK)) × Expr) :=
  (topAssumes e).map (Γ, ·) ++ match e with
    | .FunctionInvocation f [] es => match S.inl f with
      | some (ps, b) => (topAssumes b).map (inlineCtx Γ ps es, ·)
      | none => []
    | _ => []

/-- `splitCheck` for a parameter of any type that a variable of the query may witness: each conjunct is
lowered to the one at its position, or to the conclusion of one from the typing of the witness
(`typedGuardsOk`). -/
def splitWits (S : LSig) (τok : TypGuards) (cg : Wits) (Γ : Id → Option (Expr × LK)) (x : Id) (T : Ty) :
    List Id → List Expr → List Expr → Bool
  | [], [], [] => true
  | k :: ks, c :: cs, b :: bs =>
    let Γk := wctx Γ cg [(x, k)] [.Param x T]
    (lowersCheck S 1000 Γk c b .prim || match b with
      | .Implies τ b' => typedGuardsOk τok Γk [.Param x T] τ && lowersCheck S 1000 Γk c b' .prim
      | _ => false) && splitWits S τok cg Γ x T ks cs bs
  | _, _, _ => false

/-- Whether `e`, where it is false, is lowered to `b'`, which is then false, where the
parameters of its quantifiers are the variables of the query that witness them. An implication
from `true` is false where its conclusion is, and one from the typing of a variable of the query
that witnesses a parameter of a sort, of the program `Pi` of the input, where its conclusion is
(`typIn`), or from the typings of the parameters (`typedGuardsOk`). A disjunction of what `e` is
lowered to and of where its assumptions or its applications fail is false too, as they hold where `e`
has a value and these have values where what it is lowered to has one (`noFail`). -/
def falseCheck (S : LSig) (Pi : Program) (τok : TypGuards) (cg : Wits) (ω : List (Id × Id)) :
    Nat → (Id → Option (Expr × LK)) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, b' => lowersCheck S 1000 Γ e b' .prim ||
    (match e with
    | .Forall ps body => falseCheck S Pi τok cg ω n (wctx Γ cg ω ps) body b'
    | .Not (.Not e) => falseCheck S Pi τok cg ω n Γ e b'
    | _ => false) ||
    (match e, b' with
    | .Forall [.Param x (.RefinementType y U p)] body, .Implies τ b'' =>
      match witVar cg ω x (.RefinementType y U p) with
      | some (k, _) => lowersCheck S 1000 (wctx Γ cg [(y, k)] [.Param y U]) p τ .prim &&
          truthOk S p &&
          falseCheck S Pi τok cg ω n (wctx Γ cg ω [.Param x (.RefinementType y U p)]) body b''
      | none => false
    | .Forall [.Param x (.SigmaType [.Param a A] U)] body, .Implies τ b'' =>
      match witVar cg ω x (.SigmaType [.Param a A] U) with
      | some (k, .tuple [ka, kb]) => (witKindT (.SigmaType [.Param a A] U)).isSome &&
          sigGuardOk S Γ k ka kb a A U τ &&
          falseCheck S Pi τok cg ω n (wctx Γ cg ω [.Param x (.SigmaType [.Param a A] U)]) body b''
      | _ => false
    | .Forall [.Param x T] body, .And bs =>
      match stripNN 1000 body with
      | .And cs => (moreKind (baseTy T)).isSome && splitCheck S Γ x T (lookAll x ω) cs bs ||
        [cs, guardFails [] cs].any fun cs => splitWits S τok cg Γ x T (lookAll x ω) cs bs
      | _ => false
    | _, _ => false) ||
    (match b' with
    | .Implies (.BooleanLiteral true) b'' => falseCheck S Pi τok cg ω n Γ e b''
    | .Or (b'' :: ms) => falseCheck S Pi τok cg ω n Γ e b'' &&
        noFail (fun q => (heldAssumes S Γ e).any fun (Γ', p) => lowersCheck S 1000 Γ' p q .prim)
          S.nf b'' 1000 [] (.Or ms)
    | _ => false) ||
    (match e, b' with
    | .Forall [.Param x (.ADTType s tps)] body, .Implies τ b'' =>
      (match typIn (S.ctors · (erase_all tps)) (S.fields (S.instOf s (erase_all tps)))
          (Inox.Simplified.ctorsOf Pi) (progBoolSorts Pi) x s tps 100 τ with
        | some τi => quotFreeSort S (Inox.Simplified.ctorsOf Pi) s &&
          (lowersCheck S 1000 (wctx Γ cg ω [.Param x (.ADTType s tps)]) τi τ .prim ||
          (dataWit S s tps && lowersCheck S 1000 (dataCtx Γ ω x (S.instOf s (erase_all tps))) τi τ .prim))
        | none => false) &&
      (falseCheck S Pi τok cg ω n (wctx Γ cg ω [.Param x (.ADTType s tps)]) body b'' ||
        dataWit S s tps && falseCheck S Pi τok cg ω n (dataCtx Γ ω x (S.instOf s (erase_all tps))) body b'')
    | _, _ => false) ||
    -- a quantifier over a chain of refinements of a type of `keptTy`, whose guard is the conjunction
    -- of what their predicates, without the assumptions at their top, are lowered to, each maybe
    -- checked only where those before it hold, as Inox encodes them
    (match e, b' with
    | .Forall [.Param x T] body, .Implies τ b'' =>
      match witVar cg ω x T, refChainB T with
      | some (k, _), some (b, rs) => !rs.isEmpty && (chainGuards rs τ).length == rs.length &&
          chainAll (fun a g' => truthOk S a.2 &&
            lowersCheck S 1000 (wctx Γ {} [(a.1, k)] [.Param a.1 b]) (stripAssumes a.2) g'
              .prim ||
            gfPredCheck S (wctx Γ {} [(a.1, k)] [.Param a.1 b]) a.2 g')
            [] (rs.zip (chainGuards rs τ)) &&
          falseCheck S Pi τok cg ω n (wctx Γ cg ω [.Param x T]) body b''
      | _, _ => false
    | _, _ => false) ||
    (match e, b' with
    | .Forall [.Param x T] (.Not (.Not c)), .Implies _ _ =>
      piPairCheck S (wctx Γ cg ω [.Param x T]) x T c b'
    | _, _ => false) ||
    -- a quantifier whose guard is the typings of its parameters
    match e, b' with
    | .Forall ps body, .Implies τ b'' => [wctx Γ cg ω ps, wctxD S Γ cg ω ps].any fun Γ' =>
      typedGuardsOk τok Γ' ps τ && falseCheck S Pi τok cg ω n Γ' body b''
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
      ∃ m, ftinstance Gs O P m env ps vs body = .Ok false) :
    O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) (witness Gs O P env ps body) ps = true ∧
      ∃ N : Int, 0 ≤ N ∧
        ftinstance Gs O P N env ps (witness Gs O P env ps body) body = .Ok false := by
  have h' : ∃ n : Nat, ∃ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
      ftinstance Gs O P n env ps vs body = .Ok false := by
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

theorem named_sub (cg : Wits) (ω : List (Id × Id)) : ∀ (ps : List Param) (vs : List Value),
    List.Sublist ((named cg ω ps vs).map Prod.fst) ((keysOf cg ω ps).map Prod.fst)
  | [], _ => by simp [named]
  | .Param _ _ :: ps, [] => by simp [named]
  | .Param x T :: ps, v :: vs => by
    simp only [named, keysOf, List.map_append]
    refine List.Sublist.append ?_ (named_sub cg ω ps vs)
    cases witVar cg ω x T <;> simp

/-- The values of the witnesses of parameters of the types of `keptTy`, or of tuples of these. -/
def WitV : Value → Ty → Prop
  | .TupleV vs, .TupleType Ts => List.Forall₂ WitV0 vs Ts
  | v, T => WitV0 v T
where
  /-- `WitV` of a component. -/
  WitV0 (v : Value) (T : Ty) : Prop := keptTy T = true ∧ prim_has_type v T = true

/-- The values of the types of `keptTy` are those of `WitV0`. -/
theorem witV_kept {v : Value} {T : Ty} (h : keptTy T = true) : WitV v T ↔ WitV.WitV0 v T := by
  cases T <;> simp [keptTy] at h <;> cases v <;> rfl

theorem witV0_prim {v : Value} {T : Ty} (h : WitV.WitV0 v T) : IsPrim v = true := by
  obtain ⟨hk, h⟩ := h
  cases T <;> simp [keptTy] at hk <;> cases v <;> simp_all [prim_has_type, IsPrim]

theorem witV_tuple {v : Value} {Ts : List Ty} (h : WitV v (.TupleType Ts)) :
    ∃ vs, v = .TupleV vs ∧ List.Forall₂ WitV.WitV0 vs Ts := by
  cases v <;> first | exact ⟨_, rfl, h⟩ | exact absurd h (by simp [WitV, WitV.WitV0, keptTy])

theorem witV0_det {O : Oracle} {Q : Program} {E : Env} {v : Value} {T : Ty}
    (h : WitV.WitV0 v T) : O.Det (.has_type Q E v T) true :=
  Oracle.Det.leaf fun qa _ => (rhs_kept qa h.1).trans h.2

theorem witV0_of_has {O : Oracle} (hO : O.Sound) {Q : Program} {E : Env} {v : Value} {T : Ty}
    (hk : keptTy T = true) (h : O.has_type Q E v T = true) : WitV.WitV0 v T := by
  refine ⟨hk, ?_⟩
  cases hp : prim_has_type v T with
  | true => rfl
  | false =>
    have := hO.det (Oracle.Det.leaf (O := O) (q := .has_type Q E v T) (β := false)
      fun qa _ => (rhs_kept qa hk).trans hp)
    exact this.symm.trans h

/-- A value of a type of `witKind` is of its kind, and is lowered to itself. -/
theorem witV0_kind {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {K : CMap} {C : Codes} {U : Ty} {k : LK} (hk : witKind U = some k) {v : Value}
    (h : WitV.WitV0 v U) : Has T Cd k v ∧ VK K C k v v CT ∧ k.plain = true := by
  obtain rfl := (witKind_spec hk).2
  have hk := (has_primOf (K := T) (Cd := Cd) ⟨h.1, rfl⟩ (primOf_iff.mpr h)).1
  exact ⟨hk, vk_self (primK_sub _) hk, primK_plain _⟩

/-- The types of function values that `witFnKind` gives a kind. -/
def FnShape (T : Ty) : Prop := (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W

/-- What `totalFnTy` gives of a type of function values without refinements. -/
theorem totalFnTy_shape {T : Ty} (hT : FnShape T) (h : totalFnTy T = true) :
    (∃ As W, T = .FunctionType As W ∧ erase_all As = As) ∨
      ∃ qs W, T = .PiType qs W ∧ detTys (param_types qs) = true := by
  rcases hT with ⟨As, W, rfl⟩ | ⟨qs, W, rfl⟩ <;> exact totalFnTy_spec h

/-- The values of the witnesses: of the integers or the Booleans, of a sort of closed type
arguments, in some environment, of a type of function values, in an environment without
variables of types, of sets or maps of primitive values, or of a type of elements that `ek` gives a
kind, in an environment without variables of types; where `ty0` holds, or `ek` gives the sort a kind, that of the sort has no variables of types either. -/
def AWitV (O : Oracle) (Q : Program) (ek : Ty → Option LK) (v : Value) (T : Ty)
    (ty0 : Prop := False) : Prop :=
  WitV v T ∨ (∃ s tps E, T = .ADTType s tps ∧
      (closedTys tps = true ∨ unboundTys tps = true ∧ env_types E = []) ∧ O.has_type Q E v T = true ∧
      (ty0 ∨ (ek T).isSome = true → env_types E = [])) ∨
    (FnShape T ∧ ∃ vars, O.has_type Q (.Env [] vars) v T = true) ∨ (∃ k, CollV v T k) ∨
    (ek T).isSome = true ∧ ∃ vars, O.has_type Q (.Env [] vars) v T = true

/-- A witness of a datatype of `AWitV` is of its type in its environment: its type arguments are
closed, or of `unboundTy` and the environment has no types. -/
theorem adtRes {O : Oracle} (hO : O.Sound) {E : Env} {s : Id} {tps : List Ty}
    (h : closedTys tps = true ∨ unboundTys tps = true ∧ env_types E = []) :
    O.resolve (env_types E) (.ADTType s tps) = .ADTType s tps := by
  rcases h with hcl | ⟨hu, hE⟩
  · exact Inox.Lowered.resolve_closed hO _ (t := .ADTType s tps) (by simpa [closedTy] using hcl)
  · rw [hE]; exact Inox.Lowered.resolve_unbound_nil hO (t := .ADTType s tps) (by simpa [unboundTy] using hu)

theorem AWitV.toFalse {O : Oracle} {Q : Program} {ek : Ty → Option LK} {v : Value} {T : Ty} {ty0 : Prop}
    (h : AWitV O Q ek v T ty0) : AWitV O Q ek v T :=
  h.imp id (.imp (fun ⟨s, tps, E, h1, h2, h3, h4⟩ => ⟨s, tps, E, h1, h2, h3, fun h => h4 (h.imp_left False.elim)⟩) id)

/-- A type that `witFnKind` gives a kind is one of function values, which `witTy` leaves, and the
kind is the code of a closure that the function of `cg` of the type applies. -/
@[simp] theorem witFnKind_nil (U : Ty) : witFnKind {} U = none := by
  cases U <;> rfl

theorem witFnKind_shape {cg : Wits} {U : Ty} {k : LK} (h : witFnKind cg U = some k) :
    FnShape U ∧ witTy U = U ∧ ∃ g, k = .code g ∧ witGraph cg.fns U = some g := by
  cases U <;> simp only [witFnKind, reduceCtorEq] at h
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨.inl ⟨_, _, rfl⟩, rfl, g, rfl, hg⟩
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨.inr ⟨_, _, rfl⟩, rfl, g, rfl, hg⟩

theorem ewitKind_awit {ek : Ty → Option LK} {O : Oracle} (hO : O.Sound) {Q : Program} {E : Env} {T : Ty} {k : LK}
    {v : Value} (hk : ewitKind T = some k) (ht : O.has_type Q E v T = true) {ty0 : Prop}
    (h0 : ty0 ∨ (ek T).isSome = true → env_types E = []) : AWitV O Q ek v T ty0 := by
  unfold ewitKind at hk
  split at hk
  · split at hk
    · exact .inr (.inl ⟨_, _, E, rfl, .inl ‹_›, ht, h0⟩)
    · cases hk
  · have hk := (witKind_spec hk).1
    exact .inl ((witV_kept hk).mpr (witV0_of_has hO hk ht))

/-- What a witness is lowered to at the kind of any values, it is lowered to at its own. -/
theorem ewitKind_has {O : Oracle} (hO : O.Sound) {Q : Program} {E : Env} {T : Ty} {k : LK}
    {v : Value} {Kt : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    (hk : ewitKind T = some k) (ht : O.has_type Q E v T = true) :
    Has Kt Cd k v ∧ ∀ {K : CMap} {C : Codes} {CT : DCodes} {v' : Value},
      VK K C .any v v' CT → VK K C k v v' CT := by
  unfold ewitKind at hk
  split at hk
  · split at hk
    · cases hk; exact ⟨.any v, id⟩
    · cases hk
  · have hw := witV0_of_has hO (witKind_spec hk).1 ht
    refine ⟨(witV0_kind (K := { name := fun _ _ => none, kinds := fun _ _ => none }) (C := { code := fun _ => none })
      (CT := DCodes.all) hk hw).1, fun h => ?_⟩
    rw [any_prim h (witV0_prim hw)]
    exact (witV0_kind (T := Kt) (Cd := Cd) hk hw).2.1

theorem anys_witV0 {K : CMap} {C : Codes} {CT : DCodes} {vs vs' : List Value} {Ts : List Ty}
    (hw : List.Forall₂ WitV.WitV0 vs Ts) (hs : AnyRs K C (fun k v v' => VK K C k v v' CT) vs vs') :
    vs' = vs := by
  induction hw generalizing vs' with
  | nil => cases hs; rfl
  | cons hv _ ih =>
    cases hs with
    | cons h1 h2 => rw [any_prim (vk_any.mpr h1) (witV0_prim hv), ih h2]

/-- A witness of `WitV` is lowered only to itself. -/
theorem any_witV {K : CMap} {C : Codes} {CT : DCodes} {v v' : Value} {T : Ty} (hw : WitV v T)
    (h : VK K C .any v v' CT) : v' = v := by
  unfold WitV at hw
  split at hw
  · cases vk_any.mp h with
    | prim hp => rfl
    | tuple hs => rw [anys_witV0 hw hs]
    | @kind k _ _ hk h => cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk <;> first
        | cases vk_data.mp h
        | exact (h : False).elim
  · exact any_prim h (witV0_prim hw)

/-- A value that Inox gives a type of `witKind` is of its kind, and is lowered to itself. -/
theorem wit0_spec {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound)
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap}
    {C : Codes} {U : Ty} {k : LK} (hk : witKind U = some k) {v : Value}
    (ht : O.has_type Q E v U = true) :
    WitV.WitV0 v U ∧ Has T Cd k v ∧ VK K C k v v CT ∧ IsPrim v = true ∧ k.plain = true := by
  have hw := witV0_of_has hO (witKind_spec hk).1 ht
  obtain ⟨h1, h2, h3⟩ := witV0_kind hk hw
  exact ⟨hw, h1, h2, witV0_prim hw, h3⟩

/-- `wit0_spec` of the components of a tuple. -/
theorem wits0_spec {O : Oracle} {Q : Program} (hO : O.Sound) (hTW : O.Answered)
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap}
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
theorem witT_spec {ek : Ty → Option LK} {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) (hTW : O.Answered)
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap}
    {C : Codes} (hcl : Cd.DistColl O Q) {U : Ty} {k : LK} (hk : witKindT U = some k) {v : Value}
    (ht : O.has_type Q E v U = true) {ty0 : Prop} (h0 : ty0 ∨ (ek U).isSome = true → env_types E = []) :
    AWitV O Q ek v (witTy U) ty0 ∧ Has T Cd k v ∧ ∀ {v'}, VK K C .any v v' CT →
      (∀ T k, CollV v T k → VK K C k v v' CT) → VK K C k v v' CT := by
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
    exact ⟨.inl hw, a2, fun hr _ => by rw [any_witV hw hr]; exact a3⟩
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
      exact ⟨.inl hw, a2, fun hr _ => by rw [any_witV hw hr]; exact a3⟩
    | [], ht => simp at ht
    | [_], ht => simp (disch := twf) [(hTW.so hO).sigma_has_type] at ht
    | _ :: _ :: _ :: _, ht => simp (disch := twf) [(hTW.so hO).sigma_has_type] at ht
  · next A =>
    obtain ⟨⟨U', k'⟩, hU, rfl⟩ := Option.map_eq_some_iff.mp hk
    have hv := collWit_v hO hTW hU ht
    have hU' : U' = witTy (.SetType A) := by
      simp only [collWit] at hU
      obtain ⟨p, -, he⟩ := Option.map_eq_some_iff.mp hU
      cases he; rfl
    subst hU'
    exact ⟨.inr (.inr (.inr (.inl ⟨_, hv⟩))), collV_has hO hcl hv, fun _ hc => hc _ _ hv⟩
  · next A B =>
    obtain ⟨⟨U', k'⟩, hU, rfl⟩ := Option.map_eq_some_iff.mp hk
    have hv := collWit_v hO hTW hU ht
    have hU' : U' = witTy (.MapType A B) := by
      simp only [collWit] at hU
      split at hU <;> cases hU
      rfl
    subst hU'
    exact ⟨.inr (.inr (.inr (.inl ⟨_, hv⟩))), collV_has hO hcl hv, fun _ hc => hc _ _ hv⟩
  · have hw : witTy U = U := by unfold witTy; split <;> simp_all
    obtain ⟨h1, h2⟩ := ewitKind_has (Kt := T) (Cd := Cd) hO hk ht
    exact ⟨by rw [hw]; exact ewitKind_awit hO hk ht h0, h1,
      fun hr _ => h2 hr⟩

theorem awit_witV {ek : Ty → Option LK} (hek : ∀ U, (witKindT U).isSome = true →
      (∀ s tps, U ≠ .ADTType s tps) → ek U = none)
    {O : Oracle} {Q : Program} {v : Value} {T : Ty} (h : AWitV O Q ek v T)
    (hT : keptTy T = true) : WitV v T := by
  rcases h with h | ⟨s, tps, E, rfl, _⟩ | ⟨hs, -⟩ | ⟨k, hk⟩ | ⟨hk, -⟩
  · exact h
  · simp [keptTy] at hT
  · rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [keptTy] at hT
  · cases T <;> simp [keptTy] at hT <;> cases v <;> simp [CollV] at hk
  · obtain ⟨k, hk'⟩ := witKind_kept hT
    rw [hek T (by rw [witKindT_of hk']; rfl) (by rintro _ _ rfl; simp [keptTy] at hT)] at hk
    cases hk

/-- The witness `y` is of no type that `cg` gives a kind of elements. -/
def NoEk (CT : DCodes) (cg : Wits) (y : Id) : Prop :=
  ∀ T, CT.wk.lookup y = some T → cg.ek T = none

/-- The variable `p.1` of the query is of a value that the value `p.2` of the input is lowered
to: a value of a type of elements at the kind that `cg` gives the type, and otherwise a function
value at the kind of the dispatcher of the function type of the variable, a construction at that of
its datatype, where `dk` holds of it, and a set or a map of primitive values at its kind. -/
def WitL (K : CMap) (C : Codes) (env' : Env) (p : Id × Value)
    (cg : Wits := {}) (_ω : List (Id × Id) := []) (CT : DCodes := DCodes.all)
    (dk : Id → List Ty → Option Id := fun _ _ => none) : Prop :=
  ∃ v', lookup_var (env_vars env') p.1 = .Ok v' ∧
    (∀ T k, CT.wk.lookup p.1 = some T → cg.ek T = some k → VK K C k p.2 v' CT) ∧
    (IsPrim p.2 = true ∨
      ∀ s tps i, CT.wk.lookup p.1 = some (.ADTType s tps) → dk s tps = some i →
        closedTys tps = true → VK K C (.data i) p.2 v' CT) ∧
    (NoEk CT cg p.1 → VK K C .any p.2 v' CT ∧ (IsPrim p.2 = true ∨
      (∀ T g, CT.wk.lookup p.1 = some T → witFnKind cg T = some (.code g) →
        VK K C (.code g) p.2 v' CT) ∧
      ∀ T k, CollV p.2 T k → VK K C k p.2 v' CT))

theorem noEk_nil {CT : DCodes} {y : Id} : NoEk CT {} y := fun _ _ => rfl

theorem NoEk.of {CT : DCodes} {cg : Wits} {y : Id} {T : Ty} (hT : CT.wk.lookup y = some T)
    (h : cg.ek T = none) : NoEk CT cg y := fun U hU => by
  rw [hT] at hU; cases hU; exact h

/-- What `WitL` says of a witness that is of no type of elements. -/
theorem WitL.old {K : CMap} {C : Codes} {env' : Env} {p : Id × Value} {cg : Wits}
    {ω : List (Id × Id)} {CT : DCodes} {dk : Id → List Ty → Option Id} (h : WitL K C env' p cg ω CT dk)
    (hn : NoEk CT cg p.1) : ∃ v', lookup_var (env_vars env') p.1 = .Ok v' ∧
      VK K C .any p.2 v' CT ∧ (IsPrim p.2 = true ∨
        (∀ T g, CT.wk.lookup p.1 = some T → witFnKind cg T = some (.code g) →
          VK K C (.code g) p.2 v' CT) ∧
        (∀ s tps i, CT.wk.lookup p.1 = some (.ADTType s tps) → dk s tps = some i →
          closedTys tps = true → VK K C (.data i) p.2 v' CT) ∧
        ∀ T k, CollV p.2 T k → VK K C k p.2 v' CT) :=
  let ⟨v', hl, _, hd, h⟩ := h
  ⟨v', hl, (h hn).1, (h hn).2.elim .inl fun h => hd.imp id fun hd => ⟨h.1, hd, h.2⟩⟩

/-- The types of the witnesses that `CT.wk` gives: those of function values, which the values
of datatypes may hold. -/
def CodedShape (T : Ty) : Prop := FnShape T ∨ ∃ s tps, T = .ADTType s tps

/-- The witness keys `ks` of the types of `CodedShape`, and of those that `cg` gives a kind of
elements, are those of `CT.wk`, and the others are of no type of elements there. -/
def KeysIn (CT : DCodes) (cg : Wits) (ks : List (Id × Ty)) : Prop :=
  ∀ k ∈ ks, (CodedShape k.2 ∨ (cg.ek k.2).isSome = true → CT.wk.lookup k.1 = some k.2) ∧
    (cg.ek k.2 = none → NoEk CT cg k.1)

theorem KeysIn.mono {CT : DCodes} {cg : Wits} {ks ks' : List (Id × Ty)} (h : KeysIn CT cg ks)
    (hs : ∀ k ∈ ks', k ∈ ks) : KeysIn CT cg ks' :=
  fun k hk => h k (hs k hk)

theorem witL_of_eq {K : CMap} {C : Codes} {env' : Env} {p : Id × Value}
    (h : lookup_var (env_vars env') p.1 = .Ok p.2) (hp : IsPrim p.2 = true)
    (hn : NoEk CT cg p.1) : WitL K C env' p cg ω CT dk :=
  ⟨p.2, h, fun T k hT hk => (by rw [hn T hT] at hk; cases hk), .inl hp,
    fun _ => ⟨vk_any.mpr (.prim hp), .inl hp⟩⟩

/-- A witness of a sort of `dk` is lowered to a value of the kind of the sort. -/
theorem witL_data {K : CMap} {C : Codes} {env' : Env} {y : Id} {v : Value}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {cg : Wits}
    {ω : List (Id × Id)} {CT : DCodes} {dk : Id → List Ty → Option Id} {s i : Id} {tps : List Ty}
    (h : WitL K C env' (y, v) cg ω CT dk) (hk : CT.wk.lookup y = some (.ADTType s tps))
    (hd : dk s tps = some i) (hcl : closedTys tps = true) (hh : Has T Cd (.data i) v) :
    ∃ v', lookup_var (env_vars env') y = .Ok v' ∧ VK K C (.data i) v v' CT := by
  obtain ⟨v', hl, -, hp | h, -⟩ := h
  · cases hh; simp [IsPrim] at hp
  · exact ⟨v', hl, h _ _ _ hk hd hcl⟩

/-- The values of the types of function values are none of the primitive ones. -/
theorem fnShape_np {O : Oracle} {Q : Program} (hO : O.Sound) (hTW : O.TypingWF Q) {T : Ty}
    (hT : FnShape T) (E : Env) {v : Value} (ht : O.has_type Q E v T = true) : ¬ IsPrim v = true := by
  rcases hT with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (rw [(hTW.so hO).has_type] at ht <;> try twf) <;>
    cases v <;> simp_all [IsPrim]

/-- A witness of the integers, the Booleans or tuples of these is lowered to itself. -/
theorem witV_vr {K : CMap} {C : Codes} {v : Value} {T : Ty} (hw : WitV v T) :
    VR K C v v := by
  unfold WitV at hw
  split at hw
  · refine .tuple ?_
    induction hw with
    | nil => exact .nil
    | cons hv _ ih => exact .cons (.prim (witV0_prim hv)) ih
  · exact .prim (witV0_prim hw)

theorem witV_not_collV {v : Value} {T U : Ty} {k : LK} (h : WitV v T) : ¬CollV v U k := fun hc => by
  rcases collV_cases hc with ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, rfl, -⟩ <;>
    (unfold WitV at h; split at h <;>
      first | contradiction | exact absurd (witV0_prim h) (by simp [IsPrim]))

theorem witL_of_witV {K : CMap} {C : Codes} {env' : Env} {p : Id × Value} {T : Ty}
    (h : lookup_var (env_vars env') p.1 = .Ok p.2) (hp : WitV p.2 T) :
    WitL K C env' p {} ω CT :=
  ⟨p.2, h, fun _ _ _ hk => (by cases hk), .inr fun _ _ _ _ hd _ => (by simp at hd),
    fun _ => ⟨vk_any_of_vr (witV_vr hp), .inr ⟨fun _ _ _ hk => by simp at hk,
      fun _ _ hc => absurd hc (witV_not_collV hp)⟩⟩⟩

/-- A value of a type of `moreKind` is an integer, a Boolean or a tuple of these. -/
theorem moreKind_witV {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.Answered) {E : Env}
    {T : Ty} {k : LK} {v : Value} (hk : moreKind (baseTy T) = some k)
    (ht : O.has_type Q E v T = true) : WitV v (witTy (baseTy T)) := by
  have hA := (witT_spec (ek := fun _ => none) (T := fun _ _ => none) (Cd := { code := fun _ _ => True })
    (K := { name := fun _ _ => none, kinds := fun _ _ => none })
    (C := { code := fun _ => none }) (CT := DCodes.all) hO hTW (fun _ _ => trivial) (moreKind_of hk) (has_type_base hO hTW _ ht)
    (ty0 := False) (by simp)).1
  rcases hA with hA | ⟨_, _, _, h, -⟩ | ⟨⟨_, _, h⟩ | ⟨_, _, h⟩, -⟩ | ⟨_, h⟩ | ⟨h, -⟩
  · exact hA
  rotate_right
  · cases h
  rotate_right
  · exfalso
    rcases collV_cases h with ⟨_, _, _, _, -, h, -⟩ | ⟨_, _, _, _, _, _, _, _, -, h, -⟩ <;>
    · revert hk h
      generalize baseTy T = U
      intro hk h
      unfold witTy at h
      split at h <;> cases h <;> simp [moreKind] at hk
  all_goals
    exfalso
    revert hk h
    generalize baseTy T = U
    intro hk h
    unfold witTy at h
    split at h <;> cases h
    simp [moreKind, witKindT, ewitKind, witKind, keptTy] at hk

theorem named_ty {O : Oracle} {Q : Program} (hO : O.Sound) (hTW : O.TypingWF Q) (cg : Wits) (ω : List (Id × Id))
    {ty0 : Prop} :
    ∀ {ps : List Param} {vs : List Value} {E : Env}, cg = {} ∨ env_types E = [] →
      (ty0 → env_types E = []) → O.params_have_types Q E vs ps = true →
      ∀ p ∈ named cg ω ps vs, ∃ T, (p.1, T) ∈ keysOf cg ω ps ∧ AWitV O Q cg.ek p.2 T ty0
  | [], _, _, _, _, _, _, hp => by simp [named] at hp
  | .Param _ _ :: _, [], _, _, _, _, _, hp => by simp [named] at hp
  | .Param x T :: ps, v :: vs, E, hE, h0, h, p, hp => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    simp only [named, List.mem_append] at hp
    rcases hp with hp | hp
    · cases hv : witVar cg ω x T with
      | none => simp [hv] at hp
      | some q =>
        obtain ⟨y, k⟩ := q
        simp only [hv, Option.map_some, Option.toList_some, List.mem_singleton] at hp
        subst hp
        refine ⟨witKeyTy (baseTy T), by simp [keysOf, hv], ?_⟩
        rcases (witVar_cases hv).2 with ⟨hk, hek⟩ | ⟨hn, hk | ⟨-, hk | ⟨-, hk, hfa, -⟩⟩⟩
        · simp only [witKeyTy, hk, Option.isSome_some, ite_true]
          exact (witT_spec (T := fun _ _ => none) (Cd := { code := fun _ _ => True })
            (K := { name := fun _ _ => none, kinds := fun _ _ => none }) (C := { code := fun _ => none }) (CT := DCodes.all) hO hTW (fun _ _ => trivial) hk
            (has_type_base hO hTW _ h.1) (by simpa [hek] using h0)).1
        all_goals
          rw [witKeyTy_W hn]
          rcases hE with hE | hE
          · subst hE; simp at hk
          obtain ⟨tys, vars⟩ := E
          simp only [env_types] at hE
          subst hE
        · exact .inr (.inr (.inl ⟨(witFnKind_shape hk).1, vars, has_type_base hO hTW _ h.1⟩))
        · exact .inr (.inr (.inr (.inr ⟨by simp [hk], vars, has_type_base hO hTW _ h.1⟩)))
        · have ht := has_type_base hO hTW _ h.1
          revert hfa ht
          cases baseTy T <;> simp only [freeAdt, Bool.false_eq_true, false_implies]
          intro hu ht
          exact .inr (.inl ⟨_, _, _, rfl, .inr ⟨hu, rfl⟩, ht, fun _ => rfl⟩)
    · obtain ⟨U, hU, hw⟩ := named_ty hO hTW cg ω (hE.imp id fun hE => by cases E; simpa [env_bind, env_types] using hE)
        (fun ht => by have := h0 ht; cases E; simpa [env_bind, env_types] using this) h.2 p hp
      exact ⟨U, by simp [keysOf, hU], hw⟩

/-- The variables that witness the parameters `ps` of function types, of the datatypes that `dk`
holds of, and of the types that `cg` gives a kind of elements, are of these types in `CT.wk`, and
the others are of no type of elements there. -/
def FnKeys (CT : DCodes) (cg : Wits) (ω : List (Id × Id)) (ps : List Param)
    (dk : Id → List Ty → Option Id := fun _ _ => none) : Prop :=
  ∀ x U y k, .Param x U ∈ ps → witVar cg ω x U = some (y, k) →
    ((((∃ g, witFnKind cg (baseTy U) = some (.code g)) ∨
        ∃ s tps, baseTy U = .ADTType s tps ∧ (dk s tps).isSome = true) ∨
      (cg.ek (baseTy U)).isSome = true) → CT.wk.lookup y = some (baseTy U)) ∧
    (cg.ek (baseTy U) = none → NoEk CT cg y)

theorem fnKeys_nil {CT : DCodes} {ω : List (Id × Id)} {ps : List Param} : FnKeys CT {} ω ps :=
  fun _ _ _ _ _ _ => ⟨fun hk => (by
    rcases hk with (⟨g, h⟩ | ⟨_, _, -, hk⟩) | hk
    · simp at h
    · cases hk
    · cases hk), fun _ => noEk_nil⟩

theorem keysOf_mem {cg : Wits} {ω : List (Id × Id)} {x : Id} {U : Ty} {k : Id × Ty} :
    ∀ {ps : List Param}, .Param x U ∈ ps → k ∈ keysOf cg ω [.Param x U] → k ∈ keysOf cg ω ps
  | [], hx, _ => by cases hx
  | .Param z V :: ps, hx, hk => by
    rcases List.mem_cons.mp hx with hx | hx
    · cases hx
      simp only [keysOf, List.mem_append] at hk ⊢
      exact .inl (by simpa using hk)
    · simp only [keysOf, List.mem_append]; exact .inr (keysOf_mem hx hk)

theorem fnKeys_of {CT : DCodes} {cg : Wits} {ω : List (Id × Id)} {ps : List Param}
    {dk : Id → List Ty → Option Id} (h : KeysIn CT cg (keysOf cg ω ps)) : FnKeys CT cg ω ps dk := by
  intro x U y k hx hw
  have hm := keysOf_mem (cg := cg) (ω := ω) (k := (y, witKeyTy (baseTy U))) hx (by simp [keysOf, hw])
  refine ⟨fun hk => ?_, fun hn => (h _ hm).2 ?_⟩
  · obtain ⟨hS, hwt⟩ : (CodedShape (baseTy U) ∨ (cg.ek (baseTy U)).isSome = true) ∧
        witKeyTy (baseTy U) = baseTy U := by
      rcases hk with (⟨g, hg⟩ | ⟨s, tps, hU, -⟩) | hk
      · obtain ⟨hS, hwt, -⟩ := witFnKind_shape hg
        exact ⟨.inl (.inl hS), by unfold witKeyTy; split <;> simp [hwt]⟩
      · rw [hU]; exact ⟨.inl (.inr ⟨_, _, rfl⟩), by unfold witKeyTy; split <;> rfl⟩
      · refine ⟨.inr hk, ?_⟩
        unfold witKeyTy
        split
        · next hw =>
          by_cases hA : ∃ s tps, baseTy U = .ADTType s tps
          · obtain ⟨s, tps, hA⟩ := hA; rw [hA]; rfl
          · rw [(cg.ek_wit _ hw fun s tps h => hA ⟨s, tps, h⟩).1] at hk; cases hk
        · rfl
    have := (h _ hm).1 (by simpa only [hwt] using hS)
    rwa [hwt] at this
  · unfold witKeyTy
    split
    · next hw =>
      by_cases hA : ∃ s tps, baseTy U = .ADTType s tps
      · obtain ⟨s, tps, hA⟩ := hA; rw [hA] at hn ⊢; exact hn
      · exact (cg.ek_wit _ hw fun s tps h => hA ⟨s, tps, h⟩).2
    · exact hn

/-- The witness `k` of `x` witnesses a variable `y` of a type of the same base. -/
theorem fnKeys_at {CT : DCodes} {cg : Wits} {ω : List (Id × Id)} {x y k : Id} {T U : Ty} {kd : LK}
    (hw : witVar cg ω x T = some (k, kd)) (hb : baseTy U = baseTy T)
    (h : FnKeys CT cg ω [.Param x T]) : FnKeys CT cg [(y, k)] [.Param y U] := by
  intro x' U' y' k' hx hw'
  obtain ⟨rfl, rfl⟩ : x' = y ∧ U' = U := by simpa using hx
  obtain rfl : k = y' := by simpa [List.lookup] using (witVar_cases hw').1
  rw [hb]
  exact h _ _ _ _ List.mem_cons_self hw

/-- The base of a chain of refinements is that of its type. -/
theorem refChainB_base : ∀ {T b : Ty} {rs : List (Id × Expr)}, refChainB T = some (b, rs) →
    baseTy T = b
  | T, b, rs, h => by
    cases T with
    | RefinementType y t p =>
      simp only [refChainB, Option.map_eq_some_iff] at h
      obtain ⟨⟨b', rs'⟩, h', he⟩ := h
      cases he
      exact (refChainB_base h' : baseTy t = b')
    | _ =>
      simp only [refChainB] at h
      split at h
      · cases h; rfl
      · cases h

/-- A witness of a type that `witKindT` gives a kind, and that is no datatype, is of no type of
elements. -/
theorem noEk_wit {CT : DCodes} {cg : Wits} {ω : List (Id × Id)} {x y : Id} {T : Ty} {k : LK}
    (hw : witVar cg ω x T = some (y, k)) (hk : (witKindT (baseTy T)).isSome = true)
    (hA : ∀ s tps, baseTy T ≠ .ADTType s tps)
    (h : FnKeys CT cg ω [.Param x T]) : NoEk CT cg y :=
  (h _ _ _ _ List.mem_cons_self hw).2 (cg.ek_wit _ hk hA).1

/-- The variable that witnesses the one parameter `y` is that of `y`, with the value of `y`. -/
theorem named_at {cg : Wits} {y k : Id} {U : Ty} {v : Value} {q : Id × Value}
    (h : q ∈ named cg [(y, k)] [.Param y U] [v]) : q = (k, v) := by
  simp only [named, List.append_nil] at h
  cases hw : witVar cg [(y, k)] y U with
  | none => simp [hw] at h
  | some p =>
    obtain ⟨y', kd⟩ := p
    obtain rfl : k = y' := by simpa [List.lookup] using (witVar_cases hw).1
    simpa [hw] using h

/-- A witness of no type of elements is one where no dispatcher reads it. -/
theorem witL_nil {K : CMap} {env' : Env} {p : Id × Value} {cg : Wits}
    {ω ω' : List (Id × Id)} {dk : Id → List Ty → Option Id} (h : WitL K C env' p cg ω CT dk)
    (hn : NoEk CT cg p.1) : WitL K C env' p {} ω' CT :=
  let ⟨v', h1, h2, h3⟩ := h.old hn
  ⟨v', h1, fun _ _ _ hk => (by cases hk), .inr fun _ _ _ _ hw => (by cases hw),
    fun _ => ⟨h2, h3.imp id fun h => ⟨fun _ _ _ hw => by simp at hw, h.2.2⟩⟩⟩

theorem WitL.mono {K : CMap} {C : Codes} {env' : Env} {p : Id × Value}
    {cg : Wits} {ω : List (Id × Id)} {CT : DCodes} {dk dk' : Id → List Ty → Option Id}
    (h : WitL K C env' p cg ω CT dk) (hd : ∀ s tps i, dk' s tps = some i → dk s tps = some i) :
    WitL K C env' p cg ω CT dk' :=
  let ⟨v', h1, h2, h3, h4⟩ := h
  ⟨v', h1, h2, h3.imp id fun h s tps i hl hk => h s tps i hl (hd s tps i hk), h4⟩

theorem WitL.toFalse {K : CMap} {C : Codes} {env' : Env} {p : Id × Value}
    {cg : Wits} {ω : List (Id × Id)} {CT : DCodes} {dk : Id → List Ty → Option Id}
    (h : WitL K C env' p cg ω CT dk) : WitL K C env' p cg ω CT :=
  h.mono fun _ _ _ hk => by cases hk

/-- The witness of `witVarK` is that of `witVar`, of the kind of the instance that `dk` gives. -/
theorem witVarK_cases {dk : Id → List Ty → Option Id} {cg : Wits} {ω : List (Id × Id)}
    {x : Id} {T : Ty} {y : Id} {k : LK} (h : witVarK dk cg ω x T = some (y, k)) :
    (∃ s tps i, baseTy T = .ADTType s tps ∧ dk s tps = some i ∧ closedTys tps = true ∧
      k = .data i ∧ ∃ k', witVar cg ω x T = some (y, k')) ∨ witVar cg ω x T = some (y, k) := by
  unfold witVarK at h
  split at h
  · next s tps hb =>
    split at h
    · next i hi =>
      split at h
      · next hc =>
        obtain ⟨y', hy, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine .inl ⟨s, tps, i, hb, hi, hc, rfl, ?_⟩
        cases he : cg.ek (.ADTType s tps) with
        | none => exact ⟨.any, by simp [witVar, hb, hy, witKindW, he, witKindT, ewitKind, hc]⟩
        | some k' => exact ⟨k', by simp [witVar, hb, hy, witKindW, he, witFnKind]⟩
      · exact .inr h
    · exact .inr h
  · exact .inr h

/-- The values of the types of function values and of elements that `cg` gives a kind are of it. -/
structure WitsOk (O : Oracle) (Q : Program) (cg : Wits)
    (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals) : Prop where
  fns : ∀ U g, witFnKind cg U = some (.code g) → ∀ vars v,
    O.has_type Q (.Env [] vars) v U = true → Cd g v
  ek : ∀ U k, cg.ek U = some k → ∀ vars v, O.has_type Q (.Env [] vars) v U = true → Has T Cd k v
  dk : ∀ s tps i, cg.dk s tps = some i → closedTys tps = true → ∀ vars v,
    O.has_type Q (.Env [] vars) v (.ADTType s tps) = true → Has T Cd (.data i) v
  coll : Cd.DistColl O Q

theorem witsOk_nil {O : Oracle} {Q : Program} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} (hcl : Cd.DistColl O Q) : WitsOk O Q {} T Cd :=
  ⟨fun _ _ h => by simp at h, fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), hcl⟩

/-- `envOk_wctx` for `wctxK`, where the values of a sort of `dk` that Inox types are of the kind
of the sort. -/
theorem envOk_wctxK {G : Graph} {O : Oracle} {P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)}
    {cg : Wits} {ω : List (Id × Id)} {env' : Env} {tys : List TypeBinding} {O' : Oracle} {Q : Program}
    {dk : Id → List Ty → Option Id}
    (hO : O'.Sound) (hTW : O'.TypingWF Q)
    (hCg : WitsOk O' Q cg T Cd)
    (hDK : ∀ s tps i vars v, dk s tps = some i → closedTys tps = true →
      O'.has_type Q (.Env [] vars) v (.ADTType s tps) = true → Has T Cd (.data i) v) :
    ∀ {ps : List Param} {vs : List Value} {bs vars : List Binding} {E : Env}, env_types E = [] →
    EnvOk G O P K C T Cd B Γ (.Env tys vars) env' CT →
    O'.params_have_types Q E vs ps = true → bind_all (param_ids ps) vs = .Ok bs →
    (∀ p ∈ named cg ω ps vs, WitL K C env' p cg ω CT dk) → FnKeys CT cg ω ps dk →
    EnvOk G O P K C T Cd B (wctxK dk Γ cg ω ps) (.Env tys (append_env bs vars)) env' CT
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
      have ih := envOk_wctxK hO hTW hCg hDK (by cases E; simpa [env_bind, env_types] using hE) h hp.2
        hbs' (fun p hp' => hn p (by
        simp only [named, List.mem_append]; exact .inr hp'))
        (fun x U y k hx => hK x U y k (List.mem_cons_of_mem _ hx))
      intro z y k hz
      simp only [wctxK, bindCtx] at hz
      by_cases hzx : z = x
      · subst hzx
        simp only [ite_true] at hz
        obtain ⟨⟨y0, k0⟩, hwk, he⟩ := Option.map_eq_some_iff.mp hz
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have ht := has_type_base hO hTW _ hp.1
        rcases witVarK_cases hwk with ⟨s, tps, i, hbT, hd, hcl, rfl, _, hw⟩ | hw
        · have hdf := hn (y0, v) (by simp [named, hw])
          have hKy := (hK _ _ _ _ List.mem_cons_self hw).1 (.inl (.inr ⟨s, tps, hbT, by simp [hd]⟩))
          rw [hbT] at ht hKy
          cases E with
          | Env tys' vars' =>
            simp only [env_types] at hE
            subst hE
            obtain ⟨v', hl, hvk⟩ := witL_data hdf hKy hd hcl (hDK s tps i vars' v hd hcl ht)
            exact ⟨v, by simp [env_vars, append_env, lookup_var], hDK s tps i vars' v hd hcl ht, v',
              hvk, fun _ _ => by simp only [fevalA]; exact hl⟩
        have hl := hn (y0, v) (by simp [named, hw])
        obtain ⟨hKy, hKn⟩ := hK _ _ _ _ List.mem_cons_self hw
        rcases (witVar_cases hw).2 with ⟨hk, hek⟩ | ⟨hkT, hf | ⟨-, hk | ⟨hek, -, -, rfl⟩⟩⟩
        · obtain ⟨-, hk', hvk⟩ := witT_spec (ek := fun _ => none) (T := T) (Cd := Cd) (K := K)
            (C := C) (CT := CT) hO hTW hCg.coll hk ht (ty0 := False) (by simp)
          obtain ⟨v', hl, hr, hc⟩ := hl.old (hKn hek)
          exact ⟨v, by simp [env_vars, append_env, lookup_var], hk', v',
            hvk hr (hc.elim (fun hp _ _ h => absurd hp (collV_np h)) fun h => h.2.2),
            fun _ _ => by simp only [fevalA]; exact hl⟩
        · obtain ⟨hsh, -, g, rfl, -⟩ := witFnKind_shape hf
          obtain ⟨v', hl, -, hdf⟩ := hl.old (hKn (by
            rcases hsh with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> rw [he]
            · exact cg.ek_fn _ _
            · exact cg.ek_pi _ _))
          have hKy := hKy (.inl (.inl ⟨g, hf⟩))
          cases E with
          | Env tys' vars' =>
            simp only [env_types] at hE
            subst hE
            exact ⟨v, by simp [env_vars, append_env, lookup_var], .code (hCg.fns _ _ hf vars' v ht),
              v', hdf.elim (fun hp => absurd hp (fnShape_np hO hTW hsh _ ht)) fun h => h.1 _ _ hKy hf,
              fun _ _ => by simp only [fevalA]; exact hl⟩
        · obtain ⟨v', hl, hr, -⟩ := hl
          cases E with
          | Env tys' vars' =>
            simp only [env_types] at hE
            subst hE
            exact ⟨v, by simp [env_vars, append_env, lookup_var], hCg.ek _ _ hk vars' v ht, v',
              hr _ _ (hKy (.inr (by simp [hk]))) hk, fun _ _ => by simp only [fevalA]; exact hl⟩
        · obtain ⟨v', hl, hr, -⟩ := hl.old (hKn hek)
          exact ⟨v, by simp [env_vars, append_env, lookup_var], .any v, v', hr,
            fun _ _ => by simp only [fevalA]; exact hl⟩
      · simp only [hzx, ite_false] at hz
        obtain ⟨w, h1, h2, w', h3, h4⟩ := ih z y k hz
        refine ⟨w, ?_, h2, w', h3, h4⟩
        simp only [env_vars, append_env, lookup_var, hzx, dite_false] at h1 ⊢
        exact h1
    · cases hb
    · cases hb

/-- `wctxK` where `dk` holds of no sort is `wctx`. -/
theorem wctxK_false {Γ : Id → Option (Expr × LK)} {cg : Wits} {ω : List (Id × Id)} :
    ∀ {ps : List Param}, wctxK (fun _ _ => none) Γ cg ω ps = wctx Γ cg ω ps
  | [] => rfl
  | .Param x T :: ps => by
    have hw : witVarK (fun _ _ => none) cg ω x T = witVar cg ω x T := by
      unfold witVarK; split <;> simp
    simp only [wctxK, wctx, hw, wctxK_false]

/-- Parameters of the integers and the Booleans are witnessed alike by `wctxK` and `wctx`. -/
theorem witVarK_noADT {dk : Id → List Ty → Option Id} {cg : Wits} {ω : List (Id × Id)}
    {x : Id} {T : Ty} (hT : ∀ s tps, baseTy T ≠ .ADTType s tps) :
    witVarK dk cg ω x T = witVar cg ω x T := by
  unfold witVarK; split
  · next s tps hb => exact absurd hb (hT s tps)
  · rfl

theorem envOk_wctx {G : Graph} {O : Oracle} {P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)}
    {cg : Wits} {ω : List (Id × Id)} {env' : Env} {tys : List TypeBinding} {O' : Oracle} {Q : Program}
    {dk : Id → List Ty → Option Id} (hO : O'.Sound) (hTW : O'.TypingWF Q)
    (hCg : WitsOk O' Q cg T Cd)
    {ps : List Param} {vs : List Value} {bs vars : List Binding} {E : Env} (hE : env_types E = [])
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) env' CT)
    (hp : O'.params_have_types Q E vs ps = true) (hb : bind_all (param_ids ps) vs = .Ok bs)
    (hn : ∀ p ∈ named cg ω ps vs, WitL K C env' p cg ω CT dk) (hK : FnKeys CT cg ω ps) :
    EnvOk G O P K C T Cd B (wctx Γ cg ω ps) (.Env tys (append_env bs vars)) env' CT := by
  rw [← wctxK_false]
  exact envOk_wctxK hO hTW hCg (fun _ _ _ _ _ h => by cases h) hE h hp hb
    (fun p hp => (hn p hp).toFalse) hK

/-- `EnvOk` of `dataCtx`, where the witness `v` of `x` is of the datatype of `s` and the variable
of the query that `ω` matches with `x` is of a value related to it. -/
theorem envOk_dctx {G : Graph} {O : Oracle} {P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)}
    {ω : List (Id × Id)} {env' : Env} {tys : List TypeBinding} {vars : List Binding} {x s : Id}
    {v : Value} (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) env' CT)
    (hv : Has T Cd (.data s) v)
    (hw : ∀ y, ω.lookup x = some y →
      ∃ v', lookup_var (env_vars env') y = .Ok v' ∧ VK K C (.data s) v v' CT) :
    EnvOk G O P K C T Cd B (dataCtx Γ ω x s) (.Env tys (append_env [.Binding x v] vars)) env' CT := by
  intro z y k hz
  simp only [dataCtx, bindCtx] at hz
  by_cases hzx : z = x
  · subst hzx
    simp only [ite_true] at hz
    obtain ⟨y0, hl, he⟩ := Option.map_eq_some_iff.mp hz
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨v', h1, h2⟩ := hw y0 hl
    exact ⟨v, by simp [env_vars, append_env, lookup_var], hv, v', h2,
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

theorem one_param {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.Answered) {env : Env} {vs : List Value}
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
    {ok : Expr → Bool} {fn : Bool} (hRH : RefsOn Gs O Ps ok fn) {tys : List TypeBinding}
    {vars : List Binding} {v : Value} :
    ∀ (n : Nat) (T : Ty), O.has_type Ps (.Env tys vars) v T = true →
      (∀ r ∈ refsOf n T, ok r.2.2 = true) → ∀ r ∈ refsOf n T, O.has_type Ps (.Env tys vars) v r.2.1 = true ∧
        ∃ (f0 : Int) (w : Value), feval Gs O Ps f0 (.Env tys (.Binding r.1 v :: vars))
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
        obtain ⟨f0, hf0⟩ := hRH.value _ _ (hb _ (List.mem_append_right _ List.mem_cons_self)) _ _ hf0
        exact ⟨f0, w, by simpa [env_bind] using hf0, hw⟩
    all_goals simp [refsOf] at hr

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

/-- A guard that holds where the guards `pg` of those before it do, eventually holds where these
eventually do. -/
theorem unwrap_sound {G : Graph} {O : Oracle} {P : Program} {env : Env} {pg : List Expr} {g : Expr}
    (hpg : ∀ g ∈ pg, ∃ N, ∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env g = .Ok true)
    (h : ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env (unwrapGuard pg g) = .Ok (.BoolV true)) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env g = .Ok (.BoolV true) := by
  obtain ⟨N0, h0⟩ := unwrap_eval hpg g
  obtain ⟨N1, h1⟩ := h
  exact ⟨max N0 N1, fun f hf => Inox.Bridge.eval_bool_ok (by
    rw [h0 f (by omega)]; simp [feval_boolA, h1 f (by omega)])⟩

section Split
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {env' : Env}
  {tys : List TypeBinding} {vars : List Binding} {Γ : Id → Option (Expr × LK)}
  {Good : (Id → Option (Expr × LK)) → Env → Prop} {v : Value}

/-- Where the predicates of the refinements `rs` hold of `v`, what `typsCheck` lowers them to
holds. -/
theorem typs_sound
    (hL : ∀ Γ0 env0 e t (fl : Int) (w : Value), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .prim = true → feval Gs O Ps fl env0 e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    (hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
      lookup_var (env_vars env') k = .Ok v →
      Good (wctx Γ {} [(z, k)] [.Param z U]) (.Env tys (.Binding z v :: vars)))
    {k : Id} (hk : lookup_var (env_vars env') k = .Ok v) :
    ∀ (pg : List Expr) (rs : List (Id × Ty × Expr)) (τs : List Expr),
      typsCheck S Γ k pg rs τs = true →
      (∀ g ∈ pg, ∃ N, ∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' g = .Ok true) →
      (∀ r ∈ rs, O.has_type Ps (.Env tys vars) v r.2.1 = true ∧
        ∃ (f0 : Int) (w : Value), feval Gs O Ps f0 (.Env tys (.Binding r.1 v :: vars))
          r.2.2 = .Ok w ∧ value_holds O Ps w = true) →
      ∃ B' : Int, ∀ f, B' ≤ f → ∀ t ∈ τs, feval G O P f env' t = .Ok (.BoolV true)
  | _, [], [], _, _, _ => ⟨0, by simp⟩
  | pg, (y, U, p) :: rs, t :: τs, hc, hpg, hr => by
    simp only [typsCheck, Bool.and_eq_true] at hc
    obtain ⟨hU, f0, w, hf0, hw⟩ := hr (y, U, p) List.mem_cons_self
    have hL1 := hL _ _ p _ f0 w (hX y k U hU hk) hc.1.1 hf0
    obtain ⟨B1, h1⟩ := unwrap_sound hpg (hL1.2 true (holds_true hL1.1 hw))
    obtain ⟨B2, h2⟩ := typs_sound hL hX hk _ rs τs hc.2 (fun g hg => by
        rcases List.mem_append.mp hg with hg | hg
        · exact hpg g hg
        · rw [List.mem_singleton.mp hg]
          exact ⟨B1, fun f hf => by simp [feval_boolA, h1 f hf]⟩)
      fun r hr' => hr r (List.mem_cons_of_mem _ hr')
    refine ⟨max B1 B2, fun f hf t' ht' => ?_⟩
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact h1 f (le_trans (le_max_left _ _) hf)
    · exact h2 f (le_trans (le_max_right _ _) hf) t' ht'
  | _, [], _ :: _, hc, _, _ => by simp [typsCheck] at hc
  | _, _ :: _, [], hc, _, _ => by simp [typsCheck] at hc

/-- What `typCheck` lowers the typing of a value of the type `T` to holds. -/
theorem typ_sound (hO : O.Sound) (hTW : O.TypingWF Ps) (hRH : RefsOn Gs O Ps (truthOk S) !S.hasQuots)
    (hL : ∀ Γ0 env0 e t (fl : Int) (w : Value), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .prim = true → feval Gs O Ps fl env0 e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    (hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
      lookup_var (env_vars env') k = .Ok v →
      Good (wctx Γ {} [(z, k)] [.Param z U]) (.Env tys (.Binding z v :: vars)))
    {k : Id} (hk : lookup_var (env_vars env') k = .Ok v) {T : Ty} {τ : Expr}
    (hT : O.has_type Ps (.Env tys vars) v T = true) (hc : typCheck S Γ k T τ = true) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true) := by
  unfold typCheck at hc
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · obtain ⟨B', h⟩ := typs_sound hL hX hk _ _ _ hc (by simp) (refs_spec hO hTW hRH 100 T hT (typsCheck_held _ _ _ hc))
    exact ⟨B', fun f hf => h f hf τ List.mem_cons_self⟩
  · split at hc
    · next τs =>
      obtain ⟨B', h⟩ := typs_sound hL hX hk _ _ _ hc (by simp) (refs_spec hO hTW hRH 100 T hT (typsCheck_held _ _ _ hc))
      exact ⟨B', fun f hf => by rw [fevalA]; exact and_all_true (h f hf)⟩
    · cases hc

/-- A conjunct of the body of a quantifier has, at the witness `v` of its parameter, the value
of what `pairCheck` lowers it to. -/
theorem pair_sound (hO : O.Sound) (hTW : O.TypingWF Ps) (hRH : RefsOn Gs O Ps (truthOk S) !S.hasQuots)
    (hL : ∀ Γ0 env0 e t (fl : Int) (w : Value), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .prim = true → feval Gs O Ps fl env0 e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    (hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
      lookup_var (env_vars env') k = .Ok v →
      Good (wctx Γ {} [(z, k)] [.Param z U]) (.Env tys (.Binding z v :: vars)))
    (hS : ∀ k a A U ka kb τ, witKindT (.SigmaType [.Param a A] U) = some (.tuple [ka, kb]) →
      O.has_type Ps (.Env tys vars) v (.SigmaType [.Param a A] U) = true →
      lookup_var (env_vars env') k = .Ok v → sigGuardOk S Γ k ka kb a A U τ = true →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true))
    {x k : Id} (hk : lookup_var (env_vars env') k = .Ok v) {T : Ty} {c b : Expr} {fuel : Int}
    {β : Bool} (hT : O.has_type Ps (.Env tys vars) v T = true)
    (hc : pairCheck S Γ x T k c b = true)
    (he : feval Gs O Ps fuel (.Env tys (.Binding x v :: vars)) c = .Ok (.BoolV β)) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b = .Ok (.BoolV β) := by
  unfold pairCheck at hc
  split at hc
  · rcases Bool.or_eq_true_iff.mp hc with hc | hc
    · rcases Bool.or_eq_true_iff.mp hc with hc | hc
      · exact (hL _ _ c b fuel _ (hX x k T hT hk) hc he).2 β rfl
      · exact piPair_sound hO hTW hRH
          (fun e t fl w hc he => hL _ _ e t fl w (hX x k T hT hk) hc he) hT hc he
    · split at hc
      · rename_i a A U ka kb τ b'' _ hkT _
        simp only [Bool.and_eq_true] at hc
        obtain ⟨B1, h1⟩ := hS k a A U ka kb τ hkT hT hk hc.1
        obtain ⟨B2, h2⟩ := (hL _ _ c b'' fuel _ (hX x k _ hT hk) hc.2 he).2 β rfl
        exact ⟨max B1 B2, fun f hf => implies_of_true (h1 f (le_trans (le_max_left _ _) hf))
          (h2 f (le_trans (le_max_right _ _) hf))⟩
      · cases hc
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
theorem split_sound (hO : O.Sound) (hTW : O.TypingWF Ps) (hRH : RefsOn Gs O Ps (truthOk S) !S.hasQuots)
    (hL : ∀ Γ0 env0 e t (fl : Int) (w : Value), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .prim = true → feval Gs O Ps fl env0 e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    (hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
      lookup_var (env_vars env') k = .Ok v →
      Good (wctx Γ {} [(z, k)] [.Param z U]) (.Env tys (.Binding z v :: vars)))
    (hS : ∀ k a A U ka kb τ, witKindT (.SigmaType [.Param a A] U) = some (.tuple [ka, kb]) →
      O.has_type Ps (.Env tys vars) v (.SigmaType [.Param a A] U) = true →
      lookup_var (env_vars env') k = .Ok v → sigGuardOk S Γ k ka kb a A U τ = true →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true))
    {x : Id} {T : Ty} {fuel : Int} (hT : O.has_type Ps (.Env tys vars) v T = true) :
    ∀ (ks : List Id) (cs bs : List Expr),
      (∀ k ∈ ks, lookup_var (env_vars env') k = .Ok v) →
      splitCheck S Γ x T ks cs bs = true →
      feval_and Gs O Ps fuel (.Env tys (.Binding x v :: vars)) cs = .Ok (.BoolV false) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval_and G O P f env' bs = .Ok (.BoolV false)
  | [], [], [], _, _, he => by simp [feval_andA] at he
  | k :: ks, c :: cs, b :: bs, hk, hc, he => by
    simp only [splitCheck, Bool.and_eq_true] at hc
    rw [feval_andA] at he
    ok_split he
    rename_i β hβ
    obtain ⟨B1, h1⟩ := pair_sound hO hTW hRH hL hX hS (hk k List.mem_cons_self) hT hc.1
      (Inox.Bridge.eval_bool_ok hβ)
    split at he
    · next hβt =>
      subst hβt
      obtain ⟨B2, h2⟩ := split_sound hO hTW hRH hL hX hS hT ks cs bs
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

/-- `split_sound` for `splitWits`, where the witnesses `ks` of the parameter are the lowerings of its
value `v`. -/
theorem splitWits_sound {τok : TypGuards} {cg : Wits} {E : Env}
    (hL : ∀ Γ0 env0 e t (fl : Int) (w : Value), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .prim = true → feval Gs O Ps fl env0 e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    {x : Id} {T : Ty} {fuel : Int} :
    ∀ (ks : List Id) (cs bs : List Expr),
      (∀ k ∈ ks, Good (wctx Γ cg [(x, k)] [.Param x T]) E ∧
        ∀ τ, typedGuardsOk τok (wctx Γ cg [(x, k)] [.Param x T]) [.Param x T] τ = true →
          ∃ N : Int, ∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' τ = .Ok true) →
      splitWits S τok cg Γ x T ks cs bs = true →
      feval_and Gs O Ps fuel E cs = .Ok (.BoolV false) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval_and G O P f env' bs = .Ok (.BoolV false)
  | [], [], [], _, _, he => by simp [feval_andA] at he
  | k :: ks, c :: cs, b :: bs, hk, hc, he => by
    simp only [splitWits, Bool.and_eq_true] at hc
    rw [feval_andA] at he
    ok_split he
    rename_i β hβ
    obtain ⟨hg, hτ⟩ := hk k List.mem_cons_self
    obtain ⟨B1, h1⟩ : ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b = .Ok (.BoolV β) := by
      rcases Bool.or_eq_true_iff.mp hc.1 with h | h
      · exact (hL _ _ c b fuel _ hg h (Inox.Bridge.eval_bool_ok hβ)).2 β rfl
      · split at h
        · next τ b' =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨N, hN⟩ := hτ τ h.1
          obtain ⟨B2, h2⟩ := (hL _ _ c b' fuel _ hg h.2 (Inox.Bridge.eval_bool_ok hβ)).2 β rfl
          exact ⟨max N B2, fun f hf => implies_of_true
            (Inox.Lowered.eval_bool_ok (hN f (le_trans (le_max_left _ _) hf)))
            (h2 f (le_trans (le_max_right _ _) hf))⟩
        · cases h
    split at he
    · next hβt =>
      subst hβt
      obtain ⟨B2, h2⟩ := splitWits_sound hL ks cs bs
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
  | [], [], _ :: _, _, hc, _ => by simp [splitWits] at hc
  | [], _ :: _, _, _, hc, _ => by simp [splitWits] at hc
  | _ :: _, [], _, _, hc, _ => by simp [splitWits] at hc
  | _ :: _, _ :: _, [], _, hc, _ => by simp [splitWits] at hc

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

/-- The values of the types of `keptTy` are of their kinds. -/
theorem kept_valK {v : Value} {T : Ty} (h : WitV.WitV0 v T) : (valKOf T).has v := by
  obtain ⟨hk, h⟩ := h
  cases T <;> simp [keptTy] at hk <;> cases v <;> simp [prim_has_type] at h
  case RealType => exact ⟨_, _, rfl, by omega⟩
  all_goals simp_all [valKOf, ValK.has]

/-- The variable of a predicate on `y`, of the type `b`, is of its kind. -/
theorem varK_has {b : Ty} {v : Value} (h : WitV.WitV0 v b) {tys : List TypeBinding}
    {vars : List Binding} {y : Id} : ∀ z κ, varK y b z = some κ →
      ∃ w, lookup_var (env_vars (.Env tys (.Binding y v :: vars))) z = .Ok w ∧ κ.has w := by
  intro z κ hz
  unfold varK at hz
  split at hz
  · next hzy =>
    cases hz
    subst hzy
    exact ⟨v, by simp [env_vars, lookup_var], kept_valK h⟩
  · cases hz

/-- A value of a chain of refinements is of its base, and of each refinement of the chain. -/
theorem refChain_types {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.TypingWF Ps)
    {env : Env} {v : Value} :
    ∀ (T b : Ty) (rs : List (Id × Expr)), refChainB T = some (b, rs) →
      O.has_type Ps env v T = true → O.has_type Ps env v b = true ∧
        ∀ a ∈ rs, ∃ U, O.has_type Ps env v (.RefinementType a.1 U a.2) = true
  | T, b, rs, h, ht => by
    cases T with
    | RefinementType y t p =>
      simp only [refChainB, Option.map_eq_some_iff] at h
      obtain ⟨⟨b', rs'⟩, h', he⟩ := h
      cases he
      have ht0 := ht
      (rw [(hTW.so hO).has_type] at ht <;> try twf)
      simp only [Bool.and_eq_true] at ht
      obtain ⟨i1, i2⟩ := refChain_types hO hTW t b' rs' h' ht.1
      refine ⟨i1, fun a ha => ?_⟩
      rcases List.mem_append.mp ha with ha | ha
      · exact i2 a ha
      · simp at ha; subst ha; exact ⟨t, ht0⟩
    | _ =>
      simp only [refChainB] at h
      split at h
      · cases h; exact ⟨ht, by simp⟩
      · cases h

/-- A value of a refinement by a predicate with a value (`pkind`) makes the predicate true
wherever the variable of the refinement is that value. -/
theorem ref_field_true {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E env : Env} {u : Value}
    {y : Id} {U b : Ty} {rs : List (Id × Expr)} {q : Expr} (hb : refChainB U = some (b, rs))
    (hq : pkind (varK y b) q = some .bool)
    (hu : O.has_type P E u (.RefinementType y U q) = true)
    (hy : lookup_var (env_vars env) y = .Ok u) (fuel : Int) :
    feval Gs O P fuel env q = .Ok (.BoolV true) := by
  (rw [(hTW.so hO).has_type] at hu <;> try twf)
  simp only [Bool.and_eq_true] at hu
  obtain ⟨hi, hh⟩ := hu
  have hv := witV0_of_has hO (refChainB_kept hb) (refChain_types hO hTW U b rs hb hi).1
  have hE : lookup_var (env_vars (env_bind E y u)) y = .Ok u := by
    cases E; simp [env_bind, env_vars, lookup_var]
  have hk : ∀ {e : Env}, lookup_var (env_vars e) y = .Ok u → ∀ z κ, varK y b z = some κ →
      ∃ w, lookup_var (env_vars e) z = .Ok w ∧ κ.has w := by
    intro e he z κ hz
    unfold varK at hz
    split at hz
    · next hzy => cases hz; subst hzy; exact ⟨u, he, kept_valK hv⟩
    · cases hz
  obtain ⟨_, hw, c, rfl⟩ := pkind_eval (A := asmC Gs O P) (G := Gs) (P := P)
    (fuel := fuel) hO.toSoundRest q env _ _ (hk hy) hq
  -- the predicate has the same value where `y` is bound to `u`
  have he := pkind_eq (A := asmC Gs O P) (G := Gs) (A' := asmC noGraph O P) (G' := noGraph) (O := O)
    (P := P) (fuel := fuel) q
    (varK y b) env (env_bind E y u) (fun z hz => by
      unfold varK at hz
      split at hz
      · next hzy => subst hzy; rw [hy, hE]
      · cases hz) (by simp [hq])
  have h1 := (Inox.Truth.ftruth_holds hO hTW (Inox.FMono.ftruth_of_bool (he ▸ hw))).2
  rw [hh] at h1
  rw [h1]
  exact hw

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
    (henv : env_types E = bind_types tparams tps tenv) {T : Ty} {y : Id} {b : Ty}
    {q : Expr} (hr : fieldRef (tparams.zip tps) (some T) = some (y, b, q)) (hu : O.has_type P E u T = true) :
    ∃ E' U rs, refChainB U = some (b, rs) ∧
      O.has_type P E' u (.RefinementType y U q) = true := by
  cases T with
  | RefinementType y' U q' =>
    simp only [fieldRef, Option.map_eq_some_iff] at hr
    obtain ⟨⟨b', rs⟩, hb, he⟩ := hr
    cases he
    exact ⟨E, U, rs, hb, hu⟩
  | TypeParameter a =>
    simp only [fieldRef] at hr
    split at hr
    · next y' U q' hl =>
      simp only [Option.map_eq_some_iff] at hr
      obtain ⟨⟨b', rs⟩, hb, he⟩ := hr
      cases he
      (rw [(hTW.so hO).has_type] at hu <;> try twf)
      simp only [henv, lookup_type_bind tenv tparams tps hl] at hu
      exact ⟨_, U, rs, hb, hu⟩
    · cases hr
  | _ => simp [fieldRef] at hr

/-- What `fieldIn` gives is true where `x` is a construction of fields `vs` of the types of the
fields `fs`, where the type parameters are those of `σ`. -/
theorem refIn_true {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    {env E' : Env} {x c s : Id}
    {vtps : List Ty} {vs : List Value} {fs : List Param} {tparams : List Id} {tps : List Ty}
    {tenv : List TypeBinding}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c vtps vs))
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (henv : env_types E' = bind_types tparams tps tenv)
    (hp : O.params_have_types (.Program fns cs ss is eqs ft) E' vs fs = true)
    (hfs : ∀ p ∈ fs, Gs.sel (paramName p) = none)
    {f : Id} {a e : Expr} (h : refIn x (tparams.zip tps) fs f a = some e) (fuel : Int) :
    feval Gs O (.Program fns cs ss is eqs ft) fuel env e = .Ok (.BoolV true) := by
  unfold refIn at h
  split at h
  · cases h; simp [fevalA]
  · split at h
    · next y b q hr =>
      split at h
      · next hq =>
        cases h
        cases hft : fieldTy fs f with
        | none => rw [hft] at hr; simp [fieldRef] at hr
        | some T =>
        rw [hft] at hr
        obtain ⟨u, E'', hsel, he, hu⟩ := select_field_ty hO hTW hp hft
        obtain ⟨E3, U, rs, hb, hu3⟩ := fieldRef_ty hO hTW (he.trans henv) hr hu
        have hs : feval Gs O (.Program fns cs ss is eqs ft) fuel env
            (.ADTSelector (.Variable x) f) = .Ok u := by
          simp only [fevalA, hx, hc, fieldTy_sel hfs hft]; exact hsel
        have hyu : lookup_var (env_vars (env_bind env y u)) y = .Ok u := by
          cases env; simp [env_bind, env_vars, lookup_var]
        rw [fevalA]
        simp only [hs]
        exact ref_field_true hO hTW hb hq hu3 hyu fuel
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

theorem fcall_nil_tenv {O : Oracle} {P : Program} (n : Int) (f : Id) (t1 t2 : List TypeBinding)
    (vs : List Value) : fcall Gs O P n f [] t1 vs = fcall Gs O P n f [] t2 vs := by
  unfold fcallA
  simp only [bind_types_nil]

theorem inv_true {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft} (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (hBI : InvsBool O (.Program fns cs ss is eqs ft))
    (hIH : InvsOn Gs O (.Program fns cs ss is eqs ft)) {env E : Env} {e : Expr}
    {u : Value} {s f s0 : Id} {eq : Option Id}
    (he : ∀ fuel, feval Gs O (.Program fns cs ss is eqs ft) fuel env e = .Ok u)
    (hu : O.has_type (.Program fns cs ss is eqs ft) E u (.ADTType s []) = true)
    (hs : lookup_sort (boolSorts fns ss) s = .Ok (.Sort s0 [] (some f) eq)) :
    ∃ N : Int, ∀ m, N ≤ m → feval Gs O (.Program fns cs ss is eqs ft) m env
      (.FunctionInvocation f [] [e]) = .Ok (.BoolV true) := by
  have hsb := hs
  replace hs := (lookup_boolSorts_inv hs).1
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
      obtain rfl := holds_bool (hBI _ _ _ _ _ hsb _ _ _ _ _ hN) hr
      obtain ⟨N, hN⟩ := hIH _ _ _ _ _ hs _ _ _ _ _ hN
      refine ⟨N, fun m hm => ?_⟩
      have hcall := (Inox.FMono.fcall_mono_all hO (G := Gs) (O := O)
        (P := .Program fns cs ss is eqs ft) hm f [] (env_types E) [.ADTV c tps vs]).ok hN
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
    (hBI : InvsBool O (.Program fns cs ss is eqs ft)) (hIH : InvsOn Gs O (.Program fns cs ss is eqs ft)) {env E' : Env} {x c s : Id}
    {vtps : List Ty} {vs : List Value} {fs : List Param} {tparams : List Id} {tps : List Ty}
    {tenv : List TypeBinding} {Fd : Id → Option Id}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c vtps vs))
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (henv : env_types E' = bind_types tparams tps tenv)
    (hp : O.params_have_types (.Program fns cs ss is eqs ft) E' vs fs = true)
    (hfs : ∀ p ∈ fs, Gs.sel (paramName p) = none)
    {f : Id} {a e : Expr} (h : fieldIn Fd (boolSorts fns ss) x (tparams.zip tps) fs f a = some e) :
    ∃ N : Int, ∀ fuel, N ≤ fuel →
      feval Gs O (.Program fns cs ss is eqs ft) fuel env e = .Ok (.BoolV true) := by
  unfold fieldIn at h
  split at h
  · cases h; exact ⟨0, fun _ _ => by simp [fevalA]⟩
  · split at h
    · next p hpf =>
      unfold fieldInv at h
      split at h
      · next s' hft =>
        split at h
        · next s0 f0 eq0 hs =>
          cases h
          obtain ⟨u, E'', hsel, -, hu⟩ := select_field_ty hO hTW hp hft
          exact inv_true hO hTW hBI hIH (e := .ADTSelector (.Variable x) (paramName p)) (fun fuel => by
            simp only [fevalA, hx, hc, hfs p (List.mem_of_find?_eq_some hpf)]; exact hsel) hu hs
        · cases h
      · cases h
    · cases h
  · exact ⟨0, fun fuel _ => refIn_true hO hTW hx hc henv hp hfs (a := .IntegerLiteral 0)
      (by unfold refIn; exact h) fuel⟩

theorem bodyIn_true {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft} (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (hBI : InvsBool O (.Program fns cs ss is eqs ft)) (hIH : InvsOn Gs O (.Program fns cs ss is eqs ft)) {env E' : Env} {x c s : Id}
    {vtps : List Ty} {vs : List Value} {fs : List Param} {tparams : List Id} {tps : List Ty}
    {tenv : List TypeBinding} {Fd : Id → Option Id}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c vtps vs))
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (henv : env_types E' = bind_types tparams tps tenv)
    (hp : O.params_have_types (.Program fns cs ss is eqs ft) E' vs fs = true)
    (hfs : ∀ p ∈ fs, Gs.sel (paramName p) = none)
    {a e : Expr} (h : bodyIn Fd (boolSorts fns ss) x (tparams.zip tps) fs a = some e) :
    ∃ N : Int, ∀ fuel, N ≤ fuel →
      feval Gs O (.Program fns cs ss is eqs ft) fuel env e = .Ok (.BoolV true) := by
  unfold bodyIn at h
  split at h
  · next as =>
    split at h
    · obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨N, hN⟩ := bound_allE
        (p := fun e m => feval Gs O (.Program fns cs ss is eqs ft) m env e = .Ok (.BoolV true))
        (es := es) fun e he => by
          obtain ⟨⟨p, a⟩, -, hf⟩ := mapM_some hes e he
          exact fieldIn_true hO hTW hBI hIH hx hc henv hp hfs hf
      exact ⟨N, fun fuel hf => by rw [fevalA]; exact feval_and_true (hN fuel hf)⟩
    · cases h
  · split at h
    · exact fieldIn_true hO hTW hBI hIH hx hc henv hp hfs h
    · cases h

theorem sortSub_boolSorts (fs : List FunDef) (ss : List ADTSort) (s : Id) (tps : List Ty) :
    sortSub (boolSorts fs ss) s tps = sortSub ss s tps := by
  unfold sortSub
  cases h : lookup_sort ss s with
  | Ok srt => cases srt; rw [lookup_boolSorts_of h]
  | _ =>
    cases h' : lookup_sort (boolSorts fs ss) s with
    | Ok srt => cases srt; obtain ⟨_, h1, _⟩ := lookup_boolSorts h'; rw [h] at h1; cases h1
    | _ => rfl

theorem typIn_true {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft} (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (hBI : InvsBool O (.Program fns cs ss is eqs ft)) (hIH : InvsOn Gs O (.Program fns cs ss is eqs ft)) {K Fd : Id → Option Id}
    {env : Env} {x s : Id} {tps : List Ty} {v : Value} (hx : lookup_var (env_vars env) x = .Ok v)
    {E : Env} (hv : O.has_type (.Program fns cs ss is eqs ft) E v (.ADTType s tps) = true)
    (hS : ∀ c fs, (c, fs) ∈ sortCtors cs s → ∀ p ∈ fs, Gs.sel (paramName p) = none) :
    ∀ (n : Nat) (τ τi : Expr), typIn K Fd cs (boolSorts fns ss) x s tps n τ = some τi → ∃ N : Int, ∀ fuel,
      N ≤ fuel → feval Gs O (.Program fns cs ss is eqs ft) fuel env τi = .Ok (.BoolV true) := by
  have hv0 := hv
  obtain ⟨c0, vtps, vs, fs0, tparams, rfl, hc0, hσ, hp⟩ := has_type_adt hO hTW hv
  rw [← sortSub_boolSorts fns] at hσ
  have hone : ∀ a τi, (match sortCtors cs s with
      | [(_, fs)] => (bodyIn Fd (boolSorts fns ss) x (sortSub (boolSorts fns ss) s tps) fs a).map fun a' =>
        Expr.IfExpr (.BooleanLiteral true) a' (.BooleanLiteral true)
      | _ => none) = some τi → ∃ N : Int, ∀ fuel, N ≤ fuel →
      feval Gs O (.Program fns cs ss is eqs ft) fuel env τi = .Ok (.BoolV true) := by
    intro a τi h
    have hm := sortCtors_of hc0
    split at h
    · next c1 fs hs =>
      obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [hs] at hm
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨-, rfl⟩ := hm
      rw [hσ] at ha'
      obtain ⟨N, hN⟩ := bodyIn_true hO hTW hBI hIH hx hc0 rfl hp (hS _ _ (sortCtors_of hc0)) ha'
      refine ⟨N, fun fuel hf => ?_⟩
      rw [fevalA]
      simp only [feval_boolA, fevalA, dite_true]
      exact hN fuel hf
    · cases h
  have hinvc : ∀ τi, (match lookup_sort (boolSorts fns ss) s, tps with
      | .Ok (.Sort _ [] (some f) _), [] => some (Expr.FunctionInvocation f [] [.Variable x])
      | _, _ => none) = some τi → ∃ N : Int, ∀ fuel, N ≤ fuel →
      feval Gs O (.Program fns cs ss is eqs ft) fuel env τi = .Ok (.BoolV true) := by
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
        have hcond : ∀ fuel, feval_bool Gs O (.Program fns cs ss is eqs ft) fuel env
            (.IsConstructor (.Variable x) c) = .Ok (decide (c = c0)) := by
          intro fuel; simp [feval_boolA, fevalA, hx]
        by_cases hcc : c = c0
        · subst hcc
          have hm := sortCtors_mem (List.mem_of_find?_eq_some hf)
          rw [hc0] at hm
          cases hm
          rw [hσ] at ha'
          obtain ⟨N, hN⟩ := bodyIn_true hO hTW hBI hIH hx hc0 rfl hp (hS _ _ (sortCtors_of hc0)) ha'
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
    (hO : O.Sound) (hTW : O.TypingWF Ps) (hRH : RefsOn Gs O Ps (truthOk S) !S.hasQuots) {B : Int}
    (hL : ∀ Γ0 env0 e t (fl : Int) (w : Value),
      EnvOk G O P S.cmap C S.kinds Cd B Γ0 env0 env' CT → env_types env0 = [] →
      lowersCheck S 1000 Γ0 e t .prim = true →
      feval Gs O Ps fl env0 e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    {Γ : Id → Option (Expr × LK)} {E : Env} (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ E env' CT)
    (hty : env_types E = [])
    {k a : Id} {ka kb : LK} {A U : Ty} {τ : Expr} (h : sigGuardOk S Γ k ka kb a A U τ = true)
    {va vb : Value} (hva : O.has_type Ps E va A = true)
    (hvb : O.has_type Ps (env_bind E a va) vb U = true)
    (hka : Has S.kinds Cd ka va) (hkb : Has S.kinds Cd kb vb)
    (hra : VK S.cmap C ka va va CT) (hrb : VK S.cmap C kb vb vb CT)
    (hk : lookup_var (env_vars env') k = .Ok (.TupleV [va, vb])) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true) := by
  obtain ⟨tys0, vars0⟩ := E
  simp only [env_types] at hty
  subst hty
  have hq : ∀ {a' A0 q q'}, A = .RefinementType a' A0 q → truthOk S q = true →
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
    obtain ⟨f0, hf0⟩ := hRH.value _ _ hq _ _ hf0
    refine (fun hL1 => hL1.2 true (holds_true hL1.1 hw)) (hL _ _ _ _ f0 w
      (envOk_letIn hE hka hra (fun f _ => (tsel_eval hk f).1)) rfl hc hf0)
  have hp : ∀ {b B0 p p'}, U = .RefinementType b B0 p → truthOk S p = true →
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
    obtain ⟨f0, hf0⟩ := hRH.value _ _ hp _ _ hf0
    refine (fun hL1 => hL1.2 true (holds_true hL1.1 hw)) (hL _ _ _ _ f0 w
      (envOk_letIn (envOk_letIn hE hka hra (fun f _ => (tsel_eval hk f).1)) hkb hrb
        (fun f _ => (tsel_eval hk f).2)) rfl hc hf0)
  unfold sigGuardOk at h
  split at h
  · next a' A0 q b B0 p q' p' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨B1, h1⟩ := hq rfl h.1.1 h.1.2
    obtain ⟨B2, h2⟩ := unwrap_sound (by
      intro g hg
      rw [List.mem_singleton.mp hg]
      exact ⟨B1, fun f hf => by simp [feval_boolA, h1 f hf]⟩) (hp rfl h.2.1 h.2.2)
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

/-- The guard that `sigGuardOk` lowers from the refinements of a dependent pair holds where a
variable of the query is of a value of the type of these pairs. -/
theorem sigWit_sound {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {env' : Env}
    (hO : O.Sound) (hTW : O.TypingWF Ps) (hRH : RefsOn Gs O Ps (truthOk S) !S.hasQuots)
    (hcl : Cd.DistColl O Ps) {B : Int}
    (hL : ∀ Γ0 env0 e t (fl : Int) (w : Value),
      EnvOk G O P S.cmap C S.kinds Cd B Γ0 env0 env' CT → env_types env0 = [] →
      lowersCheck S 1000 Γ0 e t .prim = true →
      feval Gs O Ps fl env0 e = .Ok w →
      (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    {Γ : Id → Option (Expr × LK)} {E : Env} (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ E env' CT)
    (hty : env_types E = []) {k a : Id} {ka kb : LK} {A U : Ty} {τ : Expr} {v : Value}
    (hkT : witKindT (.SigmaType [.Param a A] U) = some (.tuple [ka, kb]))
    (hvt : O.has_type Ps E v (.SigmaType [.Param a A] U) = true)
    (hkv : lookup_var (env_vars env') k = .Ok v) (hτ : sigGuardOk S Γ k ka kb a A U τ = true) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true) := by
  obtain ⟨-, hH, hV⟩ := witT_spec (T := S.kinds) (Cd := Cd) (K := S.cmap) (C := C) (CT := CT)
    (ek := fun _ => none) hO hTW hcl hkT hvt (ty0 := False) (by simp)
  have hw := moreKind_witV (T := .SigmaType [.Param a A] U) hO hTW
    (by simpa [baseTy, moreKind] using hkT) hvt
  have hV := hV (vk_any_of_vr (witV_vr hw)) fun _ _ hc => absurd hc (witV_not_collV hw)
  have hvt' := hvt
  (rw [(hTW.so hO).has_type] at hvt' <;> try twf)
  cases v with
  | TupleV vs =>
    simp only at hvt'
    (rw [(hTW.so hO).sigma_has_type] at hvt' <;> try twf)
    match vs, hvt', hH, hV, hkv with
    | [va, vb], hvt', hH, hV, hkv =>
      simp only [Bool.and_eq_true] at hvt'
      have hvb : O.has_type Ps (env_bind E a va) vb U = true := by
        have := hvt'.2
        (rw [(hTW.so hO).sigma_has_type] at this <;> try twf);
        simpa using this
      cases hH with
      | tupleCons hka hr =>
      cases hr with
      | tupleCons hkb _ =>
      simp only [VK, VKs] at hV
      obtain ⟨hra, hrb, -⟩ := hV
      exact sigGuard_sound hO hTW hRH hL hE hty hτ hvt'.1 hvb hka hkb hra hrb hkv
    | [], hvt', _, _, _ => simp at hvt'
    | [_], hvt', _, _, _ => simp (disch := twf) [(hTW.so hO).sigma_has_type] at hvt'
    | _ :: _ :: _ :: _, hvt', _, _, _ =>
      simp (disch := twf) [(hTW.so hO).sigma_has_type] at hvt'
  | _ => simp at hvt'

/-- The values of the sorts of `witInst` are of the datatypes of their instances. -/
theorem witInst_has {O : Oracle} {Q : Program} {S : LSig} {Cd : Vals} {cg : Wits}
    (hCg : WitsOk O Q cg S.kinds Cd)
    (hDK : ∀ s tps E v, S.dsorts s (erase_all tps) = true → closedTys tps = true →
      O.has_type Q E v (.ADTType s tps) = true →
      Has S.kinds Cd (.data (S.instOf s (erase_all tps))) v ∧ contains_function v = false)
    {s : Id} {tps : List Ty} {i : Id} {vars : List Binding} {v : Value}
    (hd : witInst S cg.dk s tps = some i) (hcl : closedTys tps = true)
    (ht : O.has_type Q (.Env [] vars) v (.ADTType s tps) = true) : Has S.kinds Cd (.data i) v := by
  rcases Option.or_eq_some_iff.mp hd with hd | ⟨-, hd⟩
  · simp only [dataWitI] at hd
    split at hd
    · next h =>
      cases hd
      simp only [dataWit, Bool.and_eq_true] at h
      exact (hDK s tps _ v h.1 hcl ht).1
    · cases hd
  · exact hCg.dk s tps i hd hcl vars v ht

/-- `EnvOk` of `wctxD`, as `envOk_wctx`. -/
theorem envOk_wctxD {G : Graph} {O : Oracle} {P Q : Program} {S : LSig} {C : Codes}
    {Cd : Vals} {CT : DCodes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {cg : Wits} {ω : List (Id × Id)} {env' : Env} {tys : List TypeBinding}
    (hO : O.Sound) (hTW : O.TypingWF Q)
    (hCg : WitsOk O Q cg S.kinds Cd)
    (hDK : ∀ s tps E v, S.dsorts s (erase_all tps) = true → closedTys tps = true →
      O.has_type Q E v (.ADTType s tps) = true →
      Has S.kinds Cd (.data (S.instOf s (erase_all tps))) v ∧ contains_function v = false)
    {ps : List Param} {vs : List Value} {bs vars : List Binding} {E : Env} (hE : env_types E = [])
    (h : EnvOk G O P S.cmap C S.kinds Cd B Γ (.Env tys vars) env' CT)
    (hp : O.params_have_types Q E vs ps = true) (hb : bind_all (param_ids ps) vs = .Ok bs)
    (hn : ∀ p ∈ named cg ω ps vs, WitL S.cmap C env' p cg ω CT (witInst S cg.dk))
    (hK : FnKeys CT cg ω ps (witInst S cg.dk)) :
    EnvOk G O P S.cmap C S.kinds Cd B (wctxD S Γ cg ω ps) (.Env tys (append_env bs vars)) env' CT :=
  envOk_wctxK hO hTW hCg (fun _ _ _ _ _ hd hcl ht => witInst_has hCg hDK hd hcl ht) hE h hp hb hn hK

theorem mem_param_ids {x : Id} {T : Ty} : ∀ {ps : List Param}, .Param x T ∈ ps → x ∈ param_ids ps
  | .Param _ _ :: _, h => by
    simp only [param_ids]
    rcases List.mem_cons.mp h with h | h
    · cases h; exact .head _
    · exact .tail _ (mem_param_ids h)

/-- The values of parameters of distinct names are of their types, and are what the parameters are
bound to. -/
theorem params_lookup {O : Oracle} {Q : Program} (hO : O.Sound) (hTW : O.TypingWF Q) {x : Id}
    {T : Ty} : ∀ {ps : List Param} {vs : List Value} {bs vars : List Binding} {E : Env},
    env_types E = [] → O.params_have_types Q E vs ps = true → bind_all (param_ids ps) vs = .Ok bs →
    (param_ids ps).Nodup → .Param x T ∈ ps →
    ∃ v bsE, lookup_var (append_env bs vars) x = .Ok v ∧ O.has_type Q (.Env [] bsE) v T = true
  | .Param _ _ :: _, [], _, _, _, _, hp, _, _, _ => by
    (rw [(hTW.so hO).params_have_types] at hp <;> try twf); simp at hp
  | .Param y U :: ps, v :: vs, bs, vars, E, hE, hp, hb, hnd, hx => by
    (rw [(hTW.so hO).params_have_types] at hp <;> try twf)
    simp only [Bool.and_eq_true] at hp
    simp only [param_ids, bind_all] at hb
    simp only [param_ids, List.nodup_cons] at hnd
    split at hb
    · next bs' hbs' =>
      simp only [Result.Ok.injEq] at hb
      subst hb
      cases E with
      | Env tys vsE =>
      simp only [env_types] at hE
      subst hE
      rcases List.mem_cons.mp hx with hx | hx
      · cases hx
        exact ⟨v, vsE, by simp [append_env, lookup_var], hp.1⟩
      · obtain ⟨u, bsE, hu, ht⟩ := params_lookup (vars := vars) hO hTW
          (by simp [env_bind, env_types]) hp.2 hbs' hnd.2 hx
        have hne : x ≠ y := fun he => hnd.1 (he ▸ mem_param_ids hx)
        exact ⟨u, bsE, by simp only [append_env, lookup_var, dite_eq_right hne]; exact hu, ht⟩
    · cases hb
    · cases hb

/-- What the checks `τok` accept holds: where a variable of the input has a value of the type, in
an environment that the context relates to that of the query. -/
def TypGuardsOk (G : Graph) (O : Oracle) (P Ps : Program) (S : LSig) (C : Codes)
    (Cd : Vals) (CT : DCodes) (B : Int) (env' : Env) (τok : TypGuards) : Prop :=
  ∀ Γ x T g, τok Γ x T g = true → ∀ vars,
    EnvOk G O P S.cmap C S.kinds Cd B Γ (.Env [] vars) env' CT → ∀ v bsE,
    lookup_var vars x = .Ok v → O.has_type Ps (.Env [] bsE) v T = true →
    ∃ N : Int, ∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' g = .Ok true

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

/-- The guard that `typedGuardsOk` accepts holds at values of the types of the parameters. -/
theorem typedGuardsOk_true {G : Graph} {O : Oracle} {P Ps : Program} {S : LSig} {C : Codes}
    {Cd : Vals} {CT : DCodes} {B : Int} {env' : Env} {τok : TypGuards}
    (hO : O.Sound) (hTW : O.TypingWF Ps) (hτ : TypGuardsOk G O P Ps S C Cd CT B env' τok)
    {Γ : Id → Option (Expr × LK)} {ps : List Param} {τ : Expr} (h : typedGuardsOk τok Γ ps τ = true)
    {vs : List Value} {bs vars : List Binding} {E : Env} (hE : env_types E = [])
    (hp : O.params_have_types Ps E vs ps = true) (hb : bind_all (param_ids ps) vs = .Ok bs)
    (hEo : EnvOk G O P S.cmap C S.kinds Cd B Γ (.Env [] (append_env bs vars)) env' CT) :
    ∃ N : Int, ∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' τ = .Ok true := by
  simp only [typedGuardsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hnd, h⟩ := h
  have hg : ∀ g ∈ guardConjs τ, ∃ N : Int, ∀ f, N ≤ f →
      feval_boolA (asmC G O P) G O P f env' g = .Ok true := by
    intro g hg
    obtain ⟨⟨x, T⟩, hx, hok⟩ := h g hg
    obtain ⟨v, bsE, hv, ht⟩ := params_lookup (vars := vars) hO hTW hE hp hb hnd hx
    exact hτ Γ x T g hok _ hEo v bsE hv ht
  unfold guardConjs at hg
  split at hg
  · next gs =>
    obtain ⟨N, hN⟩ := andA_true gs hg
    exact ⟨N, fun f hf => by simp [feval_boolA, fevalA, hN f hf]⟩
  · exact hg _ (.head _)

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

/-- A value of a kind of primitive values that holds or fails is the Boolean that says so. -/
theorem vt_prim_bool {O : Oracle} {P : Program} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {v : Value} {r : Bool}
    (hh : Has T Cd .prim v) (hvt : Inox.Closures.VT (O := O) (P := P) Gs v r) : v = .BoolV r := by
  rcases hvt with rfl | ⟨p, e0, k, rfl, -⟩
  · rfl
  · cases Inox.Lowered.has_primLike rfl hh

/-- The value of the uninterpreted function `f`, without type arguments, at the arguments `vs`,
in the semantics: `unintEval` with `eval` for `feval`. -/
noncomputable def unintSem (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (vs : List Value) :
    Result Value :=
  if fuel ≤ 0 then .OutOfFuel else
  match Ps with
  | .Program _ _ _ is _ _ => match lookup_interpretation is f [] with
    | .Ok (.Interpretation _ _ params _ _ body) => match bind_all params vs with
      | .Ok bs => eval O Ps true (fuel - 1) (.Env [] bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel

/-- A call of an uninterpreted function without type arguments, in the semantics, is
`unintSem` of the values of its arguments. -/
theorem eval_unint_sem {O : Oracle} (hO : O.Sound) {Ps : Program} {fuel : Int} {env : Env}
    {f : Id} {es : List Expr} {vs : List Value}
    (h : eval_list O Ps true fuel env es = .Ok vs) :
    eval O Ps true fuel env (.UninterpretedCall f [] es) = unintSem O Ps fuel f vs := by
  rw [eval, h]
  simp only [hO.resolve_all, unintSem]
  by_cases hf : fuel ≤ 0
  · simp [hf]
  · simp only [hf, dite_false, ite_false]
    cases Ps with
    | Program _ _ _ is _ _ =>
      simp only [erase_all]
      rcases lookup_interpretation is f [] with i | _ | _ <;> simp only
      obtain ⟨_, _, ps, _, _, b⟩ := i
      simp only
      rcases bind_all ps vs with _ | _ | _ <;> rfl

/-- What the graph answers of the calls of functions of the input that `gfuns` gives a free
function, of the applications of function values by the functions of `apps`, and of the
applications of the codes that `unints` gives uninterpreted functions, is their value in the
semantics, where they have one, and the functions of `nf` hold nowhere where these have one. -/
def SemCalls (G : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes)
    (Cd : Vals) (CT : DCodes) : Prop :=
  (∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
    Has S.kinds Cd (.tuple ks) (.TupleV vs) → call O Ps true fuel f tps tenv vs = .Ok v →
    Has S.kinds Cd k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v) ∧
  (∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ j B, codesAt CT g C j = some B → B w →
    ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
      ∀ fuel r, apply O Ps true fuel w vs = .Ok r → Has S.kinds Cd k r ∧
        ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r') ∧
  (∀ f g, S.nf f = some g → FailsOf G f g) ∧
  ∀ u c g ks k, S.unints u = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs vs' r,
    Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
      unintSem O Ps fuel u vs = .Ok r → Has S.kinds Cd k r ∧
        ∃ r', VK S.cmap C k r r' CT ∧ ∃ j gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
          ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r'

theorem topAssumes_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {e : Expr} {v : Value}, fevalA A G O P fuel env e = .Ok v → ∀ p ∈ topAssumes e,
      fevalA A G O P fuel env p = .Ok (.BoolV true)
  | .Assume q b, v, h, p, hp => by
    simp only [fevalA] at h
    split at h
    · next c hc =>
      cases c
      · simp at h
      · simp only [dite_true] at h
        simp only [topAssumes, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Lowered.eval_bool_ok hc
        · exact topAssumes_ok h p hp
    · cases h
    · cases h

/-- The parameters `ps` of the body of a function, bound to the values of the arguments `es` of a
call, are lowered by `inlineCtx`. -/
theorem envOk_inline {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {B : Int}
    {Γ : Id → Option (Expr × LK)} {env env' : Env} {ps : List Id} {es : List Expr}
    {vs : List Value} {bs : List Binding} {fuel : Int} {tys : List TypeBinding}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT)
    (hvs : feval_list Gs O Ps fuel env es = .Ok vs) (hbs : bind_all ps vs = .Ok bs) :
    EnvOk G O P S.cmap C S.kinds Cd B (inlineCtx Γ ps es) (.Env tys bs) env' CT := by
  intro p y k' hp
  unfold inlineCtx at hp
  split at hp
  · next x hx =>
    obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
    obtain ⟨u, h1, h2, u', h3, h4⟩ := hE x y k' hp
    simp only [fevalA, h1, Result.Ok.injEq] at hw2
    subst hw2
    exact ⟨_, by simpa [env_vars] using hw1, h2, u', h3, h4⟩
  · next i hx =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
    simp only [fevalA, Result.Ok.injEq] at hw2
    subst hw2
    exact ⟨_, by simpa [env_vars] using hw1, .int i, _, ⟨⟨_, rfl⟩, rfl⟩,
      fun _ _ => by simp only [fevalA]⟩
  · cases hp

/-- Where `e` has a value, its assumptions (`heldAssumes`) hold where `EnvOk` lowers their
variables. -/
theorem heldAssumes_ok {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {B : Int}
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hGi : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none)
    {Γ : Id → Option (Expr × LK)} {env env' : Env} {e : Expr} {v : Value} {fuel : Int}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT)
    (he : feval Gs O Ps fuel env e = .Ok v) :
    ∀ q ∈ heldAssumes S Γ e, ∃ (env0 : Env) (f : Int),
      (env_types env = [] → env_types env0 = []) ∧
      EnvOk G O P S.cmap C S.kinds Cd B q.1 env0 env' CT ∧
      feval Gs O Ps f env0 q.2 = .Ok (.BoolV true) := by
  intro q hq
  simp only [heldAssumes, List.mem_append, List.mem_map] at hq
  rcases hq with ⟨p, hp, rfl⟩ | hq
  · exact ⟨env, fuel, id, hE, topAssumes_ok he p hp⟩
  · split at hq
    · next f es =>
      split at hq
      · next ps b hinl =>
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        obtain ⟨tparams, hFS, -⟩ := hInl f ps b hinl
        simp only [fevalA] at he
        split at he
        · next vs hvs =>
          obtain ⟨-, bs, hbs, hbody⟩ := fcall_inv (hGi f ps b hinl) hFS he
          exact ⟨_, _, fun _ => by cases tparams <;> simp [env_types, bind_types],
            envOk_inline hE hvs hbs, topAssumes_ok hbody p hp⟩
        · cases he
        · cases he
      · cases hq
    · cases hq

/-- `heldAssumes_ok`, where the environment binds no type parameters, and neither do those of
the assumptions. -/
theorem heldAssumes_okT {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {B : Int}
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hGi : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none)
    {Γ : Id → Option (Expr × LK)} {env env' : Env} {e : Expr} {v : Value} {fuel : Int}
    (hty : env_types env = []) (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT)
    (he : feval Gs O Ps fuel env e = .Ok v) :
    ∀ q ∈ heldAssumes S Γ e, ∃ (env0 : Env) (f : Int), env_types env0 = [] ∧
      EnvOk G O P S.cmap C S.kinds Cd B q.1 env0 env' CT ∧
      feval Gs O Ps f env0 q.2 = .Ok (.BoolV true) := by
  intro q hq
  simp only [heldAssumes, List.mem_append, List.mem_map] at hq
  rcases hq with ⟨p, hp, rfl⟩ | hq
  · exact ⟨env, fuel, hty, hE, topAssumes_ok he p hp⟩
  · split at hq
    · next f es =>
      split at hq
      · next ps b hinl =>
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        obtain ⟨tparams, hFS, -⟩ := hInl f ps b hinl
        simp only [fevalA] at he
        split at he
        · next vs hvs =>
          obtain ⟨-, bs, hbs, hbody⟩ := fcall_inv (hGi f ps b hinl) hFS he
          exact ⟨_, _, by simp only [env_types, bind_types_nil], envOk_inline hE hvs hbs,
            topAssumes_ok hbody p hp⟩
        · cases he
        · cases he
      · cases hq
    · cases hq

/-- Where the predicate `p` of a refinement, which `gfPredCheck` relates to `g'`, holds in the
semantics, `g'` eventually holds. -/
theorem gfPred_sound {G : Graph} {O : Oracle} (hO : O.Sound) {Ps P : Program} {S : LSig}
    (hGFs : SemCalls G O Ps S C Cd CT) (hRH : RefsOn Gs O Ps (truthOk S) !S.hasQuots)
    {Γ : Id → Option (Expr × LK)} {E env' : Env}
    (hL : ∀ e t k (fl : Int) (w : Value), lowersCheck S 1000 Γ e t k = true →
      feval Gs O Ps fl E e = .Ok w → Has S.kinds Cd k w ∧ ∃ w', VK S.cmap C k w w' CT ∧
        ∃ N : Int, ∀ f, N ≤ f → feval G O P f env' t = .Ok w')
    {p g' : Expr} (h : gfPredCheck S Γ p g' = true) {f0 : Int} {w0 : Value}
    (hf0 : eval O Ps true f0 E p = .Ok w0) (hw0 : value_holds O Ps w0 = true) :
    ∃ N : Int, ∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' g' = .Ok true := by
  unfold gfPredCheck at h
  split at h
  · next f tps as g tps' as' =>
    split at h
    · next g0 ks kr hgf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, hkp⟩, hks⟩, hha⟩, hlow⟩ := h
      rw [eval] at hf0
      split at hf0
      · next ws hws =>
        obtain ⟨f1, htup⟩ := hRH.value _ _ hha _ _ (show eval O Ps true f0 _ (.Tuple as) = .Ok (.TupleV ws) by
          rw [eval, hws])
        obtain ⟨hh, t', rt, N, hm⟩ := hL _ _ _ _ _ hlow htup
        obtain ⟨ws', rfl, hvrs⟩ := vk_tuple_inv rt
        have hws' : ws' = ws := vks_primLike_eq hks hvrs
        subst hws'
        obtain ⟨hkr, gg, hgg, hggv⟩ := hGFs.1 f _ ks kr hgf f0 tps _ ws' w0 hh hf0
        have hpv := has_primLike hkp hkr
        obtain rfl := holds_true (fun a b h => by subst h; simp [IsPrim] at hpv) hw0
        refine ⟨max 1 N, fun f hf => ?_⟩
        have es := eval_tuple_inv (hm f (by omega))
        simp only [feval_boolA, fevalA, es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        simp only [hggv]
      · cases hf0
      · cases hf0
    · cases h
  · next x as g tps' f' as' =>
    split at h
    · next ks kr hg =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hkp, hha⟩, hlf⟩, hlow⟩ := h
      rw [eval] at hf0
      split at hf0
      · next w hw =>
        split at hf0
        · next ws hws =>
          obtain ⟨f2, hwf⟩ := hRH.value E (.Variable x) (by simp [truthOk, heldE]) f0 w hw
          obtain ⟨hk, w', hr, N1, h1⟩ := hL _ _ _ _ _ hlf hwf
          obtain ⟨f1, htup⟩ := hRH.value _ _ hha _ _ (show eval O Ps true f0 _ (.Tuple as) = .Ok (.TupleV ws) by
            rw [eval, hws])
          obtain ⟨hh, t', rt, N2, h2⟩ := hL _ _ _ _ _ hlow htup
          cases hk with
          | code hcd =>
          obtain ⟨ps, b, e0, rfl⟩ : ∃ ps b e0, w = .ClosureV ps b e0 := by
            cases w with
            | ClosureV ps b e0 => exact ⟨_, _, _, rfl⟩
            | _ => simp [apply] at hf0
          obtain ⟨_, _, _, j, _, hce, rfl, hc, hb⟩ := vk_code_clo hr
          rw [← hce] at hb
          obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
          obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
            hGFs.2.1 g ks kr hg _ hcd j _ hc hb ws vs' hh hvrs f0 w0 hf0
          have hpv := has_primLike hkp hkr
          obtain rfl := vk_primLike_eq hkp rr
          obtain rfl := holds_true (fun a b h => by subst h; simp [IsPrim] at hpv) hw0
          refine ⟨max 1 (max N1 N2), fun f hf => ?_⟩
          have es := eval_tuple_inv (h2 f (by omega))
          simp only [feval_boolA, fevalA, feval_listA, h1 f (by omega), es]
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
          simp only [hggv]
        · cases hf0
        · cases hf0
      · cases hf0
      · cases hf0
    · cases h
  · next u as g tps' c tps'' as' =>
    split at h
    · next c0 g0 ks kr hu hg =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hkp⟩, hha⟩, hlow⟩ := h
      rcases hws : eval_list O Ps true f0 E as with ws | _ | _
      · rw [eval_unint_sem hO hws] at hf0
        obtain ⟨_, htup⟩ := hRH.value _ _ hha _ _ (show eval O Ps true f0 _ (.Tuple as) = .Ok (.TupleV ws) by
          rw [eval, hws])
        obtain ⟨hh, t', rt, N, hm⟩ := hL _ _ _ _ _ hlow htup
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        obtain ⟨hkr, r', rr, j, gc, hgc, hgcv, gg, hgg, hggv⟩ :=
          hGFs.2.2.2 u _ _ ks kr hu hg f0 ws vs' w0 hh hvrs hf0
        have hpv := has_primLike hkp hkr
        obtain rfl := vk_primLike_eq hkp rr
        obtain rfl := holds_true (fun a b h => by subst h; simp [IsPrim] at hpv) hw0
        refine ⟨max 1 N, fun f hf => ?_⟩
        have es := eval_tuple_inv (hm f (by omega))
        have hcv : fcallA (asmC G O P) G O P f c0 tps'' (env_types env') [] = .Ok (.IntV j) := by
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
          simp only [hgcv]
        simp only [feval_boolA, fevalA, feval_listA, hcv, es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        simp only [hggv]
      · rw [eval, hws] at hf0; cases hf0
      · rw [eval, hws] at hf0; cases hf0
    · cases h
  · cases h

theorem false_sound {G : Graph} [G.Reads] [G.Unfolds] {O : Oracle} {Ps P Pc : Program} {S : LSig} [S.Applies Gs] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f [] t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : Inox.Lowered.MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hS0 : TyOk0 O S) (hPc : Inox.Simplified.ctorsOf Pc = Inox.Simplified.ctorsOf Ps ∧
      Inox.Simplified.sortsOf Pc = Inox.Simplified.sortsOf Ps ∧ progBoolSorts Pc = progBoolSorts Ps)
    (hDK : ∀ s tps E v, S.dsorts s (erase_all tps) = true → closedTys tps = true →
      O.has_type Ps E v (.ADTType s tps) = true →
      Has S.kinds Cd (.data (S.instOf s (erase_all tps))) v ∧ contains_function v = false)
    (hBI : InvsBool O Ps) (hIH : InvsOn Gs O Ps) (hRH : RefsOn Gs O Ps (truthOk S) !S.hasQuots)
    (hGFs : SemCalls G O Ps S C Cd CT)
    {cg : Wits} {ω : List (Id × Id)} {B : Int} {env' : Env}
    (hCg : WitsOk O Ps cg S.kinds Cd)
    {τok : TypGuards} (hTk : TypGuardsOk G O P Ps S C Cd CT B env' τok) :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (env : Env) (e b' : Expr) (fuel : Int),
      0 ≤ fuel → env_types env = [] → EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT → falseCheck S Pc τok cg ω n Γ e b' = true →
      ftruth Gs O Ps fuel env e = .Ok false →
      (∀ p ∈ wits Gs O Ps cg ω env e, WitL S.cmap C env' p cg ω CT (witInst S cg.dk)) → KeysIn CT cg (witKeys cg ω e) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b' = .Ok (.BoolV false)
  | 0, _, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, Γ, env, e, b', fuel, h0, hty, hE, h, he, hw, hK => by
    unfold falseCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
    · obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt he
      obtain ⟨hh, v', rv, B', -, hm⟩ :=
        lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fuel.toNat ((lowers_sound _
            1000).1 _ _ _
            _ h)
        B env env' hE (by envty) fuel (Int.self_le_toNat fuel) _ hev
      obtain rfl := vt_prim_bool hh hvt
      rw [vk_primLike_eq rfl rv] at hm
      exact ⟨max fuel B', fun f hf => hm f hf⟩
    · split at h
      · next ps body =>
        obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
        obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
        simp only [wits, List.mem_append] at hw
        have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simpa [capture, env_types] using hty) hE hp hbs (fun p hp' => hw p (.inl hp'))
            (fnKeys_of (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk))
        rw [hx] at hb hw
        exact false_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hRH hGFs hCg hTk n _ _ body b' Nw hNw (by ety) hE'
            h hb
          (fun p hp' => hw p (.inr (.inr hp')))
            (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
      · next e =>
        exact false_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hRH hGFs hCg hTk n _ _ e b' fuel h0 hty hE h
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
          have hkv : WitL S.cmap C env' (k, v) cg ω CT (witInst S cg.dk) :=
            hw (k, v) (.inl (by rw [hvs]; simp [named, hk]))
          (rw [(hTW.so hO).has_type] at hvt <;> try twf)
          simp only [Bool.and_eq_true] at hvt
          obtain ⟨hvU, hvp⟩ := hvt
          rw [(hTW.so hO).holds _ _ _ (hTW.wf hvp)] at hvp
          simp only [decide_eq_true_eq, Bool.and_eq_true] at hvp
          obtain ⟨f0, w0, hf0, hw0⟩ := hvp
          obtain ⟨f0, hf0⟩ := hRH.value _ _ hph _ _ hf0
          have hEy := envOk_wctx (ω := [(y, k)]) (ps := [.Param y U]) (vs := [v])
            (bs := [.Binding y v]) (Q := Ps) (E := .Env tys vars) hO hTW hCg hty hE
            (hTW.params_cons_up hO hvU (hO.params_of_det Oracle.Det.params_nil))
            (by simp [param_ids, bind_all])
            (fun q hq => named_at hq ▸ hkv)
            (fnKeys_at hk rfl (fnKeys_of (hK.mono fun k hk => by
              simp only [witKeys, List.mem_append]; exact .inl hk)))
          simp only [append_env] at hEy
          obtain ⟨hh, v', rv, B', -, hm⟩ :=
            lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 f0.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ hτ) B _ env' hEy (by envty) f0 (Int.self_le_toNat f0) _
              (by simpa [env_bind] using hf0)
          obtain rfl := holds_true (fun a b h => by (subst h; cases Inox.Lowered.has_primLike rfl hh)) hw0
          rw [vk_primLike_eq rfl rv] at hm
          rw [hx] at hb hw
          obtain ⟨B1, h1⟩ := false_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hRH hGFs hCg hTk n _ _
            body b'' Nw hNw (by ety) hE' hb'' hb (fun p hp' => hw p (.inr (.inr hp')))
              (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
          exact ⟨max (max f0 B') B1, fun f hf =>
            implies_false_of (hm f (by omega)) (h1 f (by omega))⟩
        · cases h
      · next x a A U body τ b'' =>
        split at h
        · next k ka kb hk =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hsk, hτ⟩, hb''⟩ := h
          obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
          obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
          simp only [wits, List.mem_append] at hw
          have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simpa [capture, env_types] using hty) hE hp hbs (fun p hp' => hw p (.inl hp'))
              (fnKeys_of (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk))
          obtain ⟨v, hvs, hvt⟩ := one_param hO hTW hp
          have hvt := Inox.Local.has_type_uncapture hO hTW hvt
          have hkT : witKindT (.SigmaType [.Param a A] U) = some (.tuple [ka, kb]) := by
            rcases (witVar_cases hk).2 with ⟨h, -⟩ | ⟨h, -⟩
            · exact h
            · rw [show baseTy (.SigmaType [.Param a A] U) = .SigmaType [.Param a A] U from rfl,
                witKindW_eq (by simp)] at h
              rw [h] at hsk; cases hsk
          have hkM : moreKind (baseTy (.SigmaType [.Param a A] U)) = some (.tuple [ka, kb]) := by
            simpa [baseTy, moreKind] using hkT
          obtain ⟨v', hkv, hr, -⟩ := (hw (k, v) (.inl (by rw [hvs]; simp [named, hk]))).old
            (noEk_wit hk (by simp [baseTy, hkT]) (by simp [baseTy]) (fnKeys_of (hK.mono fun k hk => by
              simp only [witKeys, List.mem_append]; exact .inl hk)))
          rw [any_witV (moreKind_witV hO hTW hkM hvt) hr] at hkv
          have hL : ∀ Γ0 env0 e t (fl : Int) (w : Value),
              EnvOk G O P S.cmap C S.kinds Cd B Γ0 env0 env' CT → env_types env0 = [] →
              lowersCheck S 1000 Γ0 e t .prim = true →
              feval Gs O Ps fl env0 e = .Ok w →
              (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
                ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β) := by
            intro Γ0 env0 e t fl w hE0 hty0 hc hev
            obtain ⟨hh, v', rv, B', -, hm⟩ :=
              lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fl.toNat
                ((lowers_sound _ 1000).1 _ _ _ _ hc) B env0 env' hE0 (by envty) fl (Int.self_le_toNat fl) _
                hev
            refine ⟨fun a b h => (by subst h; simpa [IsPrim] using has_primLike rfl hh), fun β hβ => ?_⟩
            subst hβ
            rw [vk_primLike_eq rfl rv] at hm
            exact ⟨max fl B', fun f hf => hm f hf⟩
          obtain ⟨B', hg⟩ := sigWit_sound hO hTW hRH hCg.coll hL hE (by ety) hkT hvt hkv hτ
          rw [hx] at hb hw
          obtain ⟨B1, h1⟩ := false_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hRH hGFs
            hCg hTk n _ _ body b'' Nw hNw (by ety) hE' hb'' hb (fun p hp' => hw p (.inr (.inr hp')))
              (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
          exact ⟨max B' B1, fun f hf =>
            implies_false_of (hg f (by omega)) (h1 f (by omega))⟩
        · cases h
      · next x T body bs =>
        split at h
        · next cs hs =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at h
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
          have hL : ∀ Γ0 env0 e t (fl : Int) (w : Value),
              EnvOk G O P S.cmap C S.kinds Cd B Γ0 env0 env' CT ∧ env_types env0 = [] →
              lowersCheck S 1000 Γ0 e t .prim = true →
              feval Gs O Ps fl env0 e = .Ok w →
              (∀ a b, w ≠ .PropV a b) ∧ ∀ β, w = .BoolV β →
                ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β) := by
            intro Γ0 env0 e t fl w ⟨hE0, hty0⟩ hc hev
            obtain ⟨hh, v', rv, B', -, hm⟩ :=
              lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fl.toNat
                ((lowers_sound _ 1000).1 _ _ _ _ hc) B env0 env' hE0 (by envty) fl (Int.self_le_toNat fl) _ hev
            refine ⟨fun a b h => by (subst h; cases Inox.Lowered.has_primLike rfl hh), fun β hβ => ?_⟩
            subst hβ
            rw [vk_primLike_eq rfl rv] at hm
            exact ⟨max fl B', fun f hf => hm f hf⟩
          rcases h with ⟨hkd, hsc⟩ | hsc
          swap
          · obtain ⟨cs', hcs', hsc⟩ := List.any_eq_true.mp hsc
            have hcsG := guardFails_and (bf := []) (fun _ hp => by cases hp) hcs
            obtain hcs : feval_and Gs O Ps _ _ cs' = .Ok (.BoolV false) :=
              (List.mem_cons.mp hcs').elim (fun h => h ▸ hcs) fun h => List.mem_singleton.mp h ▸ hcsG
            simp only [env_types] at hty
            subst hty
            have hE0 : env_types (capture (.Env [] vars) (.Forall [.Param x T] (.BooleanLiteral true))) =
                [] := by simp [capture, env_types]
            rw [hvs] at hp
            have hGood : ∀ k ∈ lookAll x ω,
                (EnvOk G O P S.cmap C S.kinds Cd B (wctx Γ cg [(x, k)] [.Param x T])
                  (.Env [] (.Binding x v :: vars)) env' CT ∧
                  env_types (.Env [] (.Binding x v :: vars)) = []) ∧
                ∀ τ, typedGuardsOk τok (wctx Γ cg [(x, k)] [.Param x T]) [.Param x T] τ = true →
                  ∃ N : Int, ∀ f, N ≤ f →
                    feval_boolA (asmC G O P) G O P f env' τ = .Ok true := by
              intro k hk
              have hmem : (∀ p ∈ named cg [(x, k)] [.Param x T] [v],
                  WitL S.cmap C env' p cg [(x, k)] CT) ∧ FnKeys CT cg [(x, k)] [.Param x T] := by
                have hh := lookAll_head x ω
                cases hl : lookAll x ω with
                | nil => rw [hl] at hk; cases hk
                | cons k0 t =>
                  rw [hl] at hk hh
                  simp only [List.head?_cons] at hh
                  rcases List.mem_cons.mp hk with rfl | hk
                  · have hwv : witVar cg ω x T = witVar cg [(x, k)] x T := by
                      simp [witVar, ← hh, List.lookup]
                    have hn : named cg ω [.Param x T] [v] = named cg [(x, k)] [.Param x T] [v] := by
                      simp only [named, hwv]
                    have hkk : keysOf cg ω [.Param x T] = keysOf cg [(x, k)] [.Param x T] := by
                      simp only [keysOf, hwv]
                    exact ⟨fun p hp' => (hw p (.inl (hn ▸ hp'))).toFalse,
                      fnKeys_of (hK.mono fun k' hk' => by
                        simp only [witKeys, List.mem_append]; exact .inl (hkk ▸ hk'))⟩
                  · exact ⟨fun p hp' => (hw p (.inr (.inl (by
                        simp only [more, hl, List.tail_cons]
                        exact List.mem_flatMap.mpr ⟨k, hk, hp'⟩)))).toFalse,
                      fnKeys_of (hK.mono fun k' hk' => by
                        simp only [witKeys, List.mem_append]
                        refine .inr (.inl ?_)
                        simp only [moreKeys, hl, List.tail_cons]
                        exact List.mem_flatMap.mpr ⟨k, hk, hk'⟩)⟩
              have hbs1 : bind_all (param_ids [.Param x T]) [v] = .Ok [.Binding x v] := by
                simp [param_ids, bind_all]
              have hEk := envOk_wctx (ω := [(x, k)]) hO hTW hCg hE0 hE hp hbs1 hmem.1 hmem.2
              exact ⟨⟨by simpa only [append_env] using hEk, rfl⟩,
                fun τ hτ => typedGuardsOk_true hO hTW hTk hτ hE0 hp hbs1 hEk⟩
            obtain ⟨B', hB'⟩ := splitWits_sound
              (Good := fun Γ0 env0 => EnvOk G O P S.cmap C S.kinds Cd B Γ0 env0 env' CT ∧
                env_types env0 = []) hL _ cs' bs hGood hsc hcs
            exact ⟨B', fun f hf => by rw [fevalA]; exact hB' f hf⟩
          obtain ⟨kd, hkd'⟩ := Option.isSome_iff_exists.mp hkd
          have hks : ∀ k ∈ lookAll x ω, lookup_var (env_vars env') k = .Ok v := by
            intro k hk
            have hh := lookAll_head x ω
            cases hl : lookAll x ω with
            | nil => rw [hl] at hk; cases hk
            | cons k0 t =>
              rw [hl] at hk hh
              simp only [List.head?_cons] at hh
              have hpv := moreKind_witV hO hTW hkd' hvt
              rcases List.mem_cons.mp hk with rfl | hk
              · have hwv : witVar cg ω x T = some (k, kd) := by
                  simp [witVar, ← hh, witKindW_eq (moreKind_adt hkd'), moreKind_of hkd']
                obtain ⟨v', h1, h2, -⟩ := (hw (k, v) (.inl (by simp [named, hwv]))).old
                  (noEk_wit hwv (by simp [moreKind_of hkd']) (moreKind_adt hkd') (fnKeys_of (hK.mono fun k hk => by
                    simp only [witKeys, List.mem_append]; exact .inl hk)))
                rw [any_witV hpv h2] at h1
                exact h1
              · obtain ⟨v', h1, h2, -⟩ :=
                  (hw (k, v) (.inr (.inl (by
                      simp only [more, hl, List.tail_cons]
                      exact List.mem_flatMap.mpr ⟨k, hk, by
                        simp [named, witVar, witKindW_eq (moreKind_adt hkd'), moreKind_of hkd', List.lookup]⟩)))).old
                    ((hK (k, witTy (baseTy T)) (by
                      simp only [witKeys, moreKeys, hl, List.tail_cons, List.mem_append]
                      exact .inr (.inl (List.mem_flatMap.mpr ⟨k, hk, by
                        simp [keysOf, witVar, witKindW_eq (moreKind_adt hkd'), moreKind_of hkd', List.lookup, witKeyTy]⟩)))).2
                      (cg.ek_wit _ (by simp [moreKind_of hkd']) (moreKind_adt hkd')).2)
                rw [any_witV hpv h2] at h1
                exact h1
          have hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
              lookup_var (env_vars env') k = .Ok v →
              EnvOk G O P S.cmap C S.kinds Cd B (wctx Γ {} [(z, k)] [.Param z U])
                (.Env tys (.Binding z v :: vars)) env' CT ∧
                env_types (.Env tys (.Binding z v :: vars)) = [] := by
            intro z k U hU hkv
            have hEz := envOk_wctx (dk := fun _ _ => none) (cg := {}) (ω := [(z, k)])
              (ps := [.Param z U]) (vs := [v]) (bs := [.Binding z v]) (Q := Ps)
              (E := .Env tys vars) hO hTW (witsOk_nil hCg.coll) hty hE
              (hTW.params_cons_up hO hU (hO.params_of_det Oracle.Det.params_nil))
              (by simp [param_ids, bind_all])
              (fun q hq => by
                rw [named_at hq]; exact witL_of_witV hkv (moreKind_witV hO hTW hkd' hvt)) fnKeys_nil
            exact ⟨by simpa only [append_env] using hEz, by ety⟩
          obtain ⟨B', hB'⟩ := split_sound
            (Good := fun Γ0 env0 => EnvOk G O P S.cmap C S.kinds Cd B Γ0 env0 env' CT ∧
              env_types env0 = [])
            hO hTW hRH hL hX (fun k a A U ka kb τ hkT ht hkv hτ => sigWit_sound hO hTW hRH hCg.coll
              (fun Γ0 env0 e t fl w hE0 hty0 => hL Γ0 env0 e t fl w ⟨hE0, hty0⟩) hE (by ety) hkT ht hkv hτ)
            hvt _ cs bs hks hsc hcs
          exact ⟨B', fun f hf => by rw [fevalA]; exact hB' f hf⟩
        · cases h
      · cases h
    · split at h
      · next b'' =>
        obtain ⟨B1, h1⟩ := false_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hRH hGFs hCg hTk n Γ env
          e b'' fuel h0 hty hE h he hw (by simpa [witKeys] using hK)
        exact ⟨B1, fun f hf => implies_false_of (by simp [fevalA]) (h1 f hf)⟩
      · next b'' ms =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨B1, h1⟩ := false_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hRH hGFs hCg hTk n Γ env
          e b'' fuel h0 hty hE h.1 he hw hK
        obtain ⟨v, hev, -⟩ := Inox.Closures.ftruth_vt he
        have hA := heldAssumes_okT hInl hSrc.inl hty hE hev
        obtain ⟨B2, h2⟩ := noFail_false (P := P) (env := env') hO (fun q hq => by
          obtain ⟨⟨Γ', p⟩, hp, hlow⟩ := List.any_eq_true.mp hq
          obtain ⟨env0, f0, hty0, hE0, hf0⟩ := hA _ hp
          obtain ⟨-, v', rv, B', -, hm⟩ :=
            lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 f0.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ hlow) B env0 env' hE0 (by envty) f0 (Int.self_le_toNat f0) _ hf0
          rw [vk_primLike_eq rfl rv] at hm
          exact ⟨_, hm⟩) hGFs.2.2.1 ⟨B1, h1⟩ (fun _ h => absurd h List.not_mem_nil) h.2
        refine ⟨max B1 B2, fun f hf => ?_⟩
        have hm := h2 f (by omega)
        simp only [fevalA] at hm ⊢
        rw [feval_orA, bool_ok.mpr (h1 f (by omega))]
        simpa using hm
      · cases h
    · split at h
      · next x s tps body τ b'' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hτ, hb''⟩ := h
        split at hτ
        · next τi hti =>
          simp only [Bool.and_eq_true] at hτ
          obtain ⟨hpl, hτ⟩ := hτ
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
              feval Gs O Ps f (.Env tys (append_env [.Binding x v] vars)) τi =
                .Ok (.BoolV true) := by
            rw [hPc.1, hPc.2.2] at hti
            cases Ps with
            | Program fns cs ss is eqs ft =>
              rw [hPc.1] at hpl
              exact typIn_true hO hTW hBI hIH (by simp [env_vars, append_env, lookup_var]) hvt
                (fun _ _ hm p hp => LSig.Selects.none (S := S) _
                  (plainFields_mem ((List.all_eq_true.1 hpl) _ hm) hp)) 100 τ τi hti
          have hlow : ∀ Γ0, EnvOk G O P S.cmap C S.kinds Cd B Γ0
              (.Env tys (append_env [.Binding x v] vars)) env' CT →
              lowersCheck S 1000 Γ0 τi τ .prim = true →
              ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true) := by
            intro Γ0 hE0 hc
            obtain ⟨hh, v', rv, B', -, hm⟩ :=
              lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 (max fuel N).toNat
                ((lowers_sound _ 1000).1 _ _ _ _ hc) B _ env' hE0 (by envty) (max fuel N)
                (Int.self_le_toNat _) _ (hτi _ (le_max_right _ _))
            rw [vk_primLike_eq rfl rv] at hm
            exact ⟨max (max fuel N) B', fun f hf => hm f hf⟩
          have hdE : dataWit S s tps = true →
              EnvOk G O P S.cmap C S.kinds Cd B (dataCtx Γ ω x (S.instOf s (erase_all tps)))
                (.Env tys (append_env [.Binding x v] vars)) env' CT := by
            intro hdw
            simp only [dataWit, Bool.and_eq_true] at hdw
            obtain ⟨hds, hcl⟩ := hdw
            have hdw : dataWit S s tps = true := by simp only [dataWit, hds, hcl, Bool.and_self]
            have hv := (hDK s tps _ v hds hcl hvt).1
            have hwv : ∀ {y}, ω.lookup x = some y →
                ∃ k, witVar cg ω x (.ADTType s tps) = some (y, k) := fun hy => by
              cases he : cg.ek (.ADTType s tps) with
              | none => exact ⟨.any, by
                  simp [witVar, hy, witKindW, he, witKindT, ewitKind, baseTy, hcl]⟩
              | some k => exact ⟨k, by simp [witVar, hy, witKindW, he, witFnKind, baseTy]⟩
            refine envOk_dctx hE hv fun y hy => ?_
            obtain ⟨_, hwy⟩ := hwv hy
            exact witL_data (hw (y, v) (.inl (by rw [hvs]; simp [named, hwy])))
              ((hK (y, .ADTType s tps) (by
                simp [witKeys, keysOf, hwy, baseTy, witKeyTy, witKindT, ewitKind, hcl, witTy])).1
                (.inl (.inr ⟨_, _, rfl⟩))) (witInst_eq hdw) hcl hv
          obtain ⟨B', hm⟩ : ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true) := by
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hτ
            rcases hτ with hτ | ⟨hdw, hτ⟩
            · exact hlow _ hE' hτ
            · exact hlow _ (hdE hdw) hτ
          rw [hx] at hb hw
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hb''
          obtain ⟨B1, h1⟩ : ∃ B1 : Int, ∀ f, B1 ≤ f → feval G O P f env' b'' = .Ok (.BoolV false) := by
            rcases hb'' with hb'' | ⟨hdw, hb''⟩
            · exact false_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hRH hGFs hCg hTk n _ _
                body b'' Nw hNw (by ety) hE' hb'' hb (fun p hp' => hw p (.inr (.inr hp')))
                  (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
            · exact false_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hRH hGFs hCg hTk n _ _
                body b'' Nw hNw (by ety) (hdE hdw) hb'' hb (fun p hp' => hw p (.inr (.inr hp')))
                  (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
          exact ⟨max (max fuel B') B1, fun f hf =>
            implies_false_of (hm f (by omega)) (h1 f (by omega))⟩
        · cases hτ
      · cases h
    · split at h
      · next x T body τ b'' =>
        split at h
        · next k kd b0 rs hk hrs =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
          obtain ⟨⟨⟨hne, hlen⟩, hch⟩, hb''⟩ := h
          obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
          obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
          simp only [wits, List.mem_append] at hw
          have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simpa [capture, env_types] using hty) hE hp hbs (fun p hp' => hw p (.inl hp'))
              (fnKeys_of (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk))
          obtain ⟨v, hvs, hvt⟩ := one_param hO hTW hp
          have hvt := Inox.Local.has_type_uncapture hO hTW hvt
          have hkv : WitL S.cmap C env' (k, v) cg ω CT (witInst S cg.dk) :=
            hw (k, v) (.inl (by rw [hvs]; simp [named, hk]))
          obtain ⟨hvI, hparts⟩ := refChain_types hO hTW T b0 rs hrs hvt
          -- each guard eventually holds
          have hpart : ∀ (a : Id × Expr) (g' : Expr), a ∈ rs →
              (truthOk S a.2 && lowersCheck S 1000 (wctx Γ {} [(a.1, k)] [.Param a.1 b0])
                (stripAssumes a.2) g' .prim ||
                gfPredCheck S (wctx Γ {} [(a.1, k)] [.Param a.1 b0]) a.2 g') = true →
              ∃ N, ∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' g' = .Ok true := by
            rintro ⟨y, p⟩ g' ha hc
            obtain ⟨U, hU⟩ := hparts _ ha
            (rw [(hTW.so hO).has_type] at hU <;> try twf)
            simp only [Bool.and_eq_true] at hU
            obtain ⟨-, hvp⟩ := hU
            rw [(hTW.so hO).holds _ _ _ (hTW.wf hvp)] at hvp
            simp only [decide_eq_true_eq, Bool.and_eq_true] at hvp
            obtain ⟨f0, w0, hf0, hw0⟩ := hvp
            have hEy := envOk_wctx (cg := {}) (ω := [(y, k)]) (ps := [.Param y b0]) (vs := [v])
              (bs := [.Binding y v]) (Q := Ps) (E := .Env tys vars) hO hTW (witsOk_nil hCg.coll) hty hE
              (hTW.params_cons_up hO hvI (hO.params_of_det Oracle.Det.params_nil))
              (by simp [param_ids, bind_all])
              (fun q hq => named_at hq ▸ witL_nil hkv (noEk_wit hk
                (by rw [refChainB_base hrs, witKindT_of (witKind_kept (refChainB_kept hrs)).choose_spec]
                    rfl)
                (by
                  rw [refChainB_base hrs]
                  rintro _ _ rfl
                  exact absurd (refChainB_kept hrs) (by simp [keptTy]))
                (fnKeys_of (hK.mono fun k hk => by
                  simp only [witKeys, List.mem_append]; exact .inl hk)))) fnKeys_nil
            simp only [append_env] at hEy
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
            rcases hc with ⟨hph, hτ⟩ | hc
            · obtain ⟨f0, hf0⟩ := hRH.value _ _ hph _ _ hf0
              have hs := stripAssumes_eval p hf0
              obtain ⟨hh, v', rv, B', -, hm⟩ :=
                lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 f0.toNat
                  ((lowers_sound _ 1000).1 _ _ _ _ hτ) B _ env' hEy (by envty) f0
                  (Int.self_le_toNat f0) _ (by simpa [env_bind] using hs)
              obtain rfl := holds_true (fun a b h => by (subst h; cases Inox.Lowered.has_primLike rfl hh)) hw0
              rw [vk_primLike_eq rfl rv] at hm
              exact ⟨max f0 B', fun f hf => by simp [feval_boolA, hm f (by omega)]⟩
            · -- a call that the graph answers by its value in the semantics
              exact gfPred_sound hO hGFs hRH (fun e t kd fl w hct hev => by
                obtain ⟨hh, v', rv, B', -, hm⟩ :=
                  lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fl.toNat
                    ((lowers_sound _ 1000).1 _ _ _ _ hct) B _ env' hEy (by envty) fl
                    (Int.self_le_toNat fl) _ hev
                exact ⟨hh, v', rv, max fl B', fun f hf => hm f hf⟩) hc
                (by simpa [env_bind] using hf0) hw0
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
          obtain ⟨B1, h1⟩ := false_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hRH hGFs hCg hTk n _ _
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
              lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fl.toNat
                ((lowers_sound _ 1000).1 _ _ _ _ hct) B _ env' hE' (by envty) fl
                (Int.self_le_toNat fl) _ hev
            refine ⟨fun a b h => by (subst h; cases Inox.Lowered.has_primLike rfl hh), fun β hβ => ?_⟩
            subst hβ
            rw [vk_primLike_eq rfl rv] at hm
            exact ⟨max fl B', fun f hf => hm f hf⟩)
          hvt h hc
      · cases h
    · split at h
      · next ps body τ b'' =>
        obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
        obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
        simp only [env_types] at hty
        subst hty
        simp only [wits, List.mem_append] at hw
        have hE0 : env_types (capture (.Env [] vars) (.Forall ps (.BooleanLiteral true))) = [] := by
          simp [capture, env_types]
        have hKo : KeysIn CT cg (keysOf cg ω ps) :=
          hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk
        rw [hx] at hb
        obtain ⟨Γ', hΓ, h⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true] at h
        have hE' : EnvOk G O P S.cmap C S.kinds Cd B Γ' (.Env [] (append_env bs vars)) env' CT := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hΓ
          rcases hΓ with rfl | rfl
          · exact envOk_wctx hO hTW hCg hE0 hE hp hbs (fun p hp' => hw p (.inl hp')) (fnKeys_of hKo)
          · exact envOk_wctxD hO hTW hCg hDK hE0 hE hp hbs (fun p hp' => hw p (.inl hp'))
              (fnKeys_of hKo)
        obtain ⟨B', hm⟩ := typedGuardsOk_true hO hTW hTk h.1 hE0 hp hbs hE'
        rw [hx] at hw
        obtain ⟨B1, h1⟩ := false_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hRH hGFs hCg hTk n _ _
          body b'' Nw hNw (by ety) hE' h.2 hb (fun p hp' => hw p (.inr (.inr hp')))
            (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
        exact ⟨max B' B1, fun f hf =>
          implies_false_of (Inox.Lowered.eval_bool_ok (hm f (by omega))) (h1 f (by omega))⟩
      · cases h

end Inox.Joined
