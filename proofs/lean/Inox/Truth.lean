/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FMono

/-!
# The truth of propositions, in a graph

Evaluation doesn't look inside a proposition: a quantifier or a connective of propositions
evaluates to a value that holds its term and its environment (`PropV`), in `feval` as in `eval`.
Whether a proposition holds or fails is a separate layer, which the semantics gives as the
questions `prop-holds` and `prop-fails` of the oracle, about `eval`. This file gives the same
layer about `feval`, the evaluation in a graph of the functions without equations, as an
inductive relation: `Truth G O P r i` says that the item `i`, a value or an expression in an
environment, holds (`r = true`) or fails (`r = false`).

An expression holds or fails when it has a value, with some fuel, that does. A Boolean holds
when it is `true` and fails when it is `false`. A quantifier holds when its body does for all
the values of the types of its parameters, and fails when its body does for some. A negation
holds when its operand fails, and the connectives read their operands in order, as in the
semantics. Nothing is said of an item that neither holds nor fails: an expression without a
value, or a quantifier whose body has no value for some values and holds for the others.

The typing of the parameters of a quantifier is the oracle's, and the relation only speaks of
quantifiers whose typing questions are well-founded, as the oracle is only sound on those.
-/

namespace Inox.Semantics

/-- What holds or fails: a value, or an expression in an environment. -/
inductive Item where
  | val (v : Value)
  | exp (env : Env) (e : Expr)

/-- `Truth G O P r i`: the item `i` holds (`r = true`) or fails (`r = false`), in the graph
`G`. -/
inductive Truth (G : Graph) (O : Oracle) (P : Program) : Bool → Item → Prop where
  | exp {r : Bool} {env : Env} {e : Expr} (n : Int) (v : Value)
      (h : feval G O P n env e = .Ok v) (t : Truth G O P r (.val v)) :
      Truth G O P r (.exp env e)
  | bool (b : Bool) : Truth G O P b (.val (.BoolV b))
  | forallT {tys : List TypeBinding} {vars : List Binding} {ps : List Param} {body : Expr}
      (hw : ∀ vs, O.WF (.params_have_types P (.Env tys vars) vs ps))
      (hb : ∀ vs, O.params_have_types P (.Env tys vars) vs ps = true →
        ∃ bs, bind_all (param_ids ps) vs = .Ok bs)
      (h : ∀ vs bs, O.params_have_types P (.Env tys vars) vs ps = true →
        bind_all (param_ids ps) vs = .Ok bs →
        Truth G O P true (.exp (.Env tys (append_env bs vars)) body)) :
      Truth G O P true (.val (.PropV (.Forall ps body) (.Env tys vars)))
  | forallF {tys : List TypeBinding} {vars : List Binding} {ps : List Param} {body : Expr}
      (hw : ∀ vs, O.WF (.params_have_types P (.Env tys vars) vs ps))
      (vs : List Value) (bs : List Binding)
      (ht : O.params_have_types P (.Env tys vars) vs ps = true)
      (hbs : bind_all (param_ids ps) vs = .Ok bs)
      (h : Truth G O P false (.exp (.Env tys (append_env bs vars)) body)) :
      Truth G O P false (.val (.PropV (.Forall ps body) (.Env tys vars)))
  | not {r : Bool} {env : Env} {a : Expr} (h : Truth G O P (!r) (.exp env a)) :
      Truth G O P r (.val (.PropV (.PropNot a) env))
  | andT {env : Env} {es : List Expr} (h : ∀ e ∈ es, Truth G O P true (.exp env e)) :
      Truth G O P true (.val (.PropV (.PropAnd es) env))
  | andF {env : Env} {es : List Expr} (pre : List Expr) (e : Expr) (post : List Expr)
      (hes : es = pre ++ e :: post)
      (hp : ∀ x ∈ pre, Truth G O P true (.exp env x)) (h : Truth G O P false (.exp env e)) :
      Truth G O P false (.val (.PropV (.PropAnd es) env))
  | orT {env : Env} {es : List Expr} (pre : List Expr) (e : Expr) (post : List Expr)
      (hes : es = pre ++ e :: post)
      (hp : ∀ x ∈ pre, Truth G O P false (.exp env x)) (h : Truth G O P true (.exp env e)) :
      Truth G O P true (.val (.PropV (.PropOr es) env))
  | orF {env : Env} {es : List Expr} (h : ∀ e ∈ es, Truth G O P false (.exp env e)) :
      Truth G O P false (.val (.PropV (.PropOr es) env))
  | impL {env : Env} {l r : Expr} (h : Truth G O P false (.exp env l)) :
      Truth G O P true (.val (.PropV (.PropImplies l r) env))
  | impR {b : Bool} {env : Env} {l r : Expr} (hl : Truth G O P true (.exp env l))
      (hr : Truth G O P b (.exp env r)) :
      Truth G O P b (.val (.PropV (.PropImplies l r) env))
  | equals {a b : Bool} {env : Env} {l r : Expr} (hl : Truth G O P a (.exp env l))
      (hr : Truth G O P b (.exp env r)) :
      Truth G O P (a == b) (.val (.PropV (.PropEquals l r) env))
  | ite {c b : Bool} {env : Env} {cond thenn elze : Expr}
      (hc : Truth G O P c (.exp env cond))
      (h : Truth G O P b (.exp env (if c then thenn else elze))) :
      Truth G O P b (.val (.PropV (.PropIf cond thenn elze) env))

/-- The expression holds, in the graph `G`. -/
abbrev FHolds (G : Graph) (O : Oracle) (P : Program) (env : Env) (e : Expr) : Prop :=
  Truth G O P true (.exp env e)

/-- The expression fails, in the graph `G`. -/
abbrev FFails (G : Graph) (O : Oracle) (P : Program) (env : Env) (e : Expr) : Prop :=
  Truth G O P false (.exp env e)

namespace Truth
variable {G : Graph} {O : Oracle} {P : Program}

/-- An expression has one value, whatever the fuel. -/
theorem feval_unique (hO : O.Sound) {n m : Int} {env : Env} {e : Expr} {v v' : Value}
    (h : feval G O P n env e = .Ok v) (h' : feval G O P m env e = .Ok v') : v = v' := by
  rcases Int.le_total n m with hnm | hnm
  · have := (Inox.FMono.feval_mono_all hO hnm e env).ok h; rw [h'] at this; cases this; rfl
  · have := (Inox.FMono.feval_mono_all hO hnm e env).ok h'; rw [h] at this; cases this; rfl

/-- A Boolean expression that evaluates to `b` holds when `b` is `true` and fails otherwise. -/
theorem of_bool {n : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval G O P n env e = .Ok (.BoolV b)) : Truth G O P b (.exp env e) :=
  .exp n _ h (.bool b)

/-- The value of an expression that holds or fails does too. -/
theorem val_of_exp (hO : O.Sound) {r : Bool} {env : Env} {e : Expr}
    (h : Truth G O P r (.exp env e)) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) : Truth G O P r (.val v) := by
  cases h with
  | exp m w hw t => rw [feval_unique hO hv hw]; exact t

/-- A Boolean holds only when it is `true`, and fails only when it is `false`. -/
theorem bool_inv {r b : Bool} (h : Truth G O P r (.val (.BoolV b))) : r = b := by
  cases h; rfl

/-- A quantifier that holds or fails evaluates to itself, and so does its value. -/
theorem forall_val {r : Bool} {env : Env} {ps : List Param} {body : Expr}
    (h : Truth G O P r (.exp env (.Forall ps body))) :
    Truth G O P r (.val (.PropV (.Forall ps body) env)) := by
  cases h with
  | exp n v hv t => rw [fevalA] at hv; cases hv; exact t

/-- A quantifier holds or fails as a value does. -/
theorem forall_exp {r : Bool} {env : Env} {ps : List Param} {body : Expr}
    (h : Truth G O P r (.val (.PropV (.Forall ps body) env))) :
    Truth G O P r (.exp env (.Forall ps body)) :=
  .exp 0 _ (by rw [fevalA]) h

/-- What a quantifier that holds or fails says of its body: the questions of the types of its
parameters are well-founded, and it fails with values of these types for which its body fails,
or holds with its body holding for all of them. -/
theorem forall_inv {r : Bool} {tys : List TypeBinding} {vars : List Binding} {ps : List Param}
    {body : Expr} (h : Truth G O P r (.exp (.Env tys vars) (.Forall ps body))) :
    (∀ vs, O.WF (.params_have_types P (.Env tys vars) vs ps)) ∧
    ((r = false ∧ ∃ vs bs, O.params_have_types P (.Env tys vars) vs ps = true ∧
        bind_all (param_ids ps) vs = .Ok bs ∧
        Truth G O P false (.exp (.Env tys (append_env bs vars)) body)) ∨
      (r = true ∧ ∀ vs, O.params_have_types P (.Env tys vars) vs ps = true →
        ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧
          Truth G O P true (.exp (.Env tys (append_env bs vars)) body))) := by
  cases forall_val h with
  | forallT hw hb ha =>
    exact ⟨hw, .inr ⟨rfl, fun vs ht => let ⟨bs, e⟩ := hb vs ht; ⟨bs, e, ha vs bs ht e⟩⟩⟩
  | forallF hw vs bs ht hbs hf => exact ⟨hw, .inl ⟨rfl, vs, bs, ht, hbs, hf⟩⟩

/-- An expression whose values are Booleans evaluates to `true` when it holds and to `false`
when it fails. -/
theorem to_bool {r : Bool} {env : Env} {e : Expr} (h : Truth G O P r (.exp env e))
    (hb : ∀ n v, feval G O P n env e = .Ok v → ∃ b, v = .BoolV b) :
    ∃ n, feval G O P n env e = .Ok (.BoolV r) := by
  cases h with
  | exp n v hv t =>
    obtain ⟨b, rfl⟩ := hb n v hv
    cases bool_inv t
    exact ⟨n, hv⟩

/-- No item both holds and fails. -/
theorem det (hO : O.Sound) {r : Bool} {i : Item} (h : Truth G O P r i) :
    ∀ {r' : Bool}, Truth G O P r' i → r = r' := by
  induction h with
  | exp n v hv _ ih => intro r' h'; exact ih (val_of_exp hO h' hv)
  | bool b => intro r' h'; exact (bool_inv h').symm
  | forallT hw hb h ih =>
    intro r' h'
    cases h' with
    | forallT => rfl
    | forallF _ vs bs ht hbs hf => exact ih vs bs ht hbs hf
  | forallF hw vs bs ht hbs h ih =>
    intro r' h'
    cases h' with
    | forallF => rfl
    | forallT _ _ ha => exact ih (ha vs bs ht hbs)
  | @not r env a h ih =>
    intro r' h'
    cases h' with
    | not h2 => have := ih h2; cases r <;> cases r' <;> simp_all
  | andT h ih =>
    intro r' h'
    cases h' with
    | andT => rfl
    | andF pre e post hes _ hf => exact ih e (by rw [hes]; simp) hf
  | andF pre e post hes hp h ihp ih =>
    intro r' h'
    cases h' with
    | andF => rfl
    | andT ha => exact ih (ha e (by rw [hes]; simp))
  | orT pre e post hes hp h ihp ih =>
    intro r' h'
    cases h' with
    | orT => rfl
    | orF ha => exact ih (ha e (by rw [hes]; simp))
  | orF h ih =>
    intro r' h'
    cases h' with
    | orF => rfl
    | orT pre e post hes _ hf => exact ih e (by rw [hes]; simp) hf
  | impL h ih =>
    intro r' h'
    cases h' with
    | impL => rfl
    | impR hl hr => exact absurd (ih hl) (by decide)
  | impR hl hr ihl ihr =>
    intro r' h'
    cases h' with
    | impL h2 => exact absurd (ihl h2) (by decide)
    | impR _ hr2 => exact ihr hr2
  | equals hl hr ihl ihr =>
    intro r' h'
    cases h' with
    | equals hl2 hr2 => rw [ihl hl2, ihr hr2]
  | ite hc h ihc ih =>
    intro r' h'
    cases h' with
    | ite hc2 h2 => cases ihc hc2; exact ih h2

end Truth

end Inox.Semantics
