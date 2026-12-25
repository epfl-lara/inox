/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
public import Inox.Scoped
public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Steps of the rule `drop-variables`

A quantifier over parameters that its body doesn't mention holds or fails as its body does, where
the types of the parameters have values (`dropCheck`): each instance of the quantifier is the
body in an environment that only adds the parameters, which the body doesn't read
(`ftruth_avoids`), and there is an instance. Inox's simplifier records the step as `unused` where
the types are among those that `Simplified.inhabited` knows to have values, and as
`drop-variables` otherwise, as for floating-point numbers, which have the value of `+0`.

The body is of a fragment that reads its variables only (`avoids`): literals, arithmetic,
comparisons, equalities, the connectives of Booleans, conditionals, assumptions, operations of
sets and applications; or of any form, lambdas and propositions included, where no parameter is
free in it (`offX`). Closures and propositions keep only the bindings of their free variables, so
such a body has the same result with the parameters bound in front of the environment as without
them (`ftruth_off`). `Steps/DropPart.lean` checks the steps that drop some of the parameters
only.
-/

namespace Inox.Steps.Drop

open Inox.Semantics Inox.Simplified Inox.Lowered

variable {Gs : Graph}

mutual
/-- The expression reads no variable of `X`, and is made of literals, arithmetic, comparisons,
equalities, connectives of Booleans, conditionals, assumptions, bindings, operations of sets,
strings, bit vectors, tuples and constructors, applications and calls. -/
def avoids (X : List Id) : Expr → Bool
  | .Variable x => !X.contains x
  | .IntegerLiteral _ | .BooleanLiteral _ | .FractionLiteral _ _ | .BVLiteral _ _ _
  | .CharLiteral _ | .StringLiteral _ | .UnitLiteral => true
  | .Not a | .UMinus a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _
  | .StringLength a | .BVNot a | .BVToInt a => avoids X a
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .Equals a b | .Implies a b | .Assume a b | .Division a b | .Remainder a b
  | .Modulo a b | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b | .SetIntersection a b
  | .SetDifference a b | .SetAdd a b | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b
  | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .Let _ a b =>
    avoids X a && avoids X b
  | .IfExpr c a b => avoids X c && avoids X a && avoids X b
  | .And es | .Or es | .Tuple es | .FunctionInvocation _ _ es | .UninterpretedCall _ _ es
  | .ADT _ _ es => avoidsL X es
  | .Application f args => avoids X f && avoidsL X args
  | _ => false
/-- `avoids` of each expression. -/
def avoidsL (X : List Id) : List Expr → Bool
  | [] => true
  | e :: es => avoids X e && avoidsL X es
end

theorem avoidsL_mem {X : List Id} : ∀ {es : List Expr} {a : Expr}, avoidsL X es = true →
    a ∈ es → avoids X a = true
  | [], _, _, hm => by simp at hm
  | e :: es, a, h, hm => by
    simp only [avoidsL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact avoidsL_mem h.2 hm

/-- A variable that bindings don't bind has the value that it has without them. -/
theorem lookup_append_out : ∀ (bs vars : List Binding) (x : Id), x ∉ Inox.Scoped.bkeys bs →
    lookup_var (append_env bs vars) x = lookup_var vars x
  | [], _, _, _ => by simp [append_env]
  | .Binding y w :: bs, vars, x, hx => by
    simp only [Inox.Scoped.bkeys, List.mem_cons, not_or] at hx
    simp only [append_env, lookup_var]
    split
    · next hxy => exact absurd hxy hx.1
    · exact lookup_append_out bs vars x hx.2

theorem pow2_pos' : ∀ (k : Nat) (n : Int), n.toNat = k → 0 < pow2 n
  | 0, n, h => by unfold pow2; simp [show n ≤ 0 by omega]
  | k + 1, n, h => by
    have := pow2_pos' k (n - 1) (by omega)
    unfold pow2
    simp [show ¬n ≤ 0 by omega]
    omega

theorem pow2_pos (n : Int) : 0 < pow2 n := pow2_pos' _ n rfl

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}

theorem andA_agree {env1 env2 : Env} : ∀ es : List Expr,
    (∀ a ∈ es, fevalA A G O P n env1 a = fevalA A G O P n env2 a) →
    feval_andA A G O P n env1 es = feval_andA A G O P n env2 es
  | [], _ => by simp only [feval_andA]
  | a :: es, h => by
    simp only [feval_andA, feval_boolA, h a List.mem_cons_self,
      andA_agree es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem orA_agree {env1 env2 : Env} : ∀ es : List Expr,
    (∀ a ∈ es, fevalA A G O P n env1 a = fevalA A G O P n env2 a) →
    feval_orA A G O P n env1 es = feval_orA A G O P n env2 es
  | [], _ => by simp only [feval_orA]
  | a :: es, h => by
    simp only [feval_orA, feval_boolA, h a List.mem_cons_self,
      orA_agree es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem listA_agree {env1 env2 : Env} : ∀ es : List Expr,
    (∀ a ∈ es, fevalA A G O P n env1 a = fevalA A G O P n env2 a) →
    feval_listA A G O P n env1 es = feval_listA A G O P n env2 es
  | [], _ => by simp only [feval_listA]
  | a :: es, h => by
    simp only [feval_listA, h a List.mem_cons_self,
      listA_agree es fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- An expression of `avoids X` has the same result in environments whose variables outside `X`
have the same values. -/
theorem feval_avoids_gen {X : List Id} {tys : List TypeBinding} :
    ∀ e (vs vs' : List Binding), (∀ x, x ∉ X → lookup_var vs x = lookup_var vs' x) →
      avoids X e = true →
        fevalA A G O P n (.Env tys vs) e = fevalA A G O P n (.Env tys vs') e := by
  intro e
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | _ m ih =>
  intro vs vs' h
  cases e with
  | IntegerLiteral _ | BooleanLiteral _ | FractionLiteral _ _ | BVLiteral _ _ _ | CharLiteral _
  | StringLiteral _ | UnitLiteral => intro _; simp only [fevalA]
  | Variable z =>
    intro hp
    have hz : z ∉ X := by simpa [avoids] using hp
    simp only [fevalA, env_vars, h z hz]
  | Not a | UMinus a | IsConstructor a _ | ADTSelector a _ | TupleSelect a _ | StringLength a
  | BVNot a | BVToInt a =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA, feval_boolA, feval_stringA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp]
  | Plus a b | Minus a b | Times a b | LessThan a b | GreaterThan a b | LessEquals a b
  | GreaterEquals a b | Equals a b | Implies a b | Assume a b | Division a b | Remainder a b
  | Modulo a b | ElementOfSet a b | SubsetOf a b | SetUnion a b | SetIntersection a b
  | SetDifference a b | SetAdd a b | StringConcat a b | BVAnd a b | BVOr a b | BVXor a b
  | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, feval_boolA, feval_setA, feval_stringA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl vs vs' h hp.2]
  | Let x a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1]
    split
    · next w _ =>
      simp only [env_bind]
      exact ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl _ _ (fun y hy => by
        simp only [lookup_var]
        split
        · rfl
        · exact h y hy) hp.2
    · rfl
    · rfl
  | IfExpr c a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, feval_boolA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) c rfl vs vs' h hp.1.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1.2,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl vs vs' h hp.2]
  | And es =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA]
    exact andA_agree es fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl vs vs' h (avoidsL_mem hp ha)
  | Or es =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA]
    exact orA_agree es fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl vs vs' h (avoidsL_mem hp ha)
  | Tuple es | FunctionInvocation _ _ es | UninterpretedCall _ _ es =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA, env_types,
      listA_agree es fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
        a rfl vs vs' h (avoidsL_mem hp ha)]
  | ADT c tps es =>
    intro hp
    simp only [avoids] at hp
    have hc : ∀ vals, fconstructA A G O P n (.Env tys vs) c tps vals =
        fconstructA A G O P n (.Env tys vs') c tps vals := by
      intro vals
      unfold fconstructA
      simp only [env_types]
    simp only [fevalA, hc,
      listA_agree es fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
        a rfl vs vs' h (avoidsL_mem hp ha)]
  | Application f args =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, ih _ (by subst hn; first | (simp; done) | (simp; omega)) f rfl vs vs' h hp.1,
      listA_agree args fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
        a rfl vs vs' h (avoidsL_mem hp.2 ha)]
  | _ => intro hp; simp [avoids] at hp

theorem feval_avoids {X : List Id} {tys : List TypeBinding} {vs vs' : List Binding}
    (h : ∀ x, x ∉ X → lookup_var vs x = lookup_var vs' x) :
    ∀ e, avoids X e = true → fevalA A G O P n (.Env tys vs) e = fevalA A G O P n (.Env tys vs') e :=
  fun e hp => feval_avoids_gen e vs vs' h hp

/-- An expression of `avoids X` holds or fails alike in environments whose variables outside `X`
have the same values. -/
theorem ftruth_avoids {X : List Id} {tys : List TypeBinding} {vs vs' : List Binding}
    (h : ∀ x, x ∉ X → lookup_var vs x = lookup_var vs' x) {e : Expr} (hp : avoids X e = true) :
    ftruthA A G O P n (.Env tys vs) e = ftruthA A G O P n (.Env tys vs') e := by
  have hf : Inox.FMono.propForm e = false := by
    cases e <;> simp_all [avoids, Inox.FMono.propForm]
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf, Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf,
    feval_avoids h e hp]

end

mutual
/-- Helper predicate checking whether a single type has a provably valid value under `O.Sound`. -/
def inhabTy : Ty → Bool
  | .UnitType => true
  | .CharType => true
  | .RealType => true
  | .StringType => true
  | .RoundingModeType => true
  | .BVType _ _ => true
  | .FPType _ _ => true
  | .SetType _ => true
  | .BagType _ => true
  | .MapType _ w => inhabTy w
  | .TupleType ts => inhabTys ts
  | .SigmaType ps tb => inhab ps && inhabTy tb
  | T => (witness T).isSome

def inhabTys : List Ty → Bool
  | [] => true
  | t :: ts => inhabTy t && inhabTys ts

/-- The types of the parameters have values: those of `Simplified.inhabited`, floating-point
numbers, primitive types (`Unit`, `Char`, `Real`, `String`, `BV`, `RoundingMode`), empty sets and
bags, maps with inhabited codomain, tuples, and sigmas. -/
def inhab : List Param → Bool
  | [] => true
  | .Param _ T :: ps => inhabTy T && inhab ps
end

section
variable {O : Oracle} {P : Program}

theorem fp_typed (hO : O.Sound) (e s : Int) (env : Env) :
    O.Det (.has_type P env (.FPV e s 0) (.FPType e s)) true :=
  have _ := hO
  Oracle.Det.leaf fun _ _ => by
    simp [Oracle.rhsWith, prim_has_type, fp_canonical, fp_nan, fp_frac, pow2_pos]

theorem real_typed (hO : O.Sound) (env : Env) :
    O.Det (.has_type P env (.RealV 0 1) .RealType) true :=
  have _ := hO
  Oracle.Det.leaf fun _ _ => by
    have ha : abs (0 : Int) = 0 := by decide
    have hg1 : gcd (1 : Int) 0 = 1 := by unfold gcd; simp
    have hg : gcd (0 : Int) 1 = 1 := by unfold gcd; simp [hg1]
    simp [Oracle.rhsWith, prim_has_type, ha, hg]

theorem bv_typed (hO : O.Sound) (s : Bool) (w : Int) (env : Env) :
    O.Det (.has_type P env (.BVV s w 0) (.BVType s w)) true :=
  have _ := hO
  Oracle.Det.leaf fun _ _ => by
    simp [Oracle.rhsWith, prim_has_type, pow2_pos]

open Classical in
theorem set_typed (hO : O.Sound) (u : Ty) (env : Env) :
    O.Det (.has_type P env (.SetV (O.resolve (env_types env) u) []) (.SetType u)) true :=
  have _ := hO
  Oracle.Det.step fun qa hqa => by
    have h0 : O.Det (.all_have_type P env [] u) true := Oracle.Det.leaf fun _ _ => rfl
    have hdis : ∃ fuel : Int, decide (distinct_values O P fuel [] = .Ok true) = true :=
      ⟨0, by simp [distinct_values]⟩
    simp only [Oracle.rhsWith, hqa _ _ h0, decide_eq_true hdis, decide_true, Bool.and_self]

open Classical in
theorem bag_typed (hO : O.Sound) (u : Ty) (env : Env) :
    O.Det (.has_type P env (.BagV (O.resolve (env_types env) u) []) (.BagType u)) true :=
  have _ := hO
  Oracle.Det.step fun qa hqa => by
    have h0 : O.Det (.bag_has_type P env [] u) true := Oracle.Det.leaf fun _ _ => rfl
    have hdis : ∃ fuel : Int,
        decide (distinct_values O P fuel (bag_elems []) = .Ok true) = true :=
      ⟨0, by simp [bag_elems, distinct_values]⟩
    simp only [Oracle.rhsWith, hqa _ _ h0, decide_eq_true hdis, decide_true, Bool.and_self]

open Classical in
theorem map_typed (hO : O.Sound) (u w : Ty) (d : Value) (env : Env)
    (hd : O.Det (.has_type P env d w) true) :
    O.Det (.has_type P env (.MapV (O.resolve (env_types env) u)
      (O.resolve (env_types env) w) [] d) (.MapType u w)) true :=
  have _ := hO
  Oracle.Det.step fun qa hqa => by
    have h0 : O.Det (.map_has_type P env [] u w) true := Oracle.Det.leaf fun _ _ => rfl
    have hdis : ∃ fuel : Int,
        decide (distinct_values O P fuel (map_keys []) = .Ok true) = true :=
      ⟨0, by simp [map_keys, distinct_values]⟩
    simp only [Oracle.rhsWith, hqa _ _ hd, hqa _ _ h0, decide_eq_true hdis, decide_true,
      Bool.and_self]

mutual
theorem inhabTy_det (hO : O.Sound) : ∀ (T : Ty), inhabTy T = true →
    ∀ env, ∃ v, O.Det (.has_type P env v T) true
  | .UnitType, _, _ => ⟨.UnitV, Oracle.Det.leaf fun _ _ => rfl⟩
  | .CharType, _, _ => ⟨.CharV 0, Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type]⟩
  | .RealType, _, env => ⟨.RealV 0 1, real_typed hO env⟩
  | .StringType, _, _ => ⟨.StringV [], Oracle.Det.leaf fun _ _ => rfl⟩
  | .RoundingModeType, _, _ => ⟨.RoundingModeV .RNE, Oracle.Det.leaf fun _ _ => rfl⟩
  | .BVType s w, _, env => ⟨.BVV s w 0, bv_typed hO s w env⟩
  | .FPType e s, _, env => ⟨.FPV e s 0, fp_typed hO e s env⟩
  | .SetType u, _, env => ⟨_, set_typed hO u env⟩
  | .BagType u, _, env => ⟨_, bag_typed hO u env⟩
  | .MapType u w, h, env => by
    simp only [inhabTy] at h
    obtain ⟨d, hd⟩ := inhabTy_det hO w h env
    exact ⟨_, map_typed hO u w d env hd⟩
  | .TupleType ts, h, env => by
    simp only [inhabTy] at h
    obtain ⟨vs, hvs⟩ := inhabTys_det hO ts h env
    exact ⟨.TupleV vs, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hvs]⟩
  | .SigmaType ps tb, h, env => by
    simp only [inhabTy, Bool.and_eq_true] at h
    obtain ⟨vs, hvs⟩ := inhabSigma_det hO ps tb h.1 h.2 env
    exact ⟨.TupleV vs, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hvs]⟩
  | .IntegerType, h, env | .BooleanType, h, env | .TypeParameter _, h, env
  | .FunctionType _ _, h, env | .ADTType _ _, h, env | .RefinementType _ _ _, h, env
  | .PropType, h, env | .PiType _ _, h, env => by
    simp only [inhabTy] at h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨v, hv⟩ := witness_typed (P := P) hO hw (env_types env)
    exact ⟨v, hv env rfl⟩
termination_by T _ _ => sizeOf T
decreasing_by
  all_goals simp_wf
  omega

theorem inhabTys_det (hO : O.Sound) : ∀ (ts : List Ty), inhabTys ts = true →
    ∀ env, ∃ vs, O.Det (.have_types P env vs ts) true
  | [], _, _ => ⟨[], Oracle.Det.leaf fun _ _ => rfl⟩
  | t :: ts, h, env => by
    simp only [inhabTys, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := inhabTy_det hO t h.1 env
    obtain ⟨vs, hvs⟩ := inhabTys_det hO ts h.2 env
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩
termination_by ts _ _ => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

theorem inhabSigma_det (hO : O.Sound) : ∀ (ps : List Param) (tb : Ty),
    inhab ps = true → inhabTy tb = true → ∀ env,
    ∃ vs, O.Det (.sigma_has_type P env vs ps tb) true
  | [], tb, _, hto, env => by
    obtain ⟨v, hv⟩ := inhabTy_det hO tb hto env
    exact ⟨[v], Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hv]⟩
  | .Param x T :: ps, tb, hps, hto, env => by
    simp only [inhab, Bool.and_eq_true] at hps
    obtain ⟨v, hv⟩ := inhabTy_det hO T hps.1 env
    obtain ⟨vs, hvs⟩ := inhabSigma_det hO ps tb hps.2 hto (env_bind env x v)
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩
termination_by ps tb _ _ _ => sizeOf ps + sizeOf tb
decreasing_by
  all_goals simp_wf
  all_goals omega
end

/-- Parameters of `inhab` have values of their types. -/
theorem inhab_vals_det (hO : O.Sound) : ∀ (ps : List Param), inhab ps = true →
    ∀ env, ∃ vs, O.Det (.params_have_types P env vs ps) true
  | [], _, env => ⟨[], Oracle.Det.leaf fun _ _ => rfl⟩
  | .Param x T :: ps, h, env => by
    simp only [inhab, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := inhabTy_det (P := P) hO T h.1 env
    obtain ⟨vs, hvs⟩ := inhab_vals_det hO ps h.2 (env_bind env x v)
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩

theorem inhab_vals (hO : O.Sound) (ps : List Param) (h : inhab ps = true) (env : Env) :
    ∃ vs, O.params_have_types P env vs ps = true :=
  let ⟨vs, hvs⟩ := inhab_vals_det (P := P) hO ps h env; ⟨vs, hO.det hvs⟩

end

/-! ## Bodies of any form that read none of the variables

Closures and propositions keep only the bindings of their free variables, so an expression of any
form in which no variable of `X` is free has the same result in an environment with bindings of
`X` in front (`ftruth_off`): the two environments keep the same bindings for it. -/

/-- No variable of `X` is free in the expression. -/
def offX (X : List Id) (e : Expr) : Bool := X.all fun x => !occurs_free x e

theorem tr_skip {p : Id → Bool} : ∀ (bs : List Binding) (s : List Id) (l : List Binding),
    (∀ x ∈ Inox.Scoped.bkeys bs, p x = false) → Inox.Local.tr p s (bs ++ l) = Inox.Local.tr p s l
  | [], _, _, _ => rfl
  | .Binding y v :: bs, s, l, h => by
    have hy : p y = false := h y (by simp [Inox.Scoped.bkeys])
    simp only [List.cons_append, Inox.Local.tr, hy, Bool.false_eq_true, false_and, ite_false]
    rw [tr_skip bs (y :: s) l (fun x hx => h x (by simp [Inox.Scoped.bkeys, hx]))]
    refine Inox.Local.tr_seen l fun z hz => ?_
    have hne : z ≠ y := by intro e; subst e; rw [hy] at hz; cases hz
    rw [Inox.Local.mem_id_cons]; simp [hne]

/-- Bindings of variables of `X` in front of an environment keep the same bindings for an
expression in which none of them is free. -/
theorem agree_off {X : List Id} {e : Expr} (h : offX X e = true) (bs vars : List Binding)
    (hk : ∀ x ∈ Inox.Scoped.bkeys bs, x ∈ X) : Inox.Local.Agree e (append_env bs vars) vars := by
  refine Inox.Local.Agree.of_trim ?_
  rw [Inox.Local.trim_eq, Inox.Local.trim_eq, Inox.FLocal.append_env_eq]
  refine tr_skip bs [] vars fun x hx => ?_
  have := List.all_eq_true.mp h x (hk x hx)
  simpa using this

/-- A binding of a variable that `p` doesn't take, after other bindings, keeps the same bindings
for `p`. -/
theorem tr_mid {p : Id → Bool} {z : Id} {w : Value} (hz : p z = false) :
    ∀ (B1 : List Binding) (s : List Id) (l : List Binding),
      Inox.Local.tr p s (B1 ++ .Binding z w :: l) = Inox.Local.tr p s (B1 ++ l)
  | [], s, l => tr_skip [.Binding z w] s l (by simp [Inox.Scoped.bkeys, hz])
  | .Binding y v :: B1, s, l => by simp only [List.cons_append, Inox.Local.tr, tr_mid hz B1 (y :: s) l]

/-- An expression in which `z` is not free holds or fails alike with a binding of `z` among the
bindings of the environment. -/
theorem feval_off_mid {z : Id} {e : Expr} (h : occurs_free z e = false) {tys : List TypeBinding}
    (B1 l : List Binding) (w : Value) (n : Int) :
    feval G O P n (.Env tys (append_env B1 (.Binding z w :: l))) e =
      feval G O P n (.Env tys (append_env B1 l)) e := by
  refine (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 e (Nat.lt_succ_self _) n tys _ _ ?_
  refine Inox.Local.Agree.of_trim ?_
  rw [Inox.Local.trim_eq, Inox.Local.trim_eq, Inox.FLocal.append_env_eq, Inox.FLocal.append_env_eq]
  exact tr_mid h B1 [] l

theorem ftruth_off_mid {z : Id} {e : Expr} (h : occurs_free z e = false) {tys : List TypeBinding}
    (B1 l : List Binding) (w : Value) (n : Int) :
    ftruth G O P n (.Env tys (append_env B1 (.Binding z w :: l))) e =
      ftruth G O P n (.Env tys (append_env B1 l)) e := by
  refine (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 e (Nat.lt_succ_self _) n tys _ _ ?_
  refine Inox.Local.Agree.of_trim ?_
  rw [Inox.Local.trim_eq, Inox.Local.trim_eq, Inox.FLocal.append_env_eq, Inox.FLocal.append_env_eq]
  exact tr_mid h B1 [] l

/-- An expression in which no variable of `X` is free holds or fails alike with bindings of `X`
in front of the environment. -/
theorem ftruth_off {X : List Id} {e : Expr} (h : offX X e = true) {tys : List TypeBinding}
    (bs vars : List Binding) (hk : ∀ x ∈ Inox.Scoped.bkeys bs, x ∈ X) (n : Int) :
    ftruth G O P n (.Env tys (append_env bs vars)) e = ftruth G O P n (.Env tys vars) e :=
  (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 e (Nat.lt_succ_self _) n tys _ _
    (agree_off h bs vars hk)

/-- `drop-variables`: a quantifier over parameters whose types have values, of a body that doesn't
read them, is its body. Where the functions are partial, the quantifier holds where its body is
stuck while the body doesn't, so Inox keeps it, and so does the checker (`TruthCheck.total`). -/
def dropCheck (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Forall ps b => exprEq 1000 b t' && (avoids (param_ids ps) b || offX (param_ids ps) b) &&
    inhab ps
  | _ => false

theorem dropCheck_sound {O : Oracle} {P : Program} (hO : O.Sound) (hpf : partialFns P = false)
    {Fs : List Fact}
    {t t' : Expr} (h : dropCheck Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth Gs O P fuel env t = .Ok r → ∃ m, ftruth Gs O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold dropCheck at h
  split at h
  · next ps b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hb, hav⟩, hin⟩ := h
    rw [← exprEq_eq _ _ _ hb]
    rw [Inox.FMono.ftruth_forall] at ht
    have key : ∀ vs m, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps
        = true → ftinstance Gs O P m env ps vs b = ftruth Gs O P m env b := by
      intro vs m hvs
      obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
        (by rw [param_ids_length]; exact params_length hO hvs)
      cases env with
      | Env tys vars =>
      simp only [ftinstanceA, hbs]
      rcases Bool.or_eq_true_iff.mp hav with hav | hav
      · exact ftruth_avoids (fun x hx => lookup_append_out bs vars x
          (by rw [Inox.Scoped.bind_all_keys hbs]; exact hx)) hav
      · exact ftruth_off hav bs vars (fun x hx => by rwa [Inox.Scoped.bind_all_keys hbs] at hx) m
    cases r with
    | false =>
      obtain ⟨vs, -, hvs, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 ht
      exact ⟨m, (key vs m hvs) ▸ hm⟩
    | true =>
      have hall := (Inox.FLocal.asmC_true_iff_total hO hpf).1 ht
      obtain ⟨vs, hvs⟩ := inhab_vals hO ps hin (capture env (.Forall ps (.BooleanLiteral true)))
      obtain ⟨m, hm⟩ := hall vs fun _ => hvs
      exact ⟨m, (key vs m hvs) ▸ hm⟩
  · cases h

end Inox.Steps.Drop
