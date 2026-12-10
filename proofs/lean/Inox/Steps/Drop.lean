/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Simplified
import Inox.Scoped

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
sets and applications. A step that
drops some of the parameters only is not checked.
-/

namespace Inox.Steps.Drop

open Inox.Semantics Inox.Simplified Inox.Lowered

mutual
/-- The expression reads no variable of `X`, and is made of literals, arithmetic, comparisons,
equalities, connectives of Booleans, conditionals, assumptions, operations of sets and
applications. -/
def avoids (X : List Id) : Expr → Bool
  | .Variable x => !X.contains x
  | .IntegerLiteral _ | .BooleanLiteral _ | .FractionLiteral _ _ | .BVLiteral _ _ _
  | .CharLiteral _ | .StringLiteral _ => true
  | .Not a | .UMinus a => avoids X a
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .Equals a b | .Implies a b | .Assume a b | .Division a b | .Remainder a b
  | .Modulo a b | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b | .SetIntersection a b
  | .SetDifference a b | .SetAdd a b => avoids X a && avoids X b
  | .IfExpr c a b => avoids X c && avoids X a && avoids X b
  | .And es | .Or es => avoidsL X es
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
theorem feval_avoids {X : List Id} {tys : List TypeBinding} {vs vs' : List Binding}
    (h : ∀ x, x ∉ X → lookup_var vs x = lookup_var vs' x) :
    ∀ e, avoids X e = true → fevalA A G O P n (.Env tys vs) e = fevalA A G O P n (.Env tys vs') e := by
  intro e
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | _ m ih =>
  cases e with
  | IntegerLiteral _ | BooleanLiteral _ | FractionLiteral _ _ | BVLiteral _ _ _ | CharLiteral _
  | StringLiteral _ => intro _; simp only [fevalA]
  | Variable z =>
    intro hp
    have hz : z ∉ X := by simpa [avoids] using hp
    simp only [fevalA, env_vars, h z hz]
  | Not a | UMinus a =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA, feval_boolA, ih _ (by subst hn; simp) a rfl hp]
  | Plus a b | Minus a b | Times a b | LessThan a b | GreaterThan a b | LessEquals a b
  | GreaterEquals a b | Equals a b | Implies a b | Assume a b | Division a b | Remainder a b
  | Modulo a b | ElementOfSet a b | SubsetOf a b | SetUnion a b | SetIntersection a b
  | SetDifference a b | SetAdd a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, feval_boolA, feval_setA, ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl hp.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl hp.2]
  | IfExpr c a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, feval_boolA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) c rfl hp.1.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl hp.1.2,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl hp.2]
  | And es =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA]
    exact andA_agree es fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl (avoidsL_mem hp ha)
  | Or es =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA]
    exact orA_agree es fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl (avoidsL_mem hp ha)
  | Application f args =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, ih _ (by subst hn; first | (simp; done) | (simp; omega)) f rfl hp.1,
      listA_agree args fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
        a rfl (avoidsL_mem hp.2 ha)]
  | _ => intro hp; simp [avoids] at hp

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

/-- The types of the parameters have values: those of `Simplified.inhabited`, and the
floating-point numbers. -/
def inhab : List Param → Bool
  | [] => true
  | .Param _ T :: ps =>
    ((witness T).isSome || match T with | .FPType _ _ => true | _ => false) && inhab ps

section
variable {O : Oracle} {P : Program}

theorem fp_typed (hO : O.Sound) (e s : Int) (env : Env) :
    O.Det (.has_type P env (.FPV e s 0) (.FPType e s)) true :=
  have _ := hO
  Oracle.Det.leaf fun _ _ => by
    simp [Oracle.rhsWith, prim_has_type, fp_canonical, fp_nan, fp_frac, pow2_pos]

/-- Parameters of `inhab` have values of their types. -/
theorem inhab_vals_det (hO : O.Sound) : ∀ (ps : List Param), inhab ps = true →
    ∀ env, ∃ vs, O.Det (.params_have_types P env vs ps) true
  | [], _, env => ⟨[], Oracle.Det.leaf fun _ _ => rfl⟩
  | .Param x T :: ps, h, env => by
    simp only [inhab, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hT, hps⟩ := h
    obtain ⟨v, hv⟩ : ∃ v, O.Det (.has_type P env v T) true := by
      rcases hT with hw | hfp
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hw
        obtain ⟨v, _, hv⟩ := witness_typed (P := P) hO hw 0 env
        exact ⟨v, hv env rfl⟩
      · cases T <;> simp at hfp
        next e s => exact ⟨_, fp_typed hO e s env⟩
    obtain ⟨vs, hvs⟩ := inhab_vals_det hO ps hps (env_bind env x v)
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩

theorem inhab_vals (hO : O.Sound) (ps : List Param) (h : inhab ps = true) (env : Env) :
    ∃ vs, O.params_have_types P env vs ps = true :=
  let ⟨vs, hvs⟩ := inhab_vals_det (P := P) hO ps h env; ⟨vs, hO.det hvs⟩

end

/-- `drop-variables`: a quantifier over parameters whose types have values, of a body that doesn't
read them, is its body. -/
def dropCheck (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Forall ps b => exprEq 1000 b t' && avoids (param_ids ps) b && inhab ps
  | _ => false

theorem dropCheck_sound {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : dropCheck Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold dropCheck at h
  split at h
  · next ps b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hb, hav⟩, hin⟩ := h
    rw [← exprEq_eq _ _ _ hb]
    rw [Inox.FMono.ftruth_forall] at ht
    have key : ∀ vs m, O.params_have_types P env vs ps = true →
        ftinstance noGraph O P m env ps vs b = ftruth noGraph O P m env b := by
      intro vs m hvs
      obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
        (by rw [param_ids_length]; exact params_length hO hvs)
      cases env with
      | Env tys vars =>
      simp only [ftinstanceA, hbs]
      exact ftruth_avoids (fun x hx => lookup_append_out bs vars x
        (by rw [Inox.Scoped.bind_all_keys hbs]; exact hx)) hav
    cases r with
    | false =>
      obtain ⟨_, vs, hvs, m, hm⟩ := (Inox.FMono.asmC_false_iff hO).1 ht
      exact ⟨m, (key vs m hvs) ▸ hm⟩
    | true =>
      obtain ⟨_, hall⟩ := (Inox.FMono.asmC_true_iff hO).1 ht
      obtain ⟨vs, hvs⟩ := inhab_vals hO ps hin env
      obtain ⟨m, hm⟩ := hall vs hvs
      exact ⟨m, (key vs m hvs) ▸ hm⟩
  · cases h

end Inox.Steps.Drop
