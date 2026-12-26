/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputNormOps
public import Mathlib.Data.List.Forall2
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputNormOps

@[expose] public section

/-!
# Values related through the expressions that they hold

`normV f` rewrites every expression that a value holds by the one function `f`. A quantifier of the
read-back input ranges over all values, the ones that `normV f` doesn't give among them, so the
truth of a quantifier on the two sides needs a relation, not a function: `RV R v v'` holds when `v`
and `v'` have the same data and each expression that `v` holds is related by `R` to the one that
`v'` holds in its place. With `R b b'` meaning `b' = b` or `b' = f b` (for a good `b`), every value
is related to itself and to its rewriting.

This module gives the relation and its first facts: it keeps the scalars, it holds of the
rewriting of good values (`rv_norm`) and, for a reflexive `R`, of every value with itself
(`rv_refl`), it is monotone in `R`, and it commutes with the lookup of variables, the binding of
parameters and the capture of environments.
-/

namespace Inox.InputNorm
open Inox.Semantics

section
variable (R : Expr → Expr → Prop)

mutual
/-- `v` and `v'` have the same data, and each expression that `v` holds is related by `R` to the
one that `v'` holds in its place. -/
inductive RV : Value → Value → Prop
  | scalar {v : Value} : Scalar v = true → RV v v
  | tuple {xs ys : List Value} : RVs xs ys → RV (.TupleV xs) (.TupleV ys)
  | closure {ps : List Param} {b b' : Expr} {e e' : Env} : R b b' → REnv e e' →
      RV (.ClosureV ps b e) (.ClosureV ps b' e')
  | set {t : Ty} {xs ys : List Value} : RVs xs ys → RV (.SetV t xs) (.SetV t ys)
  | bag {t : Ty} {es es' : List BagEntry} : RBag es es' → RV (.BagV t es) (.BagV t es')
  | map {k w : Ty} {es es' : List MapEntry} {d d' : Value} : RMap es es' → RV d d' →
      RV (.MapV k w es d) (.MapV k w es' d')
  | adt {c : Id} {tps : List Ty} {xs ys : List Value} : RVs xs ys →
      RV (.ADTV c tps xs) (.ADTV c tps ys)
  | prop {t t' : Expr} {e e' : Env} : R t t' → REnv e e' → RV (.PropV t e) (.PropV t' e')

inductive RVs : List Value → List Value → Prop
  | nil : RVs [] []
  | cons {v v' : Value} {vs vs' : List Value} : RV v v' → RVs vs vs' → RVs (v :: vs) (v' :: vs')

inductive RBag : List BagEntry → List BagEntry → Prop
  | nil : RBag [] []
  | cons {v v' : Value} {n : Int} {es es' : List BagEntry} : RV v v' → RBag es es' →
      RBag (.BagEntry v n :: es) (.BagEntry v' n :: es')

inductive RMap : List MapEntry → List MapEntry → Prop
  | nil : RMap [] []
  | cons {k k' v v' : Value} {es es' : List MapEntry} : RV k k' → RV v v' → RMap es es' →
      RMap (.MapEntry k v :: es) (.MapEntry k' v' :: es')

inductive RBinds : List Binding → List Binding → Prop
  | nil : RBinds [] []
  | cons {x : Id} {v v' : Value} {bs bs' : List Binding} : RV v v' → RBinds bs bs' →
      RBinds (.Binding x v :: bs) (.Binding x v' :: bs')

inductive REnv : Env → Env → Prop
  | env {tys : List TypeBinding} {bs bs' : List Binding} : RBinds bs bs' →
      REnv (.Env tys bs) (.Env tys bs')
end

end

variable {R R' : Expr → Expr → Prop}

/-! ## Monotonicity, reflexivity and the rewriting -/

mutual
theorem RV.mono (hR : ∀ b b', R b b' → R' b b') : ∀ {v v' : Value}, RV R v v' → RV R' v v'
  | _, _, .scalar h => .scalar h
  | _, _, .tuple h => .tuple (RVs.mono hR h)
  | _, _, .closure h1 h2 => .closure (hR _ _ h1) (REnv.mono hR h2)
  | _, _, .set h => .set (RVs.mono hR h)
  | _, _, .bag h => .bag (RBag.mono hR h)
  | _, _, .map h1 h2 => .map (RMap.mono hR h1) (RV.mono hR h2)
  | _, _, .adt h => .adt (RVs.mono hR h)
  | _, _, .prop h1 h2 => .prop (hR _ _ h1) (REnv.mono hR h2)

theorem RVs.mono (hR : ∀ b b', R b b' → R' b b') : ∀ {vs vs' : List Value}, RVs R vs vs' →
    RVs R' vs vs'
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (RV.mono hR h) (RVs.mono hR hs)

theorem RBag.mono (hR : ∀ b b', R b b' → R' b b') : ∀ {es es' : List BagEntry}, RBag R es es' →
    RBag R' es es'
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (RV.mono hR h) (RBag.mono hR hs)

theorem RMap.mono (hR : ∀ b b', R b b' → R' b b') : ∀ {es es' : List MapEntry}, RMap R es es' →
    RMap R' es es'
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 hs => .cons (RV.mono hR h1) (RV.mono hR h2) (RMap.mono hR hs)

theorem RBinds.mono (hR : ∀ b b', R b b' → R' b b') : ∀ {bs bs' : List Binding},
    RBinds R bs bs' → RBinds R' bs bs'
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (RV.mono hR h) (RBinds.mono hR hs)

theorem REnv.mono (hR : ∀ b b', R b b' → R' b b') : ∀ {e e' : Env}, REnv R e e' → REnv R' e e'
  | _, _, .env h => .env (RBinds.mono hR h)
end

mutual
/-- For a reflexive `R`, every value is related to itself. -/
theorem rv_refl (hR : ∀ b, R b b) : ∀ (v : Value), RV R v v
  | .IntV _ => .scalar rfl
  | .BoolV _ => .scalar rfl
  | .UnitV => .scalar rfl
  | .CharV _ => .scalar rfl
  | .RealV _ _ => .scalar rfl
  | .StringV _ => .scalar rfl
  | .BVV _ _ _ => .scalar rfl
  | .FPV _ _ _ => .scalar rfl
  | .RoundingModeV _ => .scalar rfl
  | .GenericV _ _ => .scalar rfl
  | .TupleV xs => .tuple (rvs_refl hR xs)
  | .ClosureV _ b env => .closure (hR b) (renv_refl hR env)
  | .SetV _ xs => .set (rvs_refl hR xs)
  | .BagV _ es => .bag (rbag_refl hR es)
  | .MapV _ _ es d => .map (rmap_refl hR es) (rv_refl hR d)
  | .ADTV _ _ xs => .adt (rvs_refl hR xs)
  | .PropV t env => .prop (hR t) (renv_refl hR env)

theorem rvs_refl (hR : ∀ b, R b b) : ∀ (vs : List Value), RVs R vs vs
  | [] => .nil
  | v :: vs => .cons (rv_refl hR v) (rvs_refl hR vs)

theorem rbag_refl (hR : ∀ b, R b b) : ∀ (es : List BagEntry), RBag R es es
  | [] => .nil
  | .BagEntry v _ :: es => .cons (rv_refl hR v) (rbag_refl hR es)

theorem rmap_refl (hR : ∀ b, R b b) : ∀ (es : List MapEntry), RMap R es es
  | [] => .nil
  | .MapEntry k v :: es => .cons (rv_refl hR k) (rv_refl hR v) (rmap_refl hR es)

theorem rbinds_refl (hR : ∀ b, R b b) : ∀ (bs : List Binding), RBinds R bs bs
  | [] => .nil
  | .Binding _ v :: bs => .cons (rv_refl hR v) (rbinds_refl hR bs)

theorem renv_refl (hR : ∀ b, R b b) : ∀ (env : Env), REnv R env env
  | .Env _ bs => .env (rbinds_refl hR bs)
end

/-- The relation of the expressions that the rewriting by `f` relates: a good expression and its
rewriting. -/
def NormRel (f : Expr → Expr) (Good : Expr → Prop) (b b' : Expr) : Prop := Good b ∧ b' = f b

section
variable (f : Expr → Expr) (Good : Expr → Prop)

mutual
/-- A good value is related to its rewriting. -/
theorem rv_norm : ∀ (v : Value), WFV Good v → RV (NormRel f Good) v (normV f v)
  | .IntV _, _ => .scalar rfl
  | .BoolV _, _ => .scalar rfl
  | .UnitV, _ => .scalar rfl
  | .CharV _, _ => .scalar rfl
  | .RealV _ _, _ => .scalar rfl
  | .StringV _, _ => .scalar rfl
  | .BVV _ _ _, _ => .scalar rfl
  | .FPV _ _ _, _ => .scalar rfl
  | .RoundingModeV _, _ => .scalar rfl
  | .GenericV _ _, _ => .scalar rfl
  | .TupleV xs, h => .tuple (rvs_norm xs h)
  | .ClosureV _ _ env, h => .closure ⟨h.1, rfl⟩ (renv_norm env h.2)
  | .SetV _ xs, h => .set (rvs_norm xs h)
  | .BagV _ es, h => .bag (rbag_norm es h)
  | .MapV _ _ es d, h => .map (rmap_norm es h.1) (rv_norm d h.2)
  | .ADTV _ _ xs, h => .adt (rvs_norm xs h)
  | .PropV _ env, h => .prop ⟨h.1, rfl⟩ (renv_norm env h.2)

theorem rvs_norm : ∀ (vs : List Value), WFVs Good vs → RVs (NormRel f Good) vs (normVs f vs)
  | [], _ => .nil
  | v :: vs, h => .cons (rv_norm v h.1) (rvs_norm vs h.2)

theorem rbag_norm : ∀ (es : List BagEntry), WFBag Good es → RBag (NormRel f Good) es (normBag f es)
  | [], _ => .nil
  | .BagEntry v _ :: es, h => .cons (rv_norm v h.1) (rbag_norm es h.2)

theorem rmap_norm : ∀ (es : List MapEntry), WFMap Good es → RMap (NormRel f Good) es (normMap f es)
  | [], _ => .nil
  | .MapEntry k v :: es, h => .cons (rv_norm k h.1) (rv_norm v h.2.1) (rmap_norm es h.2.2)

theorem rbinds_norm : ∀ (bs : List Binding), WFBinds Good bs →
    RBinds (NormRel f Good) bs (normBinds f bs)
  | [], _ => .nil
  | .Binding _ v :: bs, h => .cons (rv_norm v h.1) (rbinds_norm bs h.2)

theorem renv_norm : ∀ (env : Env), WFEnv Good env → REnv (NormRel f Good) env (normEnv f env)
  | .Env _ bs, h => .env (rbinds_norm bs h)
end

end

/-! ## Scalars -/

/-- A value related to a scalar is that scalar. -/
theorem RV.of_scalar {v v' : Value} (h : RV R v v') (hv : Scalar v = true) : v' = v := by
  cases h <;> first | rfl | (simp only [Scalar, reduceCtorEq] at hv)

/-- A value related to a Boolean is that Boolean. -/
theorem RV.bool {b : Bool} {v' : Value} (h : RV R (.BoolV b) v') : v' = .BoolV b :=
  h.of_scalar rfl

/-! ## Lists -/

theorem RVs.length : ∀ {vs vs' : List Value}, RVs R vs vs' → vs'.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp only [List.length_cons, hs.length]

theorem RVs.append : ∀ {vs vs' ws ws' : List Value}, RVs R vs vs' → RVs R ws ws' →
    RVs R (vs ++ ws) (vs' ++ ws')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h hs, h' => .cons h (hs.append h')

theorem RVs.forall₂ : ∀ {vs vs' : List Value}, RVs R vs vs' → List.Forall₂ (RV R) vs vs'
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h hs.forall₂

theorem RVs.of_forall₂ : ∀ {vs vs' : List Value}, List.Forall₂ (RV R) vs vs' → RVs R vs vs'
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (RVs.of_forall₂ hs)

/-! ## Environments -/

theorem RBinds.lookup {x : Id} : ∀ {bs bs' : List Binding} {v : Value}, RBinds R bs bs' →
    lookup_var bs x = .Ok v → ∃ v', lookup_var bs' x = .Ok v' ∧ RV R v v'
  | _, _, _, .nil, h => by simp [lookup_var] at h
  | .Binding y _ :: _, _, _, .cons hv hs, h => by
    by_cases hxy : x = y
    · simp only [lookup_var, hxy, ↓reduceDIte] at h ⊢; cases h; exact ⟨_, rfl, hv⟩
    · simp only [lookup_var, hxy, ↓reduceDIte] at h ⊢; exact hs.lookup h

theorem RBinds.append : ∀ {bs bs' cs cs' : List Binding}, RBinds R bs bs' → RBinds R cs cs' →
    RBinds R (append_env bs cs) (append_env bs' cs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hv hs, h => by simp only [append_env]; exact .cons hv (hs.append h)

/-- The binding of parameters to related values. -/
theorem RVs.bindAll : ∀ {ids : List Id} {vs vs' : List Value} {bs : List Binding}, RVs R vs vs' →
    bind_all ids vs = .Ok bs → ∃ bs', bind_all ids vs' = .Ok bs' ∧ RBinds R bs bs'
  | [], _, _, _, .nil, h => by simp only [bind_all] at h; cases h; exact ⟨[], rfl, .nil⟩
  | [], _, _, _, .cons _ _, h => by simp only [bind_all] at h; cases h
  | _ :: _, _, _, _, .nil, h => by simp only [bind_all] at h; cases h
  | x :: xs, _ :: vs, _, _, .cons hv hs, h => by
    simp only [bind_all] at h ⊢
    rcases e : _root_.Inox.Semantics.bind_all xs vs with cs | _ | _ <;> simp only [e] at h <;>
      cases h
    obtain ⟨cs', e', hc⟩ := hs.bindAll e
    simp only [e']
    exact ⟨_, rfl, .cons hv hc⟩

/-- Related values bind parameters alike: where the ones can't be bound, nor can the others. -/
theorem RVs.bindStuck : ∀ {ids : List Id} {vs vs' : List Value}, RVs R vs vs' →
    bind_all ids vs = .Stuck → bind_all ids vs' = .Stuck
  | [], _, _, .nil, h => by simp only [bind_all] at h; cases h
  | [], _, _, .cons _ _, _ => by simp only [bind_all]
  | _ :: _, _, _, .nil, _ => by simp only [bind_all]
  | x :: xs, _ :: vs, _, .cons _ hs, h => by
    simp only [bind_all] at h ⊢
    rcases e : _root_.Inox.Semantics.bind_all xs vs with cs | _ | _ <;> simp only [e] at h <;>
      cases h
    simp only [hs.bindStuck e]

theorem RBinds.trim {e e' : Expr} (he : ∀ x, occurs_free x e' = occurs_free x e) :
    ∀ {seen : List Id} {bs bs' : List Binding}, RBinds R bs bs' →
      RBinds R (trim_vars e seen bs) (trim_vars e' seen bs')
  | _, _, _, .nil => .nil
  | seen, .Binding y _ :: _, _, .cons hv hs => by
    simp only [trim_vars, he y]
    split
    · exact .cons hv (RBinds.trim he hs)
    · exact RBinds.trim he hs

theorem RBinds.insert {x : Id} {v v' : Value} (hv : RV R v v') : ∀ {bs bs' : List Binding},
    RBinds R bs bs' →
      RBinds R (insert_binding (.Binding x v) bs) (insert_binding (.Binding x v') bs')
  | _, _, .nil => .cons hv .nil
  | .Binding y _ :: _, _, .cons hw hs => by
    simp only [insert_binding]
    split
    · exact .cons hv (.cons hw hs)
    · exact .cons hw (RBinds.insert hv hs)

theorem RBinds.sort : ∀ {bs bs' : List Binding}, RBinds R bs bs' →
    RBinds R (sort_bindings bs) (sort_bindings bs')
  | _, _, .nil => .nil
  | _, _, .cons hv hs => by simp only [sort_bindings]; exact RBinds.insert hv (RBinds.sort hs)

/-- What two expressions of the same free variables capture of related environments is related. -/
theorem REnv.capture {e e' : Expr} (he : ∀ x, occurs_free x e' = occurs_free x e) :
    ∀ {env env' : Env}, REnv R env env' → REnv R (capture env e) (capture env' e')
  | _, _, .env h => by simp only [Semantics.capture]; exact .env (RBinds.sort (RBinds.trim he h))

theorem REnv.bind {x : Id} {v v' : Value} (hv : RV R v v') : ∀ {env env' : Env}, REnv R env env' →
    REnv R (env_bind env x v) (env_bind env' x v')
  | _, _, .env h => by simp only [env_bind]; exact .env (.cons hv h)

theorem REnv.types : ∀ {env env' : Env}, REnv R env env' → env_types env' = env_types env
  | _, _, .env _ => rfl

theorem REnv.vars : ∀ {env env' : Env}, REnv R env env' → RBinds R (env_vars env) (env_vars env')
  | _, _, .env h => h

theorem REnv.lookup {x : Id} {env env' : Env} {v : Value} (h : REnv R env env')
    (hx : lookup_var (env_vars env) x = .Ok v) :
    ∃ v', lookup_var (env_vars env') x = .Ok v' ∧ RV R v v' :=
  h.vars.lookup hx

end Inox.InputNorm
