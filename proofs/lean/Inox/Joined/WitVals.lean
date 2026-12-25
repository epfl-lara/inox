/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Truth
public import Inox.Joined.PropKinds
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
# What the constraints that hold say of their function values

Where the input says that two function values differ (`neqT`), the pairs of their values are not
extensionally equal (`neqT_ok`). The applications of variables at Boolean literals that a
constraint of the query needs have values where the constraint holds (`query_apps`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.FMono (ftruthA_leaf leafT propForm)

/-- The Booleans of a list of literals. -/
def boolLits : List Expr → Option (List Bool)
  | [] => some []
  | .BooleanLiteral b :: es => (boolLits es).map (b :: ·)
  | _ => none

theorem boolLits_eq {es : List Expr} : ∀ {cs : List Bool}, boolLits es = some cs →
    es = cs.map .BooleanLiteral := by
  induction es with
  | nil => intro cs h; simp only [boolLits, Option.some.injEq] at h; subst h; rfl
  | cons e es ih =>
    intro cs h
    cases e <;> simp only [boolLits, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨cs', h1, rfl⟩ := h
    rw [ih h1]; rfl

/-- The applications of variables at Boolean literals that the evaluation of `e` evaluates,
where it has a value: those of its equalities. -/
def appsE : Expr → List (Id × List Bool)
  | .Equals a b => appsE a ++ appsE b
  | .Application (.Variable f) es => match boolLits es with
    | some cs => [(f, cs)]
    | none => []
  | _ => []

/-- The pairs of expressions of function values that differ where `e` holds: those of the
conjuncts `¬(f = g)`. -/
def neqT : Expr → List (Expr × Expr)
  | .PropAnd es => es.attach.flatMap fun ⟨e, _⟩ => neqT e
  | .PropNot (.ExtEquals f g) => [(f, g)]
  | _ => []

/-- The input says that the function values of `f` and `g` differ. -/
def neqIn (R : InputRead) (f g : Expr) : Bool :=
  R.query.any fun q => (neqT q).any fun p =>
    exprBeq p.1 f && exprBeq p.2 g || exprBeq p.1 g && exprBeq p.2 f

section Input

variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem ftruth_all_mem {n : Int} {env : Env} : ∀ {es : List Expr},
    ftruth_allA A G O P n env es = .Ok true → ∀ e ∈ es, ftruthA A G O P n env e = .Ok true
  | [], _, e, he => by cases he
  | e :: es, h, e', he' => by
    rw [ftruth_allA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hb
        · exact ftruth_all_mem h e' he'
      · cases h
    · cases h
    · cases h

theorem feval_list_bools {n : Int} {env : Env} :
    ∀ cs : List Bool, feval_listA A G O P n env (cs.map .BooleanLiteral) = .Ok (cs.map .BoolV)
  | [] => by simp only [List.map_nil]; rw [feval_listA.eq_def]
  | c :: cs => by
    rw [List.map_cons, feval_listA.eq_def]
    simp only [fevalA, feval_list_bools cs, List.map_cons]

/-- The applications that `appsE` collects have values where the expression has one. -/
theorem appsE_ok {n : Int} {env : Env} (e : Expr) : ∀ (v : Value),
    fevalA A G O P n env e = .Ok v → ∀ p ∈ appsE e, ∃ f r,
      lookup_var (env_vars env) p.1 = .Ok f ∧ fapplyA A G O P n f (p.2.map .BoolV) = .Ok r := by
  induction e using appsE.induct with
  | case1 a b iha ihb =>
    intro v h p hp
    rw [fevalA] at h
    split at h
    · next x hx =>
      split at h
      · next y hy =>
        simp only [appsE, List.mem_append] at hp
        rcases hp with hp | hp
        · exact iha x hx p hp
        · exact ihb y hy p hp
      · cases h
      · cases h
    · cases h
    · cases h
  | case2 f es cs hcs =>
    intro v h p hp
    simp only [appsE, hcs, List.mem_singleton] at hp
    subst hp
    rw [boolLits_eq hcs] at h
    rw [fevalA] at h
    simp only [fevalA] at h
    split at h
    · next fv hfv =>
      rw [feval_list_bools] at h
      exact ⟨fv, v, hfv, h⟩
    · cases h
    · cases h
  | case3 f es hcs =>
    intro v h p hp
    simp [appsE, hcs] at hp
  | case4 e h1 h2 =>
    intro v h p hp
    rw [appsE] at hp
    · cases hp
    all_goals first | exact h1 | exact h2

theorem feval_and_inv {n : Int} {env : Env} : ∀ {es : List Expr},
    feval_andA A G O P n env es = .Ok (.BoolV true) → ∀ e ∈ es, fevalA A G O P n env e = .Ok (.BoolV true)
  | [], _, e, he => by cases he
  | e0 :: es, h, e, he => by
    rw [feval_andA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        rcases List.mem_cons.mp he with rfl | he
        · simp only [feval_boolA] at hb
          split at hb
          · next v hv =>
            split at hb
            · cases hb; exact hv
            · cases hb
          · cases hb
          · cases hb
        · exact feval_and_inv h e he
      · cases h
    · cases h
    · cases h

theorem mapM_lits_eq : ∀ es : List Expr, es.mapM Inox.Bridge.litB = boolLits es
  | [] => rfl
  | e :: es => by
    rw [List.mapM_cons, mapM_lits_eq es]
    cases e <;> simp only [Inox.Bridge.litB, boolLits] <;> try rfl
    cases boolLits es <;> rfl

theorem boolApps_eq (e : Expr) : Inox.Bridge.boolApps e = appsE e := by
  induction e using appsE.induct with
  | case1 a b iha ihb => simp only [Inox.Bridge.boolApps, appsE, iha, ihb]
  | case2 f es => simp only [Inox.Bridge.boolApps, appsE, mapM_lits_eq]; cases boolLits es <;> rfl
  | _ =>
    unfold Inox.Bridge.boolApps appsE
    first
    | (simp only [mapM_lits_eq]; done)
    | (simp only [mapM_lits_eq]; split <;> split <;> simp_all)

mutual
/-- The applications at Boolean literals of a constraint of the query that holds, in the reading
`QH` or in that of the evaluator, have values. -/
theorem qh_apps {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {n : Int} {env : Env} :
    ∀ {e : Expr}, QH G O P D S n Γ env e → ∀ p ∈ appsE e, ∃ f r,
      lookup_var (env_vars env) p.1 = .Ok f ∧ fapply G O P n f (p.2.map .BoolV) = .Ok r
  | _, .fnEq _ ha hb _, p, hp => by
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact appsE_ok _ _ ha p hp
    · exact appsE_ok _ _ hb p hp
  | _, .eqT _ ha hb, p, hp => by
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact qh_apps ha p hp
    · exact qh_apps hb p hp
  | _, .eqF _ ha hb, p, hp => by
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact qf_apps ha p hp
    · exact qf_apps hb p hp
  | _, .bool h, p, hp => appsE_ok _ _ h p hp
  | _, .refl ha, p, hp => by
    exfalso
    simp only [appsE, List.mem_append, or_self] at hp
    revert hp ha
    cases ‹Expr› with
    | Equals _ _ => simp [selfEqOk]
    | Application f es =>
      cases f <;> simp only [appsE, List.not_mem_nil, false_imp_iff, imp_true_iff]
      split
      · next cs hcs =>
        rw [boolLits_eq hcs]
        simp [selfEqOk]
      · simp
    | _ => simp [appsE]
  | _, .not _, p, hp | _, .and _, p, hp | _, .or _ _, p, hp | _, .impL _, p, hp
  | _, .impR _, p, hp | _, .assume _ _, p, hp | _, .assumeP _ _, p, hp
  | _, .iteT _ _, p, hp | _, .iteF _ _, p, hp => by
    simp [appsE] at hp
/-- The applications at Boolean literals of a constraint of the query that doesn't hold, in the
reading `QF`, have values. -/
theorem qf_apps {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {n : Int} {env : Env} :
    ∀ {e : Expr}, QF G O P D S n Γ env e → ∀ p ∈ appsE e, ∃ f r,
      lookup_var (env_vars env) p.1 = .Ok f ∧ fapply G O P n f (p.2.map .BoolV) = .Ok r
  | _, .fnEq _ ha hb _, p, hp => by
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact appsE_ok _ _ ha p hp
    · exact appsE_ok _ _ hb p hp
  | _, .neTF _ ha hb, p, hp => by
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact qh_apps ha p hp
    · exact qf_apps hb p hp
  | _, .neFT _ ha hb, p, hp => by
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact qf_apps ha p hp
    · exact qh_apps hb p hp
  | _, .bool h, p, hp => appsE_ok _ _ h p hp
  | _, .not _, p, hp | _, .and _ _, p, hp | _, .or _, p, hp | _, .imp _ _, p, hp
  | _, .assume _ _, p, hp | _, .assumeP _ _, p, hp
  | _, .iteT _ _, p, hp | _, .iteF _ _, p, hp => by
    simp [appsE] at hp
end

theorem query_apps {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {n : Int} {env : Env}
    {q : Expr} (h : feval G O P n env q = .Ok (.BoolV true) ∨ QH G O P D S n Γ env q) :
    ∀ p ∈ Inox.Bridge.boolAppsT q, ∃ f r,
      lookup_var (env_vars env) p.1 = .Ok f ∧ fapply G O P n f (p.2.map .BoolV) = .Ok r := by
  intro p hp
  have hb : feval G O P n env q = .Ok (.BoolV true) →
      ∃ f r, lookup_var (env_vars env) p.1 = .Ok f ∧ fapply G O P n f (p.2.map .BoolV) = .Ok r := by
    intro hq
    cases q with
    | And es =>
      simp only [Inox.Bridge.boolAppsT, List.mem_flatMap] at hp
      obtain ⟨e, he, hp⟩ := hp
      rw [fevalA] at hq
      exact qh_apps (D := D) (S := S) (Γ := Γ) (.bool (feval_and_inv hq e he)) p (by rwa [boolApps_eq] at hp)
    | _ =>
      simp only [Inox.Bridge.boolAppsT] at hp
      exact qh_apps (D := D) (S := S) (Γ := Γ) (.bool hq) p (by rwa [boolApps_eq] at hp)
  rcases h with h | h
  · exact hb h
  · cases q with
    | And es =>
      cases h with
      | and h =>
        simp only [Inox.Bridge.boolAppsT, List.mem_flatMap] at hp
        obtain ⟨e, he, hp⟩ := hp
        exact qh_apps (h e he) p (by rwa [boolApps_eq] at hp)
      | bool h => exact hb h
    | _ =>
      simp only [Inox.Bridge.boolAppsT] at hp
      exact qh_apps h p (by rwa [boolApps_eq] at hp)

/-- The pairs that `neqT` collects are of function values that aren't extensionally equal, where
the expression holds. -/
theorem neqT_ok {n : Int} {env : Env} (e : Expr) :
    ftruthA A G O P n env e = .Ok true → ∀ p ∈ neqT e, ∃ f g,
      fevalA A G O P n env p.1 = .Ok f ∧ fevalA A G O P n env p.2 = .Ok g ∧
      O.ext_equal P f g = false := by
  induction e using neqT.induct with
  | case1 es ih =>
    intro h p hp
    rw [ftruthA] at h
    simp only [neqT, List.mem_flatMap] at hp
    obtain ⟨⟨e, he⟩, -, hp⟩ := hp
    exact ih e he (ftruth_all_mem h e he) p hp
  | case2 f g =>
    intro h p hp
    simp only [neqT, List.mem_singleton] at hp
    subst hp
    rw [ftruthA] at h
    split at h
    · next b hb =>
      simp only [Result.Ok.injEq, Bool.not_eq_true'] at h
      subst h
      rw [ftruthA] at hb
      split at hb
      · next x hx =>
        split at hb
        · next y hy =>
          split at hb
          · simp only [Result.Ok.injEq] at hb
            exact ⟨x, y, hx, hy, hb⟩
          · cases hb
        · cases hb
        · cases hb
      · cases hb
      · cases hb
    · cases h
    · cases h
  | case3 e h1 h2 =>
    intro _ p hp
    rw [neqT] at hp
    · cases hp
    all_goals first | exact h1 | exact h2

end Input

end Inox.Joined
