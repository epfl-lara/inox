/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.StrictDet
public import Inox.LocalTyping
public import Inox.Joined.TrEnds
public import Inox.Joined.TypedClosures
import all Inox.Semantics

@[expose] public section


/-!
# Assumptions about function values that are well-founded

What type-checked code assumes about function values holds alike of values that give the same results
where the assumption is *well-founded*: it is strictly determined (`Oracle.DetS`), and so are the parts
that its truth asks for of a form that the proof follows (`PropOk`): its operands type check, the
values that aren't of the types of its quantified variables have typings that are determined false, and
in programs with partial functions the evaluation of the bodies of its quantifiers ends.

This file defines the parts (`OperOk`, `PropOk`, `TyOk`, `OperandsOk`) and the questions that ask the same
in related environments (`QRel`); `AsmDetermined.lean` proves that these are determined alike.
-/

namespace Inox.Joined
open Inox.Semantics Inox.QEquiv Inox.AsmConverse

section
variable (A : Ask) (O : Oracle) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty))
  (σ : List (Id × Ty)) (tys : List TypeBinding)

/-- The erasure of the type `T`, with the type parameters of `σ` replaced by their types. -/
abbrev etype (T : Ty) : Ty := erase (esubst (fun y => σ.lookup y) T)

/-- The evaluation of `e` with the type bindings `tys` comes to no lambda and to no assumption, or to those whose closures are of
`A`. -/
def LamsFit (A : Ask) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty))
    (tys : List TypeBinding) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ((∀ Δ ps b, ¬LamIn P GT σ Γ e Δ ps b) ∧ ∀ Δ p, ¬AsmOf P GT σ Γ e Δ p) ∨
    (LamsOk A P GT σ Γ e ∧ ((∀ Ts R f, A (.FunctionType Ts R) f) ∨ TysOk P σ tys))

mutual
/-- `e` is a Boolean expression that type checks, or a proposition whose parts are of `PropOk`. -/
inductive OperOk : List (Id × Ty) → List Binding → Expr → Prop
  | bool {Γ : List (Id × Ty)} {vs : List Binding} {e : Expr} {U : Ty}
      (ht : tcE (pCs P) (pSs P) GT σ Γ e = some U) (hU : erase U = .BooleanType)
      (hl : LamsFit A P GT σ tys Γ e) (hb : CtxBound Γ vs e)
      (hend : O.EndsLow (O.DetC SQ) P (.Env tys vs) e) : OperOk Γ vs e
  | prop {Γ : List (Id × Ty)} {vs : List Binding} {p : Expr} (h : PropOk Γ (cvars tys vs p) p) : OperOk Γ vs p

/-- The parts of the proposition `p`, in the environment that it captures. -/
inductive PropOk : List (Id × Ty) → List Binding → Expr → Prop
  | all {Γ : List (Id × Ty)} {vs : List Binding} {ps : List Param} {b : Expr}
      (hp : OperandsOk Γ (cvars tys vs (.Forall ps (.BooleanLiteral true))) ps)
      (hv : ∀ xs, ¬O.DetC SQ (.params_have_types P
          (.Env tys (cvars tys vs (.Forall ps (.BooleanLiteral true)))) xs ps) false →
        TCVLA A P (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) xs)
      (hb : ∀ xs bs, bind_all (param_ids ps) xs = .Ok bs → ¬O.DetC SQ (.params_have_types P
          (.Env tys (cvars tys vs (.Forall ps (.BooleanLiteral true)))) xs ps) false →
        OperOk (paramCtx σ ps ++ Γ) (append_env bs (cvars tys vs (.Forall ps b))) b)
      (he : ∀ xs bs, bind_all (param_ids ps) xs = .Ok bs → ¬O.DetC SQ (.params_have_types P
          (.Env tys (cvars tys vs (.Forall ps (.BooleanLiteral true)))) xs ps) false →
        progPartial P = true → ∀ qa, O.ConsistentC qa →
          ∃ n, eval_with O qa P true n (.Env tys (append_env bs (cvars tys vs (.Forall ps b)))) b ≠ .OutOfFuel) :
      PropOk Γ vs (.Forall ps b)
  | and {Γ : List (Id × Ty)} {vs : List Binding} {es : List Expr}
      (h : ∀ e ∈ es, OperOk Γ (cvars tys vs (.PropAnd es)) e) : PropOk Γ vs (.PropAnd es)
  | or {Γ : List (Id × Ty)} {vs : List Binding} {es : List Expr}
      (h : ∀ e ∈ es, OperOk Γ (cvars tys vs (.PropOr es)) e) : PropOk Γ vs (.PropOr es)
  | not {Γ : List (Id × Ty)} {vs : List Binding} {a : Expr}
      (h : OperOk Γ (cvars tys vs (.PropNot a)) a) : PropOk Γ vs (.PropNot a)
  | implies {Γ : List (Id × Ty)} {vs : List Binding} {a b : Expr}
      (ha : OperOk Γ (cvars tys vs (.PropImplies a b)) a)
      (hb : OperOk Γ (cvars tys vs (.PropImplies a b)) b) : PropOk Γ vs (.PropImplies a b)
  | equals {Γ : List (Id × Ty)} {vs : List Binding} {a b : Expr}
      (ha : OperOk Γ (cvars tys vs (.PropEquals a b)) a)
      (hb : OperOk Γ (cvars tys vs (.PropEquals a b)) b) : PropOk Γ vs (.PropEquals a b)
  | ite {Γ : List (Id × Ty)} {vs : List Binding} {c a b : Expr}
      (hc : OperOk Γ (cvars tys vs (.PropIf c a b)) c)
      (ha : OperOk Γ (cvars tys vs (.PropIf c a b)) a)
      (hb : OperOk Γ (cvars tys vs (.PropIf c a b)) b) : PropOk Γ vs (.PropIf c a b)

/-- The parts of the type `T`: the predicates that it asks for, at the values that its typings aren't
determined to rule out. -/
inductive TyOk : List (Id × Ty) → List Binding → Ty → Prop
  | int {Γ : List (Id × Ty)} {vs : List Binding} : TyOk Γ vs .IntegerType
  | bool {Γ : List (Id × Ty)} {vs : List Binding} : TyOk Γ vs .BooleanType
  | unit {Γ : List (Id × Ty)} {vs : List Binding} : TyOk Γ vs .UnitType
  | char {Γ : List (Id × Ty)} {vs : List Binding} : TyOk Γ vs .CharType
  | real {Γ : List (Id × Ty)} {vs : List Binding} : TyOk Γ vs .RealType
  | string {Γ : List (Id × Ty)} {vs : List Binding} : TyOk Γ vs .StringType
  | bv {Γ : List (Id × Ty)} {vs : List Binding} {s : Bool} {w : Int} : TyOk Γ vs (.BVType s w)
  | fp {Γ : List (Id × Ty)} {vs : List Binding} {e s : Int} : TyOk Γ vs (.FPType e s)
  | rounding {Γ : List (Id × Ty)} {vs : List Binding} : TyOk Γ vs .RoundingModeType
  | propT {Γ : List (Id × Ty)} {vs : List Binding} : TyOk Γ vs .PropType
  | param {Γ : List (Id × Ty)} {vs : List Binding} {x : Id} : TyOk Γ vs (.TypeParameter x)
  | adt {Γ : List (Id × Ty)} {vs : List Binding} {s : Id} {ts : List Ty} : TyOk Γ vs (.ADTType s ts)
  | tuple {Γ : List (Id × Ty)} {vs : List Binding} {ts : List Ty}
      (h : ∀ t ∈ ts, TyOk Γ vs t) : TyOk Γ vs (.TupleType ts)
  | set {Γ : List (Id × Ty)} {vs : List Binding} {u : Ty} (h : TyOk Γ vs u) : TyOk Γ vs (.SetType u)
  | bag {Γ : List (Id × Ty)} {vs : List Binding} {u : Ty} (h : TyOk Γ vs u) : TyOk Γ vs (.BagType u)
  | map {Γ : List (Id × Ty)} {vs : List Binding} {u w : Ty} (hu : TyOk Γ vs u) (hw : TyOk Γ vs w) :
      TyOk Γ vs (.MapType u w)
  | fn {Γ : List (Id × Ty)} {vs : List Binding} {ts : List Ty} {u : Ty}
      (hs : ∀ t ∈ ts, TyOk Γ vs t) (hu : TyOk Γ vs u) : TyOk Γ vs (.FunctionType ts u)
  | refine {Γ : List (Id × Ty)} {vs : List Binding} {x : Id} {u : Ty} {p : Expr} (hu : TyOk Γ vs u)
      (hv : ∀ v, ¬O.DetC SQ (.has_type P (.Env tys vs) v u) false → TCVA A P (etype σ u) v)
      (hp : ∀ v, ¬O.DetC SQ (.has_type P (.Env tys vs) v u) false →
        OperOk ((x, etype σ u) :: Γ) (.Binding x v :: vs) p) : TyOk Γ vs (.RefinementType x u p)
  | pi {Γ : List (Id × Ty)} {vs : List Binding} {ps : List Param} {u : Ty} (hp : OperandsOk Γ vs ps)
      (hv : ∀ xs, ¬O.DetC SQ (.params_have_types P (.Env tys vs) xs ps) false →
        TCVLA A P (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) xs)
      (hu : ∀ xs bs, bind_all (param_ids ps) xs = .Ok bs →
        ¬O.DetC SQ (.params_have_types P (.Env tys vs) xs ps) false →
        TyOk (paramCtx σ ps ++ Γ) (append_env bs vs) u) : TyOk Γ vs (.PiType ps u)
  | sigma0 {Γ : List (Id × Ty)} {vs : List Binding} {u : Ty} (h : TyOk Γ vs u) : TyOk Γ vs (.SigmaType [] u)
  | sigma {Γ : List (Id × Ty)} {vs : List Binding} {x : Id} {t : Ty} {ps : List Param} {u : Ty}
      (ht : TyOk Γ vs t)
      (hv : ∀ v, ¬O.DetC SQ (.has_type P (.Env tys vs) v t) false → TCVA A P (etype σ t) v)
      (h : ∀ v, ¬O.DetC SQ (.has_type P (.Env tys vs) v t) false →
        TyOk ((x, etype σ t) :: Γ) (.Binding x v :: vs) (.SigmaType ps u)) :
      TyOk Γ vs (.SigmaType (.Param x t :: ps) u)

/-- `TyOk` of the types of parameters, each in the context of those before it. -/
inductive OperandsOk : List (Id × Ty) → List Binding → List Param → Prop
  | nil {Γ : List (Id × Ty)} {vs : List Binding} : OperandsOk Γ vs []
  | cons {Γ : List (Id × Ty)} {vs : List Binding} {x : Id} {t : Ty} {ps : List Param} (ht : TyOk Γ vs t)
      (hv : ∀ v, ¬O.DetC SQ (.has_type P (.Env tys vs) v t) false → TCVA A P (etype σ t) v)
      (h : ∀ v, ¬O.DetC SQ (.has_type P (.Env tys vs) v t) false →
        OperandsOk ((x, etype σ t) :: Γ) (.Binding x v :: vs) ps) : OperandsOk Γ vs (.Param x t :: ps)
end
end

/-- Where type-checked code evaluates: the type instances agree with the program, and the type bindings
with the substitution that types it. -/
structure ScopeOk (P : Program) (l : Leaf) (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty))
    (tys : List TypeBinding) : Prop where
  gt : GTOk P GT
  agree : TyAgree σ tys
  tys : leafTys l σ tys

/-- Related environments of the context `Γ`: the values of the variables of `Γ` are related, and of
those that the leaf relation asks for, and the first binds no variable out of `Γ` that the second
doesn't. -/
structure EnvP (Ws : Oracle → Prop) (P : Program) (l : Leaf) (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) : Prop where
  rel : TEnvq Ws P l Γ vs1 vs2
  asks1 : leafEnv l Γ vs1
  asks2 : leafEnv l Γ vs2
  out : ∀ x, ibVarTy Γ x = none → lookup_var vs2 x = .Stuck → lookup_var vs1 x = .Stuck

section
variable {Ws : Oracle → Prop} {P : Program} {l : Leaf} {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}

/-- Where the context has the types of the variables that the second environment binds, it has those of the
first. -/
theorem EnvP.bound (h : EnvP Ws P l Γ vs1 vs2) {e : Expr} (hb : CtxBound Γ vs2 e) : CtxBound Γ vs1 e := by
  intro x hx
  rcases hT : ibVarTy Γ x with _ | T
  · have h2 : lookup_var vs2 x = .Stuck := by
      rcases Inox.Canon.lookup_cases vs2 x with ⟨a, ha⟩ | hs
      · have := (hb x hx).2 ⟨a, ha⟩
        simp [hT] at this
      · exact hs
    simp [h.out x hT h2]
  · obtain ⟨a, ha⟩ := (hb x hx).1 (by simp [hT])
    rcases Inox.Canon.lookup_cases vs1 x with ⟨b, hv⟩ | hs
    · simp [hv]
    · rw [h.rel.2.2 x T hT hs] at ha; cases ha

theorem lookup_trim_none {e : Expr} {x : Id} (hx : occurs_free x e ≠ true) (vs : List Binding) :
    lookup_var (sort_bindings (trim_vars e [] vs)) x = .Stuck :=
  Inox.Canon.lookup_not_mem fun v hm => hx ((Inox.Canon.mem_trim e [] vs x v).1 (Inox.Canon.mem_sort.mp hm)).1

theorem cvars_eq (tys : List TypeBinding) (vs : List Binding) (e : Expr) :
    cvars tys vs e = sort_bindings (trim_vars e [] vs) := by simp [cvars, capture, env_vars]

theorem leafEnv_trim (h : leafEnv l Γ vs1) (e : Expr) : leafEnv l Γ (sort_bindings (trim_vars e [] vs1)) :=
  fun x T a hx hv => by obtain ⟨-, hv⟩ := lookup_trim_ok hv; exact h x T a hx hv

/-- What a term captures of related environments. -/
theorem EnvP.trim (h : EnvP Ws P l Γ vs1 vs2) (tys : List TypeBinding) (e : Expr) :
    EnvP Ws P l Γ (cvars tys vs1 e) (cvars tys vs2 e) := by
  simp only [cvars_eq]
  refine ⟨tenv_trim h.rel e, leafEnv_trim h.asks1 e, leafEnv_trim h.asks2 e, fun x hT hs => ?_⟩
  by_cases hx : occurs_free x e = true
  · rw [Inox.Canon.lookup_sort_trim hx] at hs ⊢; exact h.out x hT hs
  · exact lookup_trim_none hx _

/-- Related environments that a term captures, given that the context has the types of the variables that
they bind. -/
theorem EnvP.capture {e : Expr} (h : TEnvq Ws P l Γ vs1 vs2) (h1 : leafEnv l Γ vs1) (h2 : leafEnv l Γ vs2)
    (hb : CtxBound Γ vs1 e) (tys : List TypeBinding) : EnvP Ws P l Γ (cvars tys vs1 e) (cvars tys vs2 e) := by
  simp only [cvars_eq]
  refine ⟨tenv_trim h e, leafEnv_trim h1 e, leafEnv_trim h2 e, fun x hT _ => ?_⟩
  by_cases hx : occurs_free x e = true
  · rw [Inox.Canon.lookup_sort_trim hx]
    rcases Inox.Canon.lookup_cases vs1 x with ⟨b, hv⟩ | hs
    · have := (hb x hx).2 ⟨b, hv⟩
      simp [hT] at this
    · exact hs
  · exact lookup_trim_none hx _

variable {A : Ask} [ht : Takes A P l]

/-- A value of type-checked closures bound in both. -/
theorem EnvP.cons (h : EnvP Ws P l Γ vs1 vs2) (x : Id) {T : Ty} {v : Value} (hv : TCVA A P (erase T) v) :
    EnvP Ws P l ((x, T) :: Γ) (.Binding x v :: vs1) (.Binding x v :: vs2) := by
  refine ⟨tenv_cons h.rel x (tcv_tr hv), leafEnv_cons h.asks1 x (ht.asks hv), leafEnv_cons h.asks2 x (ht.asks hv),
    fun y hT hs => ?_⟩
  by_cases hy : y = x
  · subst hy; simp [lookup_var] at hs
  · simp only [ibVarTy, hy, ite_false] at hT
    simp only [lookup_var, hy, dite_false] at hs ⊢
    exact h.out y hT hs

/-- `EnvP.cons` for lists of values. -/
theorem EnvP.bind : ∀ {ids : List Id} {Ts : List Ty} {xs : List Value} {bs : List Binding},
    EnvP Ws P l Γ vs1 vs2 → TCVLA A P (erase_all Ts) xs → bind_all ids xs = .Ok bs →
      EnvP Ws P l (ids.zip Ts ++ Γ) (append_env bs vs1) (append_env bs vs2)
  | [], Ts, xs, bs, h, _, hb => by
    cases xs with
    | nil => rw [bind_all] at hb; cases hb; simpa [append_env] using h
    | cons => simp [bind_all] at hb
  | y :: ids, [], xs, bs, _, hx, hb => by rw [erase_all] at hx; cases hx; simp [bind_all] at hb
  | y :: ids, T :: Ts, xs, bs, h, hx, hb => by
    rw [erase_all] at hx
    cases hx with
    | cons ha t =>
      rw [bind_all] at hb
      split at hb
      · rename_i cs hc
        cases hb
        exact (EnvP.bind h t hc).cons y ha
      all_goals cases hb
end

/-- The question in environments related by `EnvP` that ask the same, of parts of the second that are of
`OperOk` and `TyOk`, and assumptions of related environments. -/
inductive QRel (Ws : Oracle → Prop) (A : Ask) (O : Oracle) (P : Program) (l : Leaf) : Question → Question → Prop
  | asm_holds {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {p : Expr} (hs : ScopeOk P l GT σ tys) (hp : assumedAt GT σ Γ p = true)
      (ha : leafAsms l tys Γ p) (hv : eqVarsE (pCs P) (pSs P) Γ p = false)
      (he : TEnvq Ws P l Γ vs1 vs2) (h1 : leafEnv l Γ vs1) (h2 : leafEnv l Γ vs2) (hb1 : CtxBound Γ vs1 p)
      (hb2 : CtxBound Γ vs2 p) :
      QRel Ws A O P l (.assumption_holds P (capture (.Env tys vs1) p) p)
        (.assumption_holds P (capture (.Env tys vs2) p) p)
  | holds {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr} (hs : ScopeOk P l GT σ tys) (he : EnvP Ws P l Γ vs1 vs2)
      (h : OperOk A O P GT σ tys Γ vs2 e) : QRel Ws A O P l (.holds P (.Env tys vs1) e) (.holds P (.Env tys vs2) e)
  | fails {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr} (hs : ScopeOk P l GT σ tys) (he : EnvP Ws P l Γ vs1 vs2)
      (h : OperOk A O P GT σ tys Γ vs2 e) : QRel Ws A O P l (.fails P (.Env tys vs1) e) (.fails P (.Env tys vs2) e)
  | prop_holds {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr} (hs : ScopeOk P l GT σ tys) (he : EnvP Ws P l Γ vs1 vs2)
      (h : PropOk A O P GT σ tys Γ vs2 e) :
      QRel Ws A O P l (.prop_holds P (.Env tys vs1) e) (.prop_holds P (.Env tys vs2) e)
  | prop_fails {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr} (hs : ScopeOk P l GT σ tys) (he : EnvP Ws P l Γ vs1 vs2)
      (h : PropOk A O P GT σ tys Γ vs2 e) :
      QRel Ws A O P l (.prop_fails P (.Env tys vs1) e) (.prop_fails P (.Env tys vs2) e)
  | has_type {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {v : Value} {T : Ty} (hs : ScopeOk P l GT σ tys) (he : EnvP Ws P l Γ vs1 vs2)
      (h : TyOk A O P GT σ tys Γ vs2 T) :
      QRel Ws A O P l (.has_type P (.Env tys vs1) v T) (.has_type P (.Env tys vs2) v T)
  | have_types {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {xs : List Value} {Ts : List Ty} (hs : ScopeOk P l GT σ tys)
      (he : EnvP Ws P l Γ vs1 vs2) (h : ∀ T ∈ Ts, TyOk A O P GT σ tys Γ vs2 T) :
      QRel Ws A O P l (.have_types P (.Env tys vs1) xs Ts) (.have_types P (.Env tys vs2) xs Ts)
  | params_have_types {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {xs : List Value} {ps : List Param} (hs : ScopeOk P l GT σ tys)
      (he : EnvP Ws P l Γ vs1 vs2) (h : OperandsOk A O P GT σ tys Γ vs2 ps) :
      QRel Ws A O P l (.params_have_types P (.Env tys vs1) xs ps) (.params_have_types P (.Env tys vs2) xs ps)
  | all_have_type {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {xs : List Value} {T : Ty} (hs : ScopeOk P l GT σ tys) (he : EnvP Ws P l Γ vs1 vs2)
      (h : TyOk A O P GT σ tys Γ vs2 T) :
      QRel Ws A O P l (.all_have_type P (.Env tys vs1) xs T) (.all_have_type P (.Env tys vs2) xs T)
  | bag_has_type {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {xs : List BagEntry} {T : Ty} (hs : ScopeOk P l GT σ tys) (he : EnvP Ws P l Γ vs1 vs2)
      (h : TyOk A O P GT σ tys Γ vs2 T) :
      QRel Ws A O P l (.bag_has_type P (.Env tys vs1) xs T) (.bag_has_type P (.Env tys vs2) xs T)
  | map_has_type {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {xs : List MapEntry} {T U : Ty} (hs : ScopeOk P l GT σ tys)
      (he : EnvP Ws P l Γ vs1 vs2) (h : TyOk A O P GT σ tys Γ vs2 T) (hu : TyOk A O P GT σ tys Γ vs2 U) :
      QRel Ws A O P l (.map_has_type P (.Env tys vs1) xs T U) (.map_has_type P (.Env tys vs2) xs T U)
  | function_has_type {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {f : Value} {Ts : List Ty} {U : Ty} (hs : ScopeOk P l GT σ tys)
      (he : EnvP Ws P l Γ vs1 vs2) (h : TyOk A O P GT σ tys Γ vs2 (.FunctionType Ts U)) :
      QRel Ws A O P l (.function_has_type P (.Env tys vs1) f Ts U) (.function_has_type P (.Env tys vs2) f Ts U)
  | function_terminates {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
      {tys : List TypeBinding} {vs1 vs2 : List Binding} {f : Value} {Ts : List Ty} (hs : ScopeOk P l GT σ tys)
      (he : EnvP Ws P l Γ vs1 vs2) (h : ∀ T ∈ Ts, TyOk A O P GT σ tys Γ vs2 T) :
      QRel Ws A O P l (.function_terminates P (.Env tys vs1) f Ts) (.function_terminates P (.Env tys vs2) f Ts)
  | pi_has_type {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {f : Value} {ps : List Param} {U : Ty} (hs : ScopeOk P l GT σ tys)
      (he : EnvP Ws P l Γ vs1 vs2) (h : TyOk A O P GT σ tys Γ vs2 (.PiType ps U)) :
      QRel Ws A O P l (.pi_has_type P (.Env tys vs1) f ps U) (.pi_has_type P (.Env tys vs2) f ps U)
  | pi_terminates {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {f : Value} {ps : List Param} (hs : ScopeOk P l GT σ tys)
      (he : EnvP Ws P l Γ vs1 vs2) (h : OperandsOk A O P GT σ tys Γ vs2 ps) :
      QRel Ws A O P l (.pi_terminates P (.Env tys vs1) f ps) (.pi_terminates P (.Env tys vs2) f ps)
  | sigma_has_type {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {xs : List Value} {ps : List Param} {U : Ty} (hs : ScopeOk P l GT σ tys)
      (he : EnvP Ws P l Γ vs1 vs2) (h : TyOk A O P GT σ tys Γ vs2 (.SigmaType ps U)) :
      QRel Ws A O P l (.sigma_has_type P (.Env tys vs1) xs ps U) (.sigma_has_type P (.Env tys vs2) xs ps U)

/-- What a program assumes about function values is well-founded: in the environments that bind values of
type-checked closures, each assumption is strictly determined, and its parts are of `PropOk`. -/
def AsmsFounded (A : Ask) (O : Oracle) (P : Program) (l : Leaf) : Prop :=
  ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding}
    {p : Expr}, ScopeOk P l GT σ tys → assumedAt GT σ Γ p = true → leafAsms l tys Γ p →
    eqVarsE (pCs P) (pSs P) Γ p = false → leafEnv l Γ vs → CtxBound Γ vs p →
    (∃ β, O.DetS (.assumption_holds P (capture (.Env tys vs) p) p) β) ∧
      PropOk A O P GT σ tys Γ (cvars tys vs p) p

end Inox.Joined
