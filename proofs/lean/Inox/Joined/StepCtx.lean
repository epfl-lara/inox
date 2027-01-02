/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Joined.AlwaysValued
public import Inox.Joined.EqCov
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.GtOf
public import Inox.Joined.InlineLets
public import Inox.Joined.LeftOut
public import Inox.Joined.LetSteps
public import Inox.Joined.NeverStuck
public import Inox.Joined.OperandLam
public import Inox.Joined.ArithOperands
public import Inox.Joined.OwnNames
public import Inox.Joined.SimStep
public import Inox.Joined.SplitCheck
public import Inox.Joined.SplitProp
public import Inox.Joined.TcvOfTyped
public import Inox.Joined.UnfoldProp
public import Inox.Joined.MergedAssumptions
public import Inox.Joined.UnfoldStep
public import Inox.Joined.TupleEta
public import Inox.Joined.AdtEta
public import Inox.Joined.AlphaStep
public import Inox.Joined.CallSteps
public import Inox.LamBodies
public import Inox.Steps.TesterTy
public import Inox.Steps.Values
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
# Steps inside of the arguments of calls, in the constraints

`stepIn` takes a step at any position of a term whose variables have values of type-checked
closures. The types of the functions that a term calls are those that `gt` gives for the term. Here this
is a step of a simplification (`stepC`): on the way to the term, through the
connectives, the quantifiers and the lets around it, the types of the variables are kept (`parCtx`,
`stepLetCtx`), and in the term the step is one of a rule that keeps the value of what it rewrites
(`oneWay`). Where the instances of a quantifier that get stuck don't count, the step also keeps
these (`stepRoot`).

The evaluator of the proofs answers the assumptions of propositions by what it finds itself. It is
the evaluation of the oracle of these answers (`mixAns`), so the runs before and after the step are
compared for this oracle. Its answers to other questions are free, as evaluation doesn't ask them.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Closures Follow
open Inox.Simplified (Res4 res4 Fact Step ruleCheck revCheck revCheck_equiv ruleCheck_refines OfTy primValue)

/-- The answers of the evaluator of the proofs to the assumptions of propositions, and those of the
oracle to the other questions. Evaluation only asks for the assumptions. -/
noncomputable def mixAns (O : Oracle) (P : Program) : Question → Bool
  | .assumption_holds P' env p => Inox.FMono.qaOf (asmC noGraph O P) (.assumption_holds P' env p)
  | .assumption_fails P' env p => Inox.FMono.qaOf (asmC noGraph O P) (.assumption_fails P' env p)
  | q => O.answer q

theorem feval_mix {O : Oracle} {P : Program} (n : Int) (env : Env) (e : Expr) :
    feval noGraph O P n env e = eval (O.withAnswers (mixAns O P)) P true n env e := by
  rw [Inox.FMono.feval_eq_asmC, ← Inox.QEquiv.eval_with_eq]
  exact eval_with_congr (qa := Inox.FMono.qaOf (asmC noGraph O P)) (qa' := mixAns O P) (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) n env e

/-- The evaluator of the proofs with the assignment `A` of truth to the assumptions is the evaluation of the
oracle of the answers `qa`. -/
def AnsAsm (O : Oracle) (P : Program) (A : Asm) (qa : Question → Bool) : Prop :=
  ∀ (n : Int) (env : Env) (e : Expr), fevalA A noGraph O P n env e = eval (O.withAnswers qa) P true n env e

theorem ansAsm_mix {O : Oracle} {P : Program} : AnsAsm O P (asmC noGraph O P) (mixAns O P) := feval_mix

/-! ## The types of the variables -/

/-- The variables of `Γ` have values of type-checked closures of their types, and no type argument
binds a type parameter. -/
def CtxH (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (env : Env) : Prop :=
  ∃ vars, env = .Env [] vars ∧ ∀ x T, ibVarTy Γ x = some T →
    ∃ v, lookup_var vars x = .Ok v ∧ TCW O P (erase T) v

/-- Whether the values of the type are of type-checked closures, in the programs of the functions
`fns`. -/
def ctxTy (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  tcvTy ss (tcvSorts cs ss) (erase T) ||
    ((cs.all fun | .Constructor _ _ fs => HasPsOk ss fs) && HasTyOk ss T && eqCovFs fns cs ss (erase T))

/-- `Γ` without the variables `xs`. -/
def dropCtx (xs : List Id) (Γ : List (Id × Ty)) : List (Id × Ty) :=
  Γ.filter fun p => !xs.contains p.1

/-- The types of the parameters `ps`, where their values are of type-checked closures. -/
def parTys (ok : Ty → Bool) : List Param → List (Id × Ty)
  | [] => []
  | .Param x T :: ps => (if ok T then [(x, T)] else []) ++ dropCtx [x] (parTys ok ps)

/-- The types of the variables in the body of a quantifier over `ps`. -/
def parCtx (ok : Ty → Bool) (Γ : List (Id × Ty)) (ps : List Param) : List (Id × Ty) :=
  parTys ok ps ++ dropCtx (param_ids ps) Γ

/-- Whether the free variables of `e` are in `Γ`. -/
def inCtx (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  (fvE e).all fun x => (ibVarTy Γ x).isSome

/-- The types of the variables in the body of a let of `v` for `x`. -/
def stepLetCtx (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (Γ : List (Id × Ty))
    (x : Id) (v : Expr) : List (Id × Ty) :=
  match if inCtx Γ v then tcE cs ss (gt v) [] Γ v else none with
  | some T => (x, T) :: dropCtx [x] Γ
  | none => dropCtx [x] Γ

theorem ibVarTy_or {Γ Δ : List (Id × Ty)} {x : Id} :
    ibVarTy (Γ ++ Δ) x = (ibVarTy Γ x).or (ibVarTy Δ x) := by
  induction Γ with
  | nil => simp [ibVarTy]
  | cons p Γ ih =>
    obtain ⟨y, T⟩ := p
    simp only [List.cons_append, ibVarTy]
    split
    · simp
    · exact ih

theorem ibVarTy_pair {x : Id} {T : Ty} : ∀ {Γ : List (Id × Ty)}, ibVarTy Γ x = some T → (x, T) ∈ Γ
  | [], h => by simp [ibVarTy] at h
  | (y, U) :: Γ, h => by
    simp only [ibVarTy] at h
    split at h
    · next e => cases h; subst e; exact .head _
    · exact .tail _ (ibVarTy_pair h)

theorem ibVarTy_drop {xs : List Id} {Γ : List (Id × Ty)} {x : Id} {T : Ty}
    (h : ibVarTy (dropCtx xs Γ) x = some T) : x ∉ xs ∧ ibVarTy Γ x = some T := by
  induction Γ with
  | nil => simp [dropCtx, ibVarTy] at h
  | cons p Γ ih =>
    obtain ⟨y, U⟩ := p
    by_cases hy : y ∈ xs
    · have h := ih (by simpa [dropCtx, List.filter_cons, hy] using h)
      refine ⟨h.1, ?_⟩
      simp only [ibVarTy]
      rw [ite_eq_right fun e : x = y => h.1 (e ▸ hy)]
      exact h.2
    · replace h : ibVarTy ((y, U) :: dropCtx xs Γ) x = some T := by
        simpa [dropCtx, List.filter_cons, hy] using h
      simp only [ibVarTy] at h ⊢
      split at h
      · next e => subst e; exact ⟨hy, by simpa using h⟩
      · next e => rw [ite_eq_right e]; exact ih h

section
variable {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.Answered)

theorem ctxH_drop {Γ : List (Id × Ty)} {xs : List Id} {vars vars' : List Binding}
    (h : CtxH O P Γ (.Env [] vars)) (hv : ∀ y, y ∉ xs → lookup_var vars' y = lookup_var vars y) :
    CtxH O P (dropCtx xs Γ) (.Env [] vars') := by
  obtain ⟨_, e, h⟩ := h
  cases e
  refine ⟨_, rfl, fun x T hx => ?_⟩
  obtain ⟨hx, hT⟩ := ibVarTy_drop hx
  rw [hv x hx]
  exact h x T hT

include hO hTW in
theorem tcv_of_ctxTy {T : Ty} (hT : ctxTy (progFuns P) (pCs P) (pSs P) T = true) {E : List Binding} {v : Value}
    (h : openAns O (.has_type P (.Env [] E) v T) = true) : TCW O P (erase T) v := by
  simp only [ctxTy, Bool.or_eq_true, Bool.and_eq_true] at hT
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  rcases hT with hT | ⟨⟨hF, hT⟩, hQ⟩
  · have := tcv_of_typed (A := .none O) hO hTW v [] T E (by rw [QEquiv.resolveT_nil]; exact hT) (open_type hTW h)
    rwa [QEquiv.resolveT_nil] at this
  · have := tcv_of_parts (A := .none O) hO hTW (hasTy_parts (hasTyFieldsB_ok hF)) v [] T E
      (by rw [QEquiv.resolveT_nil]; exact ⟨by rw [hasTyOk_erase]; exact hT, eqCovFs_ok hQ⟩) (open_type hTW h)
    rwa [QEquiv.resolveT_nil] at this

include hO hTW in
theorem parTys_hold {vars : List Binding} :
    ∀ {ps : List Param} {vs : List Value} {vars' bs : List Binding},
      openAns O (.params_have_types P (.Env [] vars') vs ps) = true →
      bind_all (param_ids ps) vs = .Ok bs →
      CtxH O P (parTys (ctxTy (progFuns P) (pCs P) (pSs P)) ps) (.Env [] (append_env bs vars))
  | [], _, _, _, _, _ => ⟨_, rfl, fun x T h => by simp [parTys, ibVarTy] at h⟩
  | .Param x T :: ps, [], _, _, _, hb => by simp [param_ids, bind_all] at hb
  | .Param x T :: ps, v :: vs, vars', bs, hp, hb => by
    have hp := open_params hTW hp
    simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at hp
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs =>
      cases hb
      have ih := ctxH_drop (xs := [x]) (vars' := .Binding x v :: append_env bs' vars)
        (parTys_hold (vars := vars) hp.2 hbs) fun y hy => by
          simp only [List.mem_singleton] at hy
          simp only [lookup_var, hy, dite_false]
      obtain ⟨_, e, ih⟩ := ih
      cases e
      refine ⟨_, rfl, fun y U hy => ?_⟩
      simp only [append_env]
      rw [parTys, ibVarTy_or] at hy
      rcases Option.or_eq_some_iff.1 hy with hy | ⟨_, hy⟩
      · split at hy
        · next hT =>
          simp only [ibVarTy] at hy
          split at hy
          · next e =>
            cases hy; subst e
            exact ⟨v, by simp [lookup_var], tcv_of_ctxTy hO hTW hT hp.1⟩
          · cases hy
        · simp [ibVarTy] at hy
      · exact ih y U hy
    · cases hb
    · cases hb

include hO hTW in
theorem parCtx_hold (Γ : List (Id × Ty)) (ps : List Param) :
    BodyCtx O P (CtxH O P Γ) (CtxH O P (parCtx (ctxTy (progFuns P) (pCs P) (pSs P)) Γ ps)) ps := by
  intro tys vars vars' vs bs hH hvs hb
  obtain ⟨_, e, hv⟩ := id hH
  cases e
  have h1 : openAns O (.params_have_types P (.Env [] vars') vs ps) = true := by
    simp only [openAns, decide_eq_true_eq]
    intro hd
    exact absurd ((hTW.detC _ _ hd).symm.trans (hvs ⟨_, hd⟩)) (by simp)
  obtain ⟨_, e, h1⟩ := parTys_hold hO hTW (vars := vars) h1 hb
  cases e
  obtain ⟨_, e, h2⟩ := ctxH_drop (vars' := append_env bs vars) hH
    fun y hy => Inox.Bridge.lookup_bind_not vars hb hy
  cases e
  refine ⟨_, rfl, fun x T hx => ?_⟩
  rw [parCtx, ibVarTy_or] at hx
  rcases Option.or_eq_some_iff.1 hx with hx | ⟨_, hx⟩
  · exact h1 x T hx
  · exact h2 x T hx

theorem inCtx_free {Γ : List (Id × Ty)} {e : Expr} (h : inCtx Γ e = true) {x : Id}
    (hx : occurs_free x e = true) : (ibVarTy Γ x).isSome = true :=
  List.all_eq_true.1 h x (fvE_sound e hx)

theorem ctxH_bound {Γ : List (Id × Ty)} {vars : List Binding} (h : CtxH O P Γ (.Env [] vars))
    {e : Expr} (hi : inCtx Γ e = true) : CtxBound Γ vars e ∧ CtxW O P Γ vars := by
  obtain ⟨_, e, h⟩ := h
  cases e
  refine ⟨fun x hx => ⟨fun hs => ?_, fun _ => inCtx_free hi hx⟩, fun x T a hx ha => ?_⟩
  · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨v, hv, _⟩ := h x T hT
    exact ⟨v, hv⟩
  · obtain ⟨v, hv, hT⟩ := h x T hx
    rw [ha] at hv
    cases hv
    exact hT

include hO in
theorem stepLetCtx_hold {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e))
    (Γ : List (Id × Ty)) (x : Id) (v : Expr) (n : Int) (env : Env) (w : Value)
    (hH : CtxH O P Γ env) (hw : feval noGraph O P n env v = .Ok w) :
    CtxH O P (stepLetCtx (pCs P) (pSs P) gt Γ x v) (env_bind env x w) := by
  obtain ⟨vars, rfl, hv⟩ := id hH
  have hd : CtxH O P (dropCtx [x] Γ) (.Env [] (.Binding x w :: vars)) :=
    ctxH_drop hH fun y hy => by
      simp only [List.mem_singleton] at hy
      simp only [lookup_var, hy, dite_false]
  simp only [env_bind, stepLetCtx]
  split
  · next T hT =>
    simp only [Option.ite_none_right_eq_some] at hT
    obtain ⟨hB, hV⟩ := ctxH_bound hH hT.1
    rw [feval_mix] at hw
    have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
    have := tcv_eval_sub hE.rest hE.call n (hG v) hT.2
      (fun x T a hx ha => tcv_oracle (hV x T a hx ha)) hB tyAgree_nil hw
    obtain ⟨_, e, hd⟩ := hd
    cases e
    refine ⟨_, rfl, fun y U hy => ?_⟩
    simp only [ibVarTy] at hy
    split at hy
    · next e => subst e; cases hy; exact ⟨w, by simp [lookup_var], tcv_oracle this⟩
    · exact hd y U hy
  · exact hd

/-! ## The step in the term -/

theorem partStep_mono {S : Prop} {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hA : InstAgree GT GT')
    {σ Γ : List (Id × Ty)} {Fs : List Fact} {e e' : Expr} (h : PartStep O P S GT σ Γ Fs e e') :
    PartStep O P S GT' σ Γ Fs e e' :=
  ⟨h.1.imp fun _ => tcE_mono hA _ _ _, h.2⟩

/-- A step that instances allow is one with instances that have the same types. -/
theorem xr_mono {S : Prop} {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hA : InstAgree GT GT')
    {σ Γ : List (Id × Ty)} {Fs : List Fact} {e e' : Expr} (h : XR O P S GT σ Γ Fs e e') :
    XR O P S GT' σ Γ Fs e e' := by
  induction h with
  | root h => exact .root (partStep_mono hA h)
  | op hv hv' _ ih => exact .op hv hv' ih
  | letVal _ ih => exact .letVal ih
  | letBody hT _ ih => exact .letBody (tcE_mono hA _ _ _ hT) ih
  | lambda _ ih => exact .lambda ih
  | ifC _ ih => exact .ifC ih
  | ifT _ ih => exact .ifT ih
  | ifF _ ih => exact .ifF ih
  | assumeC _ ih => exact .assumeC ih
  | assumeB _ ih => exact .assumeB ih
  | impliesC _ ih => exact .impliesC ih
  | impliesB _ ih => exact .impliesB ih
  | propAssume _ ih => exact .propAssume ih
  | and _ ih => exact .and ih
  | or _ ih => exact .or ih

/-- The bindings of the variables of `Γ`. -/
def keepVars (Γ : List (Id × Ty)) : List Binding → List Binding
  | [] => []
  | .Binding x v :: vs =>
    if (ibVarTy Γ x).isSome then .Binding x v :: keepVars Γ vs else keepVars Γ vs

theorem lookup_keep {Γ : List (Id × Ty)} {x : Id} : ∀ {vs : List Binding},
    ((ibVarTy Γ x).isSome = true → lookup_var (keepVars Γ vs) x = lookup_var vs x) ∧
      ((ibVarTy Γ x).isSome = false → ∀ a, lookup_var (keepVars Γ vs) x ≠ .Ok a)
  | [] => by simp [keepVars, lookup_var]
  | .Binding y v :: vs => by
    have ih := lookup_keep (Γ := Γ) (x := x) (vs := vs)
    constructor <;> intro hx <;> simp only [keepVars] <;> by_cases hxy : x = y
    · subst hxy; simp [hx, lookup_var]
    · split <;> simp only [lookup_var, hxy, dite_false] <;> exact ih.1 hx
    · subst hxy; simpa [hx] using ih.2 hx
    · split
      · simp only [lookup_var, hxy, dite_false]; exact ih.2 hx
      · exact ih.2 hx

/-- The facts of the variables of `Γ`. -/
def ctxFacts (Γ : List (Id × Ty)) : List Fact :=
  Γ.flatMap fun p => match ibVarTy Γ p.1 with
    | some T => .typed p.1 T :: if primOf T then [.prim p.1] else []
    | none => []

theorem ctxFacts_hold {A : Asm} {Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding}
    (hB : Bnd Γ vs) (hV : CtxW O P Γ vs) {n : Int} :
    ∀ f ∈ ctxFacts Γ, f.Holds (A := A) O P n (.Env tys vs) := by
  intro f hf
  obtain ⟨⟨x, U⟩, _, hf⟩ := List.mem_flatMap.1 hf
  split at hf
  · next T hT =>
    obtain ⟨v, hv⟩ := (hB x).1 (by rw [hT]; rfl)
    have ho := ofTy_of_tcv (hV x T v hT hv)
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨v, hv, by cases P; exact ho⟩
    · split at hf
      · next hp =>
        obtain rfl := List.mem_singleton.1 hf
        exact ⟨v, hv, primOf_value hp ho⟩
      · simp at hf
  · simp at hf

/-- Whether the fact is one of a path (`PathHolds`). -/
def isPath : Fact → Bool
  | .holds _ | .outer _ | .binds _ _ => true
  | _ => false

/-- Whether the fact is one of a path that mentions only variables of `Γ`. -/
def inPath (Γ : List (Id × Ty)) : Fact → Bool
  | .holds e | .outer e => inCtx Γ e
  | .binds x v => (ibVarTy Γ x).isSome && inCtx Γ v
  | _ => false

theorem PathHolds.fact {A : Asm} {qa : Question → Bool} (hm : AnsAsm O P A qa) {env : Env} {f : Fact} (hE : EvalOk (O.withAnswers qa) P)
    (hp : isPath f = true) (h : PathHolds (O.withAnswers qa) P env f) :
    ∃ k, ∀ n, k ≤ n → f.Holds (A := A) O P n env := by
  cases f <;> simp only [isPath, Bool.false_eq_true] at hp
  case binds x v =>
    obtain ⟨m, w, h1, h2⟩ := h
    exact ⟨m, fun n hn => ⟨w, h1, by rw [← h2]; exact (hm n env v).trans (by
      rw [h2]; exact (hE.eval hn v env).ok h2)⟩⟩
  all_goals
    obtain ⟨m, h⟩ := h
    exact ⟨m, fun n hn => (hm n env _).trans ((hE.eval hn _ env).ok h)⟩

/-- The facts of a path hold together with enough fuel. -/
theorem pathH_facts {A : Asm} {qa : Question → Bool} (hm : AnsAsm O P A qa) {env : Env} (hE : EvalOk (O.withAnswers qa) P) : ∀ {Fs : List Fact},
    PathH (O.withAnswers qa) P Fs env →
      ∃ k, ∀ n, k ≤ n → ∀ f ∈ Fs.filter isPath, f.Holds (A := A) O P n env
  | [], _ => ⟨0, fun _ _ f hf => by simp at hf⟩
  | g :: Fs, h => by
    obtain ⟨k, hk⟩ := pathH_facts hm hE (Fs := Fs) fun f hf => h f (.tail _ hf)
    by_cases hg : isPath g = true
    · obtain ⟨k', hk'⟩ := (h g (.head _)).fact hm hE hg
      refine ⟨max k k', fun n hn f hf => ?_⟩
      rw [List.filter_cons_of_pos hg] at hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact hk' n (Int.le_trans (Int.le_max_right _ _) hn)
      · exact hk n (Int.le_trans (Int.le_max_left _ _) hn) f hf
    · exact ⟨k, fun n hn f hf => hk n hn f (by rwa [List.filter_cons_of_neg hg] at hf)⟩

/-- Facts are ones of a path. -/
theorem Fact.Holds.path {env : Env} {f : Fact} {n : Int} (h : f.Holds O P n env) :
    PathHolds (O.withAnswers (mixAns O P)) P env f := by
  cases f <;> try trivial
  case holds e => exact ⟨n, (feval_mix n env e).symm.trans h⟩
  case outer e => exact ⟨n, (feval_mix n env e).symm.trans h⟩
  case binds x v =>
    obtain ⟨w, h1, h2⟩ := h
    exact ⟨n, w, h1, (feval_mix n env v).symm.trans h2⟩

section
variable (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))

/-- Whether a step of the rule from `t` to `t'` keeps the value of `t`. -/
def oneWay (rule : String) (Fs : List Fact) (t t' : Expr) : Bool :=
  ruleCheck cs ss rule Fs t t' || Inox.Steps.stepCheck rule Fs t t' ||
    rule == "beta" && (betaCheck t t' || betaVarCheck t t' || betaLetsCheck t t') ||
    rule == "logic" && (letLitCheck t t' || testerCheck t t' || Inox.Steps.TesterTy.testerTy cs Fs t t') ||
    (rule == "evaluate" || rule == "unfold" || rule == "rename") && memberCheck cs ss Fs t t'

/-- Whether the term `t` never gets stuck, where the variables of `Γ` have values: it is of a form
that never does (`noStuck`), or it always has a value (`valued`). -/
def freeOfStuck (fns : List FunDef) (Γ : List (Id × Ty)) (t : Expr) : Bool :=
  Inox.Closures.noStuck fns cs (noInvCtor cs ss) (Γ.map Prod.fst) 1000 t || valued fns cs ss GT 200 [] {} Γ t

/-- The expressions that `e` always evaluates, `n` deep: they have values where `e` has one. -/
def strictSubs : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => e :: (Inox.Steps.Data.strictArgs e).flatMap (strictSubs n)

/-- Whether `t0` has a value where `t` has one, and always if `keep`, as its form and its types say
(`valued`): a sum has one where its operands do. -/
def valuedWith (fns : List FunDef) (keep : Bool) (Γ : List (Id × Ty)) (t t0 : Expr) : Bool :=
  valued fns cs ss GT 200 [] { vals := if keep then [] else strictSubs 1000 t } Γ t0

/-- Whether `e` type checks as a Boolean. -/
def isBoolE (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  match tcE cs ss GT [] Γ e with
  | some .BooleanType => true
  | _ => false

/-- Whether the Boolean `a` is never `false`: it is `true` under lets, or it tests a value of a sort
for the only constructor of the sort. -/
def neverFalse (Γ : List (Id × Ty)) : Expr → Bool
  | .Let _ _ a => trueUnder a
  | .BooleanLiteral b => b
  | .IsConstructor a c => match tcE cs ss GT [] Γ a with
    | some (.ADTType s _) => cs.all fun | .Constructor d s' _ => s' != s || d == c
    | _ => false
  | _ => false
where
  /-- Whether the term is `true` under lets. -/
  trueUnder : Expr → Bool
    | .Let _ _ a => trueUnder a
    | .BooleanLiteral b => b
    | _ => false

/-- The results that the atom `a` may have (`atomRes`), where the variables have values of the types
`Γ`. -/
def possRes (fns : List FunDef) (Γ : List (Id × Ty)) (a : Expr) : List Res4 :=
  if isNeg a then [.val true, .val false, .stuck, .oof]
  else
  let bool := isBoolE cs ss GT Γ a
  .val true :: (if neverFalse cs ss GT Γ a then [] else [.val false]) ++
    (if bool && freeOfStuck cs ss GT fns Γ a then [] else [.stuck]) ++
    (if bool && valued fns cs ss GT 200 [] {} Γ a then [] else [.oof])

/-- Whether the terms compare as those of `byCases`, both Booleans or `t` of another type. -/
def casesCheck (fns : List FunDef) (keep : Bool) (Γ : List (Id × Ty)) (Fs : List Fact)
    (t t' : Expr) : Bool :=
  let b := isBoolE cs ss GT Γ t
  (!b || isBoolE cs ss GT Γ t') &&
    byCases keep b (possRes cs ss GT fns Γ) (Fs.filterMap Fact.expr?) t t'

/-- Whether the propositions compare as those of `propCases`, where the types of the variables that
`Γ` has are known, or whether they match up to the unfolding of a call (`matchCheck`), or assume the
same propositions and conditions (`mergeP`). -/
def propCheck (fns : List FunDef) (Γ : List (Id × Ty)) (Fs : List Fact) (t t' : Expr) : Bool :=
  matchCheck fns t t' || mergeP false t t' ||
  propCases (fun a => if inCtx Γ a then possRes cs ss GT fns Γ a else [.val true, .val false, .stuck, .oof])
    (fun e => inCtx Γ e && isBoolE cs ss GT Γ e) (Fs.filterMap Fact.expr?) t t'

/-- `tuple`: the tuple of the components of `t'`, whose type is a tuple type of as many components
(`tupleOfSels`), whatever `t'` is. -/
def tupleEtaT (Γ : List (Id × Ty)) (t t' : Expr) : Bool :=
  match tcE cs ss GT [] Γ t' with
  | some (.TupleType Ts) => tupleOfSels Ts.length t t'
  | _ => false

/-- Every constructor of the sort `s` is `c`. -/
def soleCtor (s c : Id) : Bool :=
  cs.all fun | .Constructor d s' _ => s' != s || d == c

/-- `eta`: the construction `t` of the fields of `t'`, of a sort without invariant, of the type of
`t'`, for any type arguments and any `t'` (`adtOfSels`). With `keep`, every value of the sort is of
the constructor. -/
def adtEtaT (keep : Bool) (Γ : List (Id × Ty)) (t t' : Expr) : Bool :=
  match t, tcE cs ss GT [] Γ t, tcE cs ss GT [] Γ t' with
  | .ADT c _ _, some (.ADTType s A), some U =>
    tyBeq (.ADTType s A) U && noInvCtor cs ss c && adtOfSels cs t t' && (!keep || soleCtor cs s c)
  | _, _, _ => false

/-- The result of the step `s` of the term `t`, for variables of the types `Γ` and under the facts
`Gs` of the path, if the term type checks and the step keeps its value. With `keep`, the result also
gets stuck where the term does: the rule has the same results (`revCheck`), the term never gets stuck, as
its form or the lets of the path say (`valuedBy`), or the result keeps what may get stuck in it (`keepsStuck`). A call may be unfolded (`unfoldCheck`),
and an unfolding may go back, as may a rule with the same results or one from a term that has a value where
`t` does (`valuedWith`). A tuple of the components of a term of a tuple type is the term
(`tupleEtaT`), and so is a construction of its fields (`adtEtaT`). A step of any rule is one where the
results of the conditions in the two terms make them the same (`casesCheck`), and one may use the
functions of the program and the values that the facts give (`Steps.Values`), as `eta` of a call whose
results are constructions. A term without variables may have the literal that it evaluates to (`closedCheck`). -/
def stepRootV (fns : List FunDef) (s : Step) (keep : Bool) (Γ : List (Id × Ty)) (Gs : List Fact)
    (t : Expr) : Option Expr :=
  let Fs := ctxFacts Γ ++ Gs.filter isPath
  let free := fun a => freeOfStuck cs ss GT fns Γ a || Inox.Steps.Valued.valuedBy Fs (Γ.map Prod.fst) 1000 a
  if (tcE cs ss GT [] Γ t).isSome && ((oneWay cs ss s.rule Fs t s.result || Inox.LamBodies.closedCheck cs ss fns t s.result) &&
      (!keep || revCheck cs ss s.rule Fs t s.result || free t ||
        keepsStuck cs (noInvCtor cs ss) free t s.result) ||
      oneWay cs ss s.rule Fs s.result t && (revCheck cs ss s.rule Fs s.result t ||
        valuedWith cs ss GT fns keep Γ t s.result) ||
      s.rule == "unfold" && (unfoldCheck fns t s.result || unfoldCheck fns s.result t) ||
      casesCheck cs ss GT fns keep Γ Fs t s.result ||
      (bif keep then Inox.Steps.Values.bothCheck fns cs ss s.rule Fs t s.result
        else Inox.Steps.Values.valCheck fns cs ss s.rule Fs t s.result) ||
      s.rule == "tuple" && tupleEtaT cs ss GT Γ t s.result ||
      s.rule == "eta" && adtEtaT cs ss GT keep Γ t s.result) then some s.result
  else none

/-- Whether `t'` is the result of the step `s` of `t` once variables of their types take the places of
the operands `as` of both (`ArithOperands`): `t` evaluates these, and with `keep`, both terms get stuck
where one of these does. -/
def operandStep (fns : List FunDef) (s : Step) (keep : Bool) :
    List Expr → List (Id × Ty) → List Fact → Expr → Expr → Bool
  | [], Γ, Gs, t, t' => (stepRootV cs ss GT fns { s with result := t' } keep Γ Gs t).isSome
  | a :: as, Γ, Gs, t, t' => match tcE cs ss GT [] Γ a with
    | some T =>
      let z := ArithOperands.newVar Γ
      let u := ArithOperands.absOp z a 1000 t
      let u' := ArithOperands.absOp z a 1000 t'
      (strictSubs 1000 t).any (Inox.Lowered.exprEq 1000 a) &&
        (Inox.Simplified.substL z a 1000 u).any (Inox.Lowered.exprEq 1000 · t) &&
        (Inox.Simplified.substL z a 1000 u').any (Inox.Lowered.exprEq 1000 · t') &&
        (!keep || ArithOperands.leads (fun x => (ibVarTy Γ x).isSome) a 1000 t &&
          ArithOperands.leads (fun x => (ibVarTy Γ x).isSome) a 1000 t') &&
        (tcE cs ss GT [] ((z, T) :: Γ) u).isSome && operandStep fns s keep as ((z, T) :: Γ) (letPath Gs z a) u u'
    | none => false

/-- The result of the step `s` of the term `t` (`stepRootV`), whose operands may be any terms
(`operandStep`). -/
def stepRoot (fns : List FunDef) (s : Step) (keep : Bool) (Γ : List (Id × Ty)) (Gs : List Fact)
    (t : Expr) : Option Expr :=
  if (stepRootV cs ss GT fns s keep Γ Gs t).isSome then some s.result
  else
    let as := ArithOperands.distinct t
    if !as.isEmpty && (tcE cs ss GT [] Γ t).isSome &&
      operandStep cs ss GT fns s (keep && !freeOfStuck cs ss GT fns Γ t) as Γ Gs t s.result then some s.result
    else none

end

section
variable (cs : List Constructor) (ss : List ADTSort)

/-- The term `e` after the step `s` at the position `p` of it, inside of the arguments of calls, of
lambdas and of all other terms (`stepIn`), where the facts `Fs` hold, with its type. With `keep`, it
gets stuck where `e` does. -/
def stepAt (gt : Expr → List (Callee × List Ty × List Ty × Ty))
    (fns : List FunDef) (s : Step) (keep : Bool) (Γ : List (Id × Ty)) (Fs : List Fact)
    (p : List Nat) (e : Expr) : Option (Expr × Ty) :=
  let GT := gt (.Tuple [e, s.result])
  (stepIn cs ss GT [] (stepRoot cs ss GT fns s keep) Γ (Fs.filter (inPath Γ)) p e).bind fun e' =>
  if inCtx Γ e && inCtx Γ e' then (tcE cs ss GT [] Γ e').map (e', ·) else none

/-- The Boolean term `e` after the step `s` at the position `p` of it (`stepAt`). -/
def stepArg (gt : Expr → List (Callee × List Ty × List Ty × Ty))
    (fns : List FunDef) (s : Step) (keep : Bool) (Γ : List (Id × Ty)) (Fs : List Fact)
    (p : List Nat) (e : Expr) : Option Expr :=
  if Inox.FMono.propForm e then none
  else match stepAt cs ss gt fns s keep Γ Fs p e with
    | some (e', .BooleanType) => if Inox.FMono.propForm e' then none else some e'
    | _ => none

/-- Whether the body `e` of a quantifier over the variables `B` has no instances that get stuck: it
is of a form that never does (`noStuck`), it always has a value (`valued`), or its calls are of functions,
recursive ones included, whose bodies never get stuck (`callsRun`). -/
def unstuck (gt : Expr → List (Callee × List Ty × List Ty × Ty))
    (fns : List FunDef) (Γ : List (Id × Ty)) (B : List Id) (e : Expr) : Bool :=
  Inox.Closures.noStuck fns cs (noInvCtor cs ss) B 1000 e ||
    inCtx Γ e && (valued fns cs ss (gt e) 200 [] {} Γ e || callsRun fns cs ss Γ e)

/-- The extensional equality, membership or inclusion `e` after the step `s` at the position `p`, inside
of one of its operands, where the facts `Fs` hold: a step that keeps the value of the operand, or one
from an operand of an extensional equality to a lambda that it compares alike (`operandLam`). -/
def stepOperand (fns : List FunDef) (s : Step) (Fs : List Fact) (p : List Nat) (e : Expr) : Option Expr :=
  let r := Inox.Simplified.rewriteAt (fun Fs t => if oneWay cs ss s.rule Fs t s.result then some s.result else none)
    (fun Fs t t' => revCheck cs ss s.rule Fs t t')
  let l (Fs : List Fact) (p : List Nat) (a : Expr) : Option Expr :=
    (r Fs p a).or (if p.isEmpty && operandLam fns a s.result then some s.result else none)
  match p, e with
  | 1 :: p, .ExtEquals a b => (l Fs p a).map (.ExtEquals · b)
  | 2 :: p, .ExtEquals a b => (l Fs p b).map (.ExtEquals a ·)
  | 1 :: p, .ExtElementOfSet a b => (r Fs p a).map (.ExtElementOfSet · b)
  | 2 :: p, .ExtElementOfSet a b => (r Fs p b).map (.ExtElementOfSet a ·)
  | 1 :: p, .ExtSubsetOf a b => (r Fs p a).map (.ExtSubsetOf · b)
  | 2 :: p, .ExtSubsetOf a b => (r Fs p b).map (.ExtSubsetOf a ·)
  | _, _ => none

/-- The body of a quantifier rewritten by `f`, where `K` rewrites the propositions that it assumes,
and what it says under these where that is a proposition. -/
def stepBody (K : List (Id × Ty) → List Fact → List Nat → Expr → Option Expr)
    (f : List (Id × Ty) → List Fact → List Id → List Nat → Expr → Option Expr) :
    List (Id × Ty) → List Fact → List Id → List Nat → Expr → Option Expr
  | Γ, Fs, _, 1 :: p, .PropAssume q a => (K Γ Fs p q).map (.PropAssume · a)
  | Γ, Fs, B, 2 :: p, .PropAssume q a =>
    if Inox.FMono.propForm a then
      ((K Γ Fs p a).filter Inox.FMono.propForm).map (.PropAssume q ·)
    else (stepBody K f Γ Fs B p a).map (.PropAssume q ·)
  | Γ, Fs, B, p, e => f Γ Fs B p e

/-- `e` after the step `s0`, inside of the arguments of calls (`stepArg`) of a term, or of the operands
of an extensional equality (`stepOperand`), under the connectives, the quantifiers and the lets of `e`, or one that keeps the truth of a proposition there
(`truthCheck`, with the checks for total functions where `tot` says that they are, `propCheck`,
and `ev`, which gives the proposition after a step at a position of it, also with the values of the lets in their places, `inlineProp`). Where the instances of quantifiers
that get stuck don't count, the step in the body of a quantifier keeps those that do, unless there are
none. The propositions that such a body assumes are rewritten in the same way, `n` deep. -/
def stepK (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (ev : List (Id × Ty) → Step → Expr → Option Expr)
    (fns : List FunDef) (tot : Bool) (s : Step) (n : Nat) (Γ : List (Id × Ty)) (Fs : List Fact)
    (p : List Nat) (e : Expr) : Option Expr :=
  rewriteH (bodyFacts cs ss) (parCtx (ctxTy fns cs ss)) (stepLetCtx cs ss gt)
    (fun Fs t => if Inox.Steps.InhabProg.truthCheckP cs ss 20 tot s.rule Fs t s.result then some s.result else none)
    (fun Γ Fs p e =>
      let inl := fun (_ : Unit) => inlineProp (bodyFacts cs ss) (parCtx (ctxTy fns cs ss)) (stepLetCtx cs ss gt) Γ Fs e
      (((stepArg cs ss gt fns s false Γ Fs p e).or (stepOperand cs ss fns s Fs p e)).or
        (if p.isEmpty && (let ok := propCheck cs ss (gt (.Tuple [e, s.result])) fns Γ Fs; ok e s.result || ok (inl ()) s.result)
          then some s.result else none)).or
        ((ev Γ { s with pos := p } e).or (if p.isEmpty then ev Γ { s with pos := p } (inl ()) else none)))
    (stepBody (match n with
        | 0 => fun _ _ _ _ => none
        | n + 1 => stepK gt ev fns tot s n)
      fun Γ Fs B p e => stepArg cs ss gt fns s (!(tot || unstuck cs ss gt fns Γ B e)) Γ Fs p e) Γ Fs p e

/-- `e` with the result of the step `s` at its position. -/
def stepPut (gt : Expr → List (Callee × List Ty × List Ty × Ty))
    (Γ : List (Id × Ty)) (e : Expr) (s : Step) : Option Expr :=
  let put := fun p e => stepIn cs ss (gt e) [] (fun _ _ _ => some s.result) Γ [] p e
  rewriteH (fun _ _ => []) (fun _ _ => ()) (fun _ _ _ => ()) (fun _ _ => none)
    (fun _ _ p e => put p e) (fun _ _ _ p e => put p e) () [] s.pos e

/-- `e` after the step `s0`: by the checks at its position (`stepK`), or where the constraints before
and after it match (`matchCheck`), whatever the types of their terms. -/
def stepC (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (ev : List (Id × Ty) → Step → Expr → Option Expr)
    (fns : List FunDef) (tot : Bool) (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr)
    (s0 : Step) : Option Expr :=
  let s := renameStep e s0
  (stepK cs ss gt ev fns tot s 10 Γ Fs s.pos e).or ((stepPut cs ss gt Γ e s).filter (matchCheck fns e))

end

include hO in
theorem oneWay_ok {rule : String} {Fs : List Fact} {t t' : Expr}
    (h : oneWay (pCs P) (pSs P) rule Fs t t' = true) :
    Inox.Simplified.Refines (A := asmC noGraph O P) O P Fs t t' := by
  simp only [oneWay, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((h | h) | ⟨_, (h | h) | h⟩) | ⟨_, (h | h) | h⟩) | ⟨_, h⟩
  · exact ruleCheck_refines hO (by cases P; exact ⟨_, _, _, _, rfl⟩) h
  · exact Inox.Steps.stepCheck_refines hO Inox.FLocal.asmC_local h
  · exact betaCheck_refines hO h
  · exact betaVarCheck_refines hO h
  · exact betaLetsCheck_refines hO h
  · exact letLitCheck_refines hO h
  · exact testerCheck_refines h
  · cases P; exact Inox.Steps.TesterTy.testerTy_refines h
  · cases P; exact memberCheck_refines hO rfl h

include hO hTW in
/-- A step inside of an operand of an extensional equality keeps whether it holds or fails. -/
theorem stepOperand_refines {Γ : List (Id × Ty)} {s : Step} {Fs : List Fact} {p : List Nat} {e e' : Expr}
    (h : stepOperand (pCs P) (pSs P) (progFuns P) s Fs p e = some e') : RefinesH O P (CtxH O P Γ) Fs e e' := by
  have hr : ∀ {p : List Nat} {a a' : Expr}, Inox.Simplified.rewriteAt
      (fun Fs t => if oneWay (pCs P) (pSs P) s.rule Fs t s.result then some s.result else none)
      (fun Fs t t' => revCheck (pCs P) (pSs P) s.rule Fs t t') Fs p a = some a' →
      Inox.Simplified.Refines (A := asmC noGraph O P) O P Fs a a' := fun {p a a'} h => by
    refine Inox.Simplified.rewriteAt_refines hO Inox.FLocal.asmC_local ?_ ?_ Fs p a a' h
    · intro Fs t t' ht
      split at ht
      · next hc => cases ht; exact oneWay_ok hO hc
      · cases ht
    · intro Fs t t' ht hq
      split at ht
      · next hc =>
        cases ht
        have hc := oneWay_ok hO hc
        obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
        exact revCheck_equiv rfl hc hq
      · cases ht
  have key : ∀ {a a' : Expr} {fuel : Int} {env : Env}, (∀ f ∈ Fs, f.Holds O P fuel env) →
      Inox.Simplified.Refines (A := asmC noGraph O P) O P Fs a a' →
      fevalA (asmC noGraph O P) noGraph O P fuel env a ≠ .Stuck →
      fevalA (asmC noGraph O P) noGraph O P fuel env a ≠ .OutOfFuel →
      fevalA (asmC noGraph O P) noGraph O P fuel env a' =
        fevalA (asmC noGraph O P) noGraph O P fuel env a := fun {a a' fuel env} hF h h1 h2 => by
    cases hv : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Ok v => exact h fuel env v hF hv
    | Stuck => exact absurd hv h1
    | OutOfFuel => exact absurd hv h2
  -- an operand of an extensional equality has a value that it compares alike
  have hl : ∀ {p : List Nat} {a a' : Expr}, ((Inox.Simplified.rewriteAt
      (fun Fs t => if oneWay (pCs P) (pSs P) s.rule Fs t s.result then some s.result else none)
      (fun Fs t t' => revCheck (pCs P) (pSs P) s.rule Fs t t') Fs p a).or
        (if p.isEmpty && operandLam (progFuns P) a s.result then some s.result else none)) = some a' →
      ∀ {fuel : Int} {env : Env}, CtxH O P Γ env → (∀ f ∈ Fs, f.Holds O P fuel env) →
      ∀ {v : Value}, fevalA (asmC noGraph O P) noGraph O P fuel env a = .Ok v →
        ∃ v', fevalA (asmC noGraph O P) noGraph O P fuel env a' = .Ok v' ∧
          Inox.Steps.RenameLam.AppSame O P v v' := fun {p a a'} h {fuel env} hH hF {v} hv => by
    rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · exact ⟨v, hr h fuel env v hF hv, .inl rfl⟩
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at h
      obtain ⟨⟨-, hop⟩, rfl⟩ := h
      obtain ⟨vars, rfl, -⟩ := hH
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      exact operandLam_same hO hop hv
  -- so the equalities hold or fail alike
  have he : ∀ {a b a' b' : Expr} {fuel : Int} {env : Env} {r : Bool},
      (∀ {v}, fevalA (asmC noGraph O P) noGraph O P fuel env a = .Ok v →
        ∃ v', fevalA (asmC noGraph O P) noGraph O P fuel env a' = .Ok v' ∧
          Inox.Steps.RenameLam.AppSame O P v v') →
      (∀ {v}, fevalA (asmC noGraph O P) noGraph O P fuel env b = .Ok v →
        ∃ v', fevalA (asmC noGraph O P) noGraph O P fuel env b' = .Ok v' ∧
          Inox.Steps.RenameLam.AppSame O P v v') →
      ftruthA (asmC noGraph O P) noGraph O P fuel env (.ExtEquals a b) = .Ok r →
      ftruthA (asmC noGraph O P) noGraph O P fuel env (.ExtEquals a' b') = .Ok r :=
    fun {a b a' b' fuel env r} ha hb ht => by
    rw [← ht]
    symm
    refine Inox.Steps.RenameLam.ftruth_extEq_same hO hTW ?_ ?_
    all_goals rw [ftruthA] at ht
    · cases hv : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Ok v => exact let ⟨v', h1, h2⟩ := ha hv; .inr ⟨v, v', rfl, h1, h2⟩
      | Stuck => rw [hv] at ht; cases ht
      | OutOfFuel => rw [hv] at ht; cases ht
    · cases hw : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Ok w => exact let ⟨w', h1, h2⟩ := hb hw; .inr ⟨w, w', rfl, h1, h2⟩
      | Stuck => rw [hw] at ht; split at ht <;> cases ht
      | OutOfFuel => rw [hw] at ht; split at ht <;> cases ht
  unfold stepOperand at h
  dsimp only at h
  split at h <;> try (cases h)
  · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact fun fuel env r hF hH ht => ⟨fuel, he (hl ha hH hF) (fun hv => ⟨_, hv, .inl rfl⟩) ht⟩
  · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact fun fuel env r hF hH ht => ⟨fuel, he (fun hv => ⟨_, hv, .inl rfl⟩) (hl ha hH hF) ht⟩
  all_goals
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have ha := hr ha
    intro fuel env r hF _ ht
    refine ⟨fuel, ?_⟩
    rw [ftruthA] at ht ⊢
    rw [key hF ha ?_ ?_]
    · exact ht
    all_goals
      intro hn
      rw [hn] at ht
      first
        | (cases ht)
        | (split at ht <;> cases ht)

theorem ibVarTy_of_mem {Γ : List (Id × Ty)} {x : Id} (h : x ∈ Γ.map Prod.fst) :
    (ibVarTy Γ x).isSome = true := by
  induction Γ with
  | nil => simp at h
  | cons p Γ ih =>
    obtain ⟨y, T⟩ := p
    simp only [ibVarTy]
    split
    · rfl
    · next hx => exact ih ((List.mem_cons.1 h).resolve_left hx)

include hO in
theorem freeOfStuck_ok {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {Γ : List (Id × Ty)}
    {t : Expr} (h : freeOfStuck (pCs P) (pSs P) GT (progFuns P) Γ t = true) {tys : List TypeBinding}
    {vs : List Binding} (hσ : TyAgree [] tys) (hB : Bnd Γ vs)
    (hV : CtxW (O.withAnswers (mixAns O P)) P Γ vs) (n : Int) :
    feval noGraph O P n (.Env tys vs) t ≠ .Stuck := by
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    exact noStuck_never rfl (fun _ _ h => h) (fun c hc tps => construct_noinv' hO rfl hc) 1000 _ t n
      _ h fun x hx => (hB x).1 (ibVarTy_of_mem hx)
  · rw [show progFuns P = pFs P by cases P; rfl] at h
    obtain ⟨v, ⟨k, hk⟩, -⟩ := valued_sound (A := .none O) hE hGT 200 hσ (.inl fun _ _ _ => trivial) {} Γ t vs h lamsOk_none hV (fun x _ => hB x)
      knownV_nil
    intro hst
    rw [feval_mix] at hst
    have h1 := (hE.eval (Int.le_max_left n k) t _).stuck hst
    rw [(hE.eval (Int.le_max_right n k) t _).ok hk] at h1
    cases h1

theorem strictSubs_eval {O : Oracle} {P : Program} {A : Asm} {fuel : Int} {env : Env} : ∀ (n : Nat) (e : Expr) {v : Value},
    fevalA A noGraph O P fuel env e = .Ok v → ∀ a ∈ strictSubs n e, ∃ w, fevalA A noGraph O P fuel env a = .Ok w
  | 0, _, _, _, _, ha => by simp [strictSubs] at ha
  | n + 1, e, v, hv, a, ha => by
    simp only [strictSubs, List.mem_cons, List.mem_flatMap] at ha
    rcases ha with rfl | ⟨k, hk, ha⟩
    · exact ⟨v, hv⟩
    · obtain ⟨w, hw⟩ := Inox.Steps.Data.strictArgs_eval hv k hk
      exact strictSubs_eval n k hw a ha

include hO in
theorem valuedWith_ok {A : Asm} {qa : Question → Bool} (hm : AnsAsm O P A qa) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {Γ : List (Id × Ty)}
    {keep : Bool} {t t0 : Expr} (h : valuedWith (pCs P) (pSs P) GT (progFuns P) keep Γ t t0 = true)
    {tys : List TypeBinding} {vs : List Binding} (hσ : TyAgree [] tys) (hB : Bnd Γ vs)
    (hV : CtxW (O.withAnswers qa) P Γ vs)
    (ht : keep = true ∨ ∃ m v, eval (O.withAnswers qa) P true m (.Env tys vs) t = .Ok v) :
    ∃ m v, eval (O.withAnswers qa) P true m (.Env tys vs) t0 = .Ok v := by
  have hE := evalOk_withAnswers (P := P) hO qa
  rw [valuedWith, show progFuns P = pFs P by cases P; rfl] at h
  have hK : KnownV (.none O) (O.withAnswers qa) P tys
      { vals := if keep then [] else strictSubs 1000 t } vs := by
    refine ⟨fun _ _ _ hf => by simp at hf, fun a ha => ?_, fun _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h, valuedCalls_nil,
      fun _ h => by simp at h⟩
    rcases ht with rfl | ⟨m, v, hv⟩
    · simp at ha
    · cases keep
      · rw [← hm] at hv
        obtain ⟨w, hw⟩ := strictSubs_eval 1000 t hv a ha
        exact ⟨w, m, by rw [← hm]; exact hw⟩
      · simp at ha
  obtain ⟨v, ⟨k, hk⟩, -⟩ := valued_sound (A := .none O) hE hGT 200 hσ (.inl fun _ _ _ => trivial) _ Γ t0 vs h
    lamsOk_none hV (fun x _ => hB x) hK
  exact ⟨k, v, hk⟩

theorem trueUnder_ok {O : Oracle} {P : Program} {k : Int} : ∀ {a : Expr} {env : Env},
    neverFalse.trueUnder a = true → feval noGraph O P k env a ≠ .Ok (.BoolV false)
  | .Let x v a, env, h => by
    simp only [neverFalse.trueUnder] at h
    simp only [fevalA]
    cases feval noGraph O P k env v with
    | Ok w => exact trueUnder_ok h
    | Stuck => simp
    | OutOfFuel => simp
  | .BooleanLiteral b, env, h => by
    simp only [neverFalse.trueUnder] at h
    subst h
    simp [fevalA]

include hO in
theorem isBoolE_ok {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vs : List Binding} (hσ : TyAgree [] tys) (hB : Bnd Γ vs)
    (hV : CtxW (O.withAnswers (mixAns O P)) P Γ vs) {e : Expr}
    (hb : isBoolE (pCs P) (pSs P) GT Γ e = true) (n : Int) (w : Value)
    (hw : feval noGraph O P n (.Env tys vs) e = .Ok w) : ∃ b, w = .BoolV b := by
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  unfold isBoolE at hb
  split at hb
  · next hT =>
    have := tcv_valTy (tcv_eval_sub hE.rest hE.call n hGT hT hV (fun x _ => hB x) hσ
      (by rw [← feval_mix]; exact hw))
    simp only [erase] at this
    cases w <;> simp [valTy, baseV] at this
    exact ⟨_, rfl⟩
  · cases hb

include hO in
/-- `possRes` has the results of the term. -/
theorem possRes_ok {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vs : List Binding} (hσ : TyAgree [] tys) (hB : Bnd Γ vs)
    (hV : CtxW (O.withAnswers (mixAns O P)) P Γ vs) (a : Expr) (r : Res4)
    (h : SettlesTo O P (.Env tys vs) a r) : r ∈ possRes (pCs P) (pSs P) GT (progFuns P) Γ a := by
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  unfold possRes
  split
  · cases r with
    | val b => cases b <;> simp
    | _ => simp
  next hneg =>
  obtain ⟨K, hK⟩ := h
  simp only [atomRes_of (Bool.not_eq_true _ ▸ hneg)] at hK
  have typed : ∀ {e T}, tcE (pCs P) (pSs P) GT [] Γ e = some T → ∀ n w,
      feval noGraph O P n (.Env tys vs) e = .Ok w → valTy (pCs P) (pSs P) (erase T) w = true :=
    fun hT n w hw => tcv_valTy (tcv_eval_sub hE.rest hE.call n hGT hT hV
      (fun x _ => hB x) hσ (by rw [← feval_mix]; exact hw))
  have bool : isBoolE (pCs P) (pSs P) GT Γ a = true → ∀ n w,
      feval noGraph O P n (.Env tys vs) a = .Ok w → ∃ b, w = .BoolV b :=
    isBoolE_ok hO hGT hσ hB hV
  simp only [List.cons_append, List.mem_cons, List.mem_append]
  cases r with
  | val b =>
    cases b
    · refine .inr (.inl (.inl ?_))
      split
      · next hn =>
        exfalso
        have hr := hK K (Int.le_refl _)
        cases hv : feval noGraph O P K (.Env tys vs) a with
        | Ok w =>
          rw [hv] at hr
          cases w <;> simp only [res4, reduceCtorEq, Res4.val.injEq] at hr
          subst hr
          unfold neverFalse at hn
          split at hn
          · exact trueUnder_ok (a := .Let ..) hn hv
          · subst hn; simp [fevalA] at hv
          · next a c =>
            split at hn
            · next s tps hT =>
              simp only [fevalA] at hv
              split at hv
              · next w hw =>
                have hw := typed hT K w hw
                split at hv
                · next d t xs =>
                  simp only [erase, valTy, Bool.and_eq_true] at hw
                  have hw := hw.2
                  split at hw
                  · next Fs hF =>
                    simp only [ctorTys] at hF
                    split at hF
                    · next hc hs =>
                      split at hF
                      · next hs' =>
                        have hm := List.all_eq_true.mp hn _ (lookup_ctor_mem' hc)
                        have hn := lookup_ctor_name hc
                        simp only [Bool.and_eq_true, beq_iff_eq] at hs'
                        simp only [hs'.1, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hm
                        simp [← hm, hn] at hv
                      · cases hF
                    · cases hF
                  · cases hw
                · cases hv
              all_goals cases hv
            · cases hn
          · cases hn
        | Stuck => rw [hv] at hr; cases hr
        | OutOfFuel => rw [hv] at hr; cases hr
      · simp
    · exact .inl rfl
  | stuck =>
    refine .inr (.inl (.inr ?_))
    split
    · next hn =>
      exfalso
      rw [Bool.and_eq_true] at hn
      have hr := hK K (Int.le_refl _)
      cases hv : feval noGraph O P K (.Env tys vs) a with
      | Ok w =>
        obtain ⟨b, rfl⟩ := bool hn.1 K w hv
        rw [hv] at hr; cases hr
      | Stuck => exact freeOfStuck_ok hO hGT hn.2 hσ hB hV _ hv
      | OutOfFuel => rw [hv] at hr; cases hr
    · simp
  | oof =>
    refine .inr (.inr ?_)
    split
    · next hn =>
      exfalso
      rw [Bool.and_eq_true, show progFuns P = pFs P by cases P; rfl] at hn
      obtain ⟨v, ⟨k, hk⟩, -⟩ := valued_sound (A := .none O) hE hGT 200 hσ (.inl fun _ _ _ => trivial) {} Γ a vs
        hn.2 lamsOk_none hV (fun x _ => hB x) knownV_nil
      have h1 := (hE.eval (Int.le_max_right K k) a _).ok hk
      rw [← feval_mix] at h1
      have h2 := hK _ (Int.le_max_left K k)
      rw [h1] at h2
      cases v <;> cases h2
    · simp

include hO in
/-- A step of `casesCheck` keeps the value, and with `keep` what gets stuck. -/
theorem casesCheck_keeps {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {keep : Bool}
    {Γ : List (Id × Ty)} {Fs : List Fact} {t t' : Expr} {tys : List TypeBinding} {vs : List Binding}
    (hσ : TyAgree [] tys) (hB : Bnd Γ vs) (hV : CtxW (O.withAnswers (mixAns O P)) P Γ vs)
    (h : casesCheck (pCs P) (pSs P) GT (progFuns P) keep Γ Fs t t' = true)
    (hF : ∀ f ∈ Fs, ∃ k, ∀ n, k ≤ n → f.Holds O P n (.Env tys vs)) :
    (∀ m v, eval (O.withAnswers (mixAns O P)) P true m (.Env tys vs) t = .Ok v →
      ∃ k, eval (O.withAnswers (mixAns O P)) P true k (.Env tys vs) t' = .Ok v) ∧
    (keep = true → ∀ m, eval (O.withAnswers (mixAns O P)) P true m (.Env tys vs) t = .Stuck →
      ∃ k, eval (O.withAnswers (mixAns O P)) P true k (.Env tys vs) t' = .Stuck) := by
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  simp only [casesCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have bool : ∀ e, isBoolE (pCs P) (pSs P) GT Γ e = true → ∀ n w,
      eval (O.withAnswers (mixAns O P)) P true n (.Env tys vs) e = .Ok w → ∃ b, w = .BoolV b :=
    fun e hb n w hw => isBoolE_ok hO hGT hσ hB hV hb n w (by rw [feval_mix]; exact hw)
  obtain ⟨K, hK⟩ := byCases_sound (P := P) (env := .Env tys vs) hO
    (possRes_ok hO hGT hσ hB hV) (fun f hf => by
      obtain ⟨g, hg, he⟩ := List.mem_filterMap.mp hf
      obtain ⟨k, hk⟩ := hF g hg
      cases g <;> cases he
      exact ⟨k, hk⟩) h.2
  have hK := fun m => hK (max m K) (Int.le_max_right _ _)
  simp only [feval_mix] at hK
  cases hb : isBoolE (pCs P) (pSs P) GT Γ t with
  | false =>
    simp only [hb, Bool.false_eq_true, ite_false] at hK
    exact ⟨fun m v hv => ⟨_, (hK m).1 v ((hE.eval (Int.le_max_left m K) _ _).ok hv)⟩,
      fun hk m hm => ⟨_, (hK m).2 hk ((hE.eval (Int.le_max_left m K) _ _).stuck hm)⟩⟩
  | true =>
    simp only [hb, ite_true] at hK
    have hb' := h.1.resolve_left (by simp [hb])
    refine ⟨fun m v hv => ⟨max m K, ?_⟩, fun hk m hm => ⟨max m K, ?_⟩⟩
    · obtain ⟨b, rfl⟩ := bool t hb m v hv
      have := (hK m).1 b (by rw [(hE.eval (Int.le_max_left m K) _ _).ok hv]; rfl)
      revert this
      cases eval (O.withAnswers (mixAns O P)) P true (max m K) (.Env tys vs) t' with
      | Ok w => cases w <;> simp [res4]
      | _ => simp [res4]
    · have := (hK m).2 hk (by rw [(hE.eval (Int.le_max_left m K) _ _).stuck hm]; rfl)
      cases hr : eval (O.withAnswers (mixAns O P)) P true (max m K) (.Env tys vs) t' with
      | Ok w =>
        obtain ⟨b, rfl⟩ := bool t' hb' _ w hr
        rw [hr] at this; cases this
      | Stuck => rfl
      | OutOfFuel => rw [hr] at this; cases this

omit hO in
theorem valTys_length {cs : List Constructor} {ss : List ADTSort} :
    ∀ {Ts : List Ty} {xs : List Value}, valTys cs ss Ts xs = true → xs.length = Ts.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [valTys] at h
  | _ :: _, [], h => by simp [valTys] at h
  | _ :: _, _ :: _, h => by
    simp only [valTys, Bool.and_eq_true] at h
    simp [valTys_length h.2]

omit hO in
theorem adtEtaT_spec {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Callee × List Ty × List Ty × Ty)} {keep : Bool} {Γ : List (Id × Ty)}
    {t t' : Expr} (h : adtEtaT cs ss GT keep Γ t t' = true) :
    ∃ c tps es s A, t = .ADT c tps es ∧ tcE cs ss GT [] Γ t = some (.ADTType s A) ∧
      tcE cs ss GT [] Γ t' = some (.ADTType s A) ∧ noInvCtor cs ss c = true ∧
      adtOfSels cs t t' = true ∧ (keep = true → soleCtor cs s c = true) := by
  unfold adtEtaT at h
  split at h
  · rename_i hTt hTe
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hU, hi⟩, ha⟩, hk⟩ := h
    have := Inox.tyBeq_eq _ _ hU
    subst this
    exact ⟨_, _, _, _, _, rfl, hTe, hTt, hi, ha, fun hk' => by simpa [hk'] using hk⟩
  · cases h

omit hO in
theorem adt_valTy {cs : List Constructor} {ss : List ADTSort} {s : Id} {A : List Ty} {w : Value}
    (h : valTy cs ss (erase (.ADTType s A)) w = true) :
    ∃ c' xs c0 fs, w = .ADTV c' (erase_all A) xs ∧
      lookup_ctor cs c' = .Ok (.Constructor c0 s fs) ∧ xs.length = fs.length := by
  simp only [erase] at h
  cases w with
  | ADTV c' T xs =>
    rw [valTy] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Fs hF =>
      unfold ctorTys at hF
      split at hF
      · next c0 s' fs _ tparams _ _ hc hs =>
        split at hF
        · next hst =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hst
          obtain ⟨rfl, -⟩ := hst
          cases hF
          refine ⟨c', xs, c0, fs, rfl, hc, ?_⟩
          rw [valTys_length h, erase_all_len, List.length_map, Inox.QEquiv.param_types_length]
        · cases hF
      · cases hF
    · cases h
  | _ => simp [valTy, baseV] at h

include hO in
theorem stepRootV_part {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) (s : Step)
    (keep : Bool) (Γ : List (Id × Ty)) (Gs : List Fact) (e e' : Expr)
    (h : stepRootV (pCs P) (pSs P) GT (progFuns P) s keep Γ Gs e = some e') :
    PartStep (O.withAnswers (mixAns O P)) P (keep = true) GT [] Γ Gs e e' := by
  simp only [stepRootV, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨h, rfl⟩ := h
  rw [Bool.and_eq_true] at h
  obtain ⟨h3, h⟩ := h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  refine ⟨Option.isSome_iff_exists.1 h3, fun tys vs hσ h0 hB hV hF => ?_⟩
  obtain rfl := h0 rfl
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  have typed : ∀ {a T}, tcE (pCs P) (pSs P) GT [] Γ a = some T → ∀ m w,
      eval (O.withAnswers (mixAns O P)) P true m (.Env [] vs) a = .Ok w →
      valTy (pCs P) (pSs P) (erase T) w = true :=
    fun hT m w hw => tcv_valTy (tcv_eval_sub hE.rest hE.call m hGT hT hV (fun x _ => hB x) hσ hw)
  rcases h with (h | h) | h
  swap
  · -- the tuple of the components of a term of a tuple type
    rw [Bool.and_eq_true] at h
    have h := h.2
    unfold tupleEtaT at h
    split at h
    · next Ts hT =>
      have hq : ∀ m, eval (O.withAnswers (mixAns O P)) P true m (.Env [] vs) e =
          eval (O.withAnswers (mixAns O P)) P true m (.Env [] vs) s.result := fun m =>
        tupleOfSels_eval h fun v hv => by
          have := typed hT m v hv
          simp only [erase] at this
          cases v with
          | TupleV W =>
            refine ⟨W, rfl, ?_⟩
            rw [valTy] at this
            rw [← erase_all_len Ts]
            exact valTys_length this
          | _ => simp [valTy, baseV] at this
      exact ⟨fun m v hv => ⟨m, (hq m) ▸ hv⟩, fun _ m hm => ⟨m, (hq m) ▸ hm⟩⟩
    · cases h
  swap
  · -- the construction of the fields of a term of its type
    rw [Bool.and_eq_true] at h
    have h := h.2
    obtain ⟨c, tps, es, s0, A, rfl, hTt, hTe, hi, ha, hk⟩ := adtEtaT_spec h
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    simp only [pCs, pSs] at hTt hTe hi ha hk typed
    have shape := fun {a} (hT : tcE cs ss GT [] Γ a = some (.ADTType s0 A)) m w hw =>
      adt_valTy (cs := cs) (ss := ss) (typed hT m w hw)
    have hlen : ∀ m c0 s1 fs0 T xs, lookup_ctor cs c = .Ok (.Constructor c0 s1 fs0) →
        eval (O.withAnswers (mixAns O _)) (.Program fs cs ss is eqs ft) true m (.Env [] vs) s.result =
          .Ok (.ADTV c T xs) → xs.length = fs0.length := fun m c0 s1 fs0 T xs hc hw => by
      obtain ⟨c', xs', c1, fs1, hw', hc', hl⟩ := shape hTe m _ hw
      cases hw'
      rw [hc] at hc'
      cases hc'
      exact hl
    refine ⟨fun m v hv => ⟨m, ?_⟩, fun hkp m hm => ⟨m, ?_⟩⟩
    · obtain ⟨T, xs, hw, rfl⟩ := adtOfSels_ok rfl ha hi (hlen m) hv
      obtain ⟨_, _, _, _, hv', -, -⟩ := shape hTt m _ hv
      obtain ⟨_, _, _, _, hw', -, -⟩ := shape hTe m _ hw
      simp only [Value.ADTV.injEq] at hv' hw'
      rw [hw, hw'.2.1, ← hv'.2.1]
    · have hk := hk hkp
      refine adtOfSels_stuck rfl ha hi (fun w hw => ?_) hm
      obtain ⟨c', xs, c1, fs1, rfl, hc', hl⟩ := shape hTe m w hw
      obtain ⟨hmem, _, _, hkc⟩ := Inox.Simplified.lookup_ctor_mem hc'
      cases hkc
      have hcc : c' = c := by
        simp only [soleCtor, List.all_eq_true] at hk
        have := hk _ hmem
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_true_eq_false,
          false_or] at this
        exact this
      subst hcc
      exact ⟨_, _, _, _, _, hc', rfl, hl⟩
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true (unfoldCheck _ _ _)] at h
  have hV' : CtxW O P Γ vs := fun x T a hx ha => tcv_oracle (hV x T a hx ha)
  -- the facts hold with enough fuel, and so does the step
  obtain ⟨k, hk⟩ := pathH_facts ansAsm_mix hE hF
  have hFs : ∀ n, k ≤ n → ∀ f ∈ ctxFacts Γ ++ Gs.filter isPath, f.Holds O P n (.Env [] vs) :=
    fun n hn f hf => (List.mem_append.1 hf).elim (ctxFacts_hold hB hV' f) (hk n hn f)
  rcases h with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨-, h | h⟩) | h) | h
  rotate_left
  · rw [Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    rotate_left
    · -- the result has a value, which the term has too
      have hw : ∀ {m0 w}, eval (O.withAnswers (mixAns O P)) P true m0 (.Env [] vs) s.result = .Ok w →
          ∃ n, m0 ≤ n ∧ eval (O.withAnswers (mixAns O P)) P true n (.Env [] vs) e = .Ok w := fun {m0 w} hw => by
        have hw := (hE.eval (Int.le_max_left m0 k) _ _).ok hw
        rw [← feval_mix] at hw
        have := oneWay_ok hO h1 _ _ _ (hFs _ (Int.le_max_right m0 k)) hw
        rw [feval_mix] at this
        exact ⟨_, Int.le_max_left _ _, this⟩
      refine ⟨fun m v hv => ?_, fun hk m hm => ?_⟩
      · obtain ⟨m0, w, hr⟩ := valuedWith_ok hO ansAsm_mix hGT h2 hσ hB hV (.inr ⟨m, v, hv⟩)
        obtain ⟨n, -, he⟩ := hw hr
        have h3 := (hE.eval (Int.le_max_left m n) _ _).ok hv
        rw [(hE.eval (Int.le_max_right m n) _ _).ok he] at h3
        cases h3
        exact ⟨m0, hr⟩
      · obtain ⟨m0, w, hr⟩ := valuedWith_ok hO ansAsm_mix hGT h2 hσ hB hV (.inl hk)
        obtain ⟨n, -, he⟩ := hw hr
        have h3 := (hE.eval (Int.le_max_left m n) _ _).stuck hm
        rw [(hE.eval (Int.le_max_right m n) _ _).ok he] at h3
        cases h3
    -- the rule goes back from the result to the term
    have hq : ∀ m, eval (O.withAnswers (mixAns O P)) P true (max m k) (.Env [] vs) s.result =
        eval (O.withAnswers (mixAns O P)) P true (max m k) (.Env [] vs) e := fun m => by
      have hr := oneWay_ok hO h1
      rw [← feval_mix, ← feval_mix]
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      exact revCheck_equiv rfl hr h2 _ _ (hFs _ (Int.le_max_right _ _))
    exact ⟨fun m v hv => ⟨_, (hq m).trans ((hE.eval (Int.le_max_left m k) _ _).ok hv)⟩,
      fun _ m hm => ⟨_, (hq m).trans ((hE.eval (Int.le_max_left m k) _ _).stuck hm)⟩⟩
  · rw [show progFuns P = pFs P by cases P; rfl] at h
    have hu := unfoldCheck_keeps hO (Inox.FLocal.asmC_local (G := noGraph) (O := O) (P := P)) h vs
    simp only [feval_mix] at hu
    exact ⟨fun m v hv => ⟨m, (hu m).ok hv⟩, fun _ m hm => ⟨m, (hu m).stuck hm⟩⟩
  · rw [show progFuns P = pFs P by cases P; rfl] at h
    have hu := fun m => unfoldCheck_back hO (Inox.FLocal.asmC_local (G := noGraph) (O := O) (P := P)) h vs (max m 0) (Int.le_max_right m 0)
    simp only [feval_mix] at hu
    exact ⟨fun m v hv => ⟨_, (hu m).ok ((hE.eval (Int.le_max_left m 0) _ _).ok hv)⟩,
      fun _ m hm => ⟨_, (hu m).stuck ((hE.eval (Int.le_max_left m 0) _ _).stuck hm)⟩⟩
  · exact casesCheck_keeps hO hGT hσ hB hV h fun f hf => ⟨k, fun n hn => hFs n hn f hf⟩
  · -- the step uses the functions of the program
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    cases keep with
    | true =>
      have hr := Inox.Steps.Values.bothCheck_both (A := asmC noGraph O (.Program fs cs ss is eqs ft))
        (is := is) (eqm := eqs) (ft := ft) hO Inox.FLocal.asmC_local h
      have hr : ∀ m, Le (feval noGraph O (.Program fs cs ss is eqs ft) (max m k) (.Env [] vs) e)
          (feval noGraph O (.Program fs cs ss is eqs ft) (max m k) (.Env [] vs) s.result) :=
        fun m => (hr _ _ (hFs (max m k) (Int.le_max_right m k))).1
      simp only [feval_mix] at hr
      exact ⟨fun m v hv => ⟨_, (hr m).ok ((hE.eval (Int.le_max_left m k) _ _).ok hv)⟩,
        fun _ m hm => ⟨_, (hr m).stuck ((hE.eval (Int.le_max_left m k) _ _).stuck hm)⟩⟩
    | false =>
      have hr := Inox.Steps.Values.valCheck_refines (A := asmC noGraph O (.Program fs cs ss is eqs ft))
        (is := is) (eqm := eqs) (ft := ft) hO Inox.FLocal.asmC_local h
      refine ⟨fun m v hv => ⟨max m k, ?_⟩, fun hk => absurd hk Bool.false_ne_true⟩
      have hv := (hE.eval (Int.le_max_left m k) _ _).ok hv
      rw [← feval_mix] at hv ⊢
      exact hr _ _ v (hFs _ (Int.le_max_right _ _)) hv
  have hr : Inox.Simplified.Refines (A := asmC noGraph O P) O P (ctxFacts Γ ++ Gs.filter isPath) e s.result := by
    rcases Bool.or_eq_true _ _ ▸ h1 with h1 | h1
    · exact oneWay_ok hO h1
    · obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      exact Inox.LamBodies.closedCheck_refines hO rfl h1 _
  refine ⟨fun m v hv => ⟨max m k, ?_⟩, fun hk m hm => ⟨max m k, ?_⟩⟩
  · have hv := (hE.eval (Int.le_max_left m k) _ _).ok hv
    rw [← feval_mix] at hv ⊢
    exact hr _ _ v (hFs _ (Int.le_max_right _ _)) hv
  · have hm := (hE.eval (Int.le_max_left m k) _ _).stuck hm
    rw [← feval_mix] at hm ⊢
    subst hk
    have never : ∀ a, (freeOfStuck (pCs P) (pSs P) GT (progFuns P) Γ a ||
        Inox.Steps.Valued.valuedBy (ctxFacts Γ ++ Gs.filter isPath) (Γ.map Prod.fst) 1000 a) = true →
        feval noGraph O P (max m k) (.Env [] vs) a ≠ .Stuck := fun a ha => by
      rcases Bool.or_eq_true _ _ ▸ ha with ha | ha
      · exact freeOfStuck_ok hO hGT ha hσ hB hV (max m k)
      · obtain ⟨v, hv⟩ := Inox.Steps.Valued.valuedBy_eval (hFs _ (Int.le_max_right m k))
          (fun x hx => (hB x).1 (ibVarTy_of_mem hx)) 1000 a ha
        intro hs
        rw [hs] at hv; cases hv
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h2
    rcases h2 with ((h2 | h2) | h2) | h2
    · cases h2
    · rw [← hm]
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      exact (revCheck_equiv rfl hr h2 _ _ (hFs _ (Int.le_max_right _ _))).symm
    · exact absurd hm (never _ h2)
    · obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      exact keepsStuck_sound hO rfl (fun c hc tps => construct_noinv' hO rfl hc) never h2 hm

include hO in
theorem operandStep_part {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) (s : Step)
    (keep : Bool) : ∀ (as : List Expr) (Γ : List (Id × Ty)) (Gs : List Fact) (e e' : Expr),
    operandStep (pCs P) (pSs P) GT (progFuns P) s keep as Γ Gs e e' = true →
    (tcE (pCs P) (pSs P) GT [] Γ e).isSome = true →
    PartStep (O.withAnswers (mixAns O P)) P (keep = true) GT [] Γ Gs e e'
  | [], Γ, Gs, e, e', h, _ => by
    obtain ⟨r, h⟩ := Option.isSome_iff_exists.1 h
    have hr : r = e' := by
      simp only [stepRootV, Option.ite_none_right_eq_some, Option.some.injEq] at h
      exact h.2.symm
    subst hr
    exact stepRootV_part hO hGT { s with result := r } keep Γ Gs e r h
  | a :: as, Γ, Gs, e, e', h, ht => by
    refine ⟨Option.isSome_iff_exists.1 ht, fun tys vs hσ h0 hB hV hF => ?_⟩
    obtain rfl := h0 rfl
    have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
    rw [operandStep] at h
    split at h
    rotate_left
    · cases h
    next T hT =>
    simp only [Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hs, u, hu, he⟩, u', hu', he'⟩, hk⟩, htt⟩, h⟩ := h
    obtain rfl := Inox.Lowered.exprEq_eq _ _ _ he
    obtain rfl := Inox.Lowered.exprEq_eq _ _ _ he'
    revert htt h hu hu'
    generalize ArithOperands.newVar Γ = z
    generalize ArithOperands.absOp z a 1000 u = t
    generalize ArithOperands.absOp z a 1000 u' = t'
    intro htt hu hu' h
    -- the terms have the values of those with the variable, where the operand has one
    have sub : ∀ {m w b c}, eval (O.withAnswers (mixAns O P)) P true m (.Env [] vs) a = .Ok w →
        Inox.Simplified.substL z a 1000 b = some c →
        eval (O.withAnswers (mixAns O P)) P true m (.Env [] (.Binding z w :: vs)) b =
          eval (O.withAnswers (mixAns O P)) P true m (.Env [] vs) c := fun {m w b c} hw hc => by
      rw [← feval_mix] at hw
      have := Inox.Simplified.substL_evalA (A := asmC noGraph O P)
        Inox.FLocal.asmC_local hw 1000 b c hc
      simp only [feval_mix] at this
      exact this
    -- the step of the terms with the variable
    have step : ∀ {m w}, eval (O.withAnswers (mixAns O P)) P true m (.Env [] vs) a = .Ok w → _ :=
      fun {m w} hw =>
        have hTw := tcv_eval_sub hE.rest hE.call m hGT hT hV (fun x _ => hB x) hσ hw
        fun ht => (operandStep_part hGT s keep as _ _ t t' h ht).2 [] (.Binding z w :: vs) hσ (fun _ => rfl)
          (bnd_cons hB z T w) (ctxV_cons hV _ hTw) (letPath_hold hF hw)
    refine ⟨fun m v hv => ?_, fun hkp m hm => ?_⟩
    · obtain ⟨w, hw⟩ : ∃ w, eval (O.withAnswers (mixAns O P)) P true m (.Env [] vs) a = .Ok w := by
        obtain ⟨b, hb, hab⟩ := List.any_eq_true.1 hs
        obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hab
        rw [← feval_mix] at hv
        obtain ⟨w, hw⟩ := strictSubs_eval 1000 _ hv _ hb
        exact ⟨w, by rw [← feval_mix]; exact hw⟩
      obtain ⟨k, hk⟩ := (step hw htt).1 m v ((sub hw hu).trans hv)
      have hw' := (hE.eval (Int.le_max_left m k) _ _).ok hw
      exact ⟨max m k, by rw [← sub hw' hu']; exact (hE.eval (Int.le_max_right m k) _ _).ok hk⟩
    · rw [hkp] at hk
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk
      have hb : ∀ x, (ibVarTy Γ x).isSome = true →
          ∃ v, lookup_var (env_vars (.Env ([] : List TypeBinding) vs)) x = .Ok v := fun x hx => (hB x).1 hx
      cases hw : eval (O.withAnswers (mixAns O P)) P true m (.Env [] vs) a with
      | Ok w =>
        obtain ⟨k, hk⟩ := (step hw htt).2 hkp m ((sub hw hu).trans hm)
        have hw' := (hE.eval (Int.le_max_left m k) _ _).ok hw
        exact ⟨max m k, by rw [← sub hw' hu']; exact (hE.eval (Int.le_max_right m k) _ _).stuck hk⟩
      | Stuck => exact ⟨m, (ArithOperands.leads_eval hb _ _ hk.2).1 hw⟩
      | OutOfFuel =>
        rw [(ArithOperands.leads_eval hb _ _ hk.1).2 hw] at hm
        cases hm

include hO in
theorem stepRoot_part {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) (s : Step)
    (keep : Bool) (Γ : List (Id × Ty)) (Gs : List Fact) (e e' : Expr)
    (h : stepRoot (pCs P) (pSs P) GT (progFuns P) s keep Γ Gs e = some e') :
    PartStep (O.withAnswers (mixAns O P)) P (keep = true) GT [] Γ Gs e e' := by
  unfold stepRoot at h
  split at h
  · next hr =>
    cases h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hr
    have : r = s.result := by
      simp only [stepRootV, Option.ite_none_right_eq_some, Option.some.injEq] at hr
      exact hr.2.symm
    exact stepRootV_part hO hGT s keep Γ Gs e _ (this ▸ hr)
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨⟨-, ht⟩, h⟩, rfl⟩ := h
    have hp := operandStep_part hO hGT s _ _ Γ Gs e _ h ht
    refine ⟨hp.1, fun tys vs hσ h0 hB hV hF => ?_⟩
    have := hp.2 tys vs hσ h0 hB hV hF
    refine ⟨this.1, fun hk m hm => ?_⟩
    cases hf : freeOfStuck (pCs P) (pSs P) GT (progFuns P) Γ e with
    | false => exact this.2 (by simp [hk, hf]) m hm
    | true =>
      obtain rfl := h0 rfl
      exact absurd (by rw [feval_mix]; exact hm) (freeOfStuck_ok hO hGT hf hσ hB hV m)

/-- The values of `e` are Booleans that `e'` has too, and, given `S`, `e'` gets stuck where `e`
does. -/
def Follows (O : Oracle) (P : Program) (S : Prop) (env : Env) (e e' : Expr) : Prop :=
  (Inox.FMono.propForm e = false ∧ Inox.FMono.propForm e' = false) ∧
    (∀ m v, feval noGraph O P m env e = .Ok v →
      ∃ b, v = .BoolV b ∧ ∃ k, feval noGraph O P k env e' = .Ok (.BoolV b)) ∧
    (S → ∀ m, feval noGraph O P m env e = .Stuck → ∃ k, feval noGraph O P k env e' = .Stuck)

/-- The terms over the variables of `Γ` have the same results with the bindings of these alone. -/
theorem ctxH_keep {A : Asm} {qa : Question → Bool} (hm : AnsAsm O P A qa) {Γ : List (Id × Ty)} {vars : List Binding} (hH : CtxH O P Γ (.Env [] vars)) :
    Bnd Γ (keepVars Γ vars) ∧ CtxW (O.withAnswers qa) P Γ (keepVars Γ vars) ∧
      ∀ a, inCtx Γ a = true → ∀ m, fevalA A noGraph O P m (.Env [] vars) a =
        eval (O.withAnswers qa) P true m (.Env [] (keepVars Γ vars)) a := by
  obtain ⟨_, e, hv⟩ := hH
  cases e
  refine ⟨fun x => ?_, fun x T a hx ha => ?_, fun a ha m => ?_⟩
  · cases hx : (ibVarTy Γ x).isSome with
    | true =>
      rw [lookup_keep.1 hx]
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hx
      obtain ⟨v, hv, _⟩ := hv x T hT
      simp [hv]
    | false => simpa using lookup_keep.2 hx
  · rw [lookup_keep.1 (by rw [hx]; rfl)] at ha
    obtain ⟨v, hv, hT⟩ := hv x T hx
    rw [ha] at hv
    cases hv
    exact tcv_oracle hT
  · rw [hm]
    exact Inox.Local.eval_local (fun z hz => (lookup_keep.1 (inCtx_free ha hz)).symm) m

include hO in
/-- The term after the step has the value of the term, up to the bodies of function values, of its
type, and with `keep` it gets stuck where the term does. -/
theorem stepAt_runs [AsmsSim P] {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e))
    {s : Step} {keep : Bool} {Γ : List (Id × Ty)} {Fs : List Fact} {p : List Nat}
    {e e1 : Expr} {T : Ty}
    (h : stepAt (pCs P) (pSs P) gt (progFuns P) s keep Γ Fs p e = some (e1, T)) {env : Env}
    (hH : CtxH O P Γ env) {fuel : Int} (hF : ∀ f ∈ Fs, f.Holds O P fuel env) :
    (∀ m v, feval noGraph O P m env e = .Ok v → ∃ k w, feval noGraph O P k env e1 = .Ok w ∧
      VR (O.withAnswers (mixAns O P)) P (keep = true) v w ∧
        TCW (O.withAnswers (mixAns O P)) P (erase T) w) ∧
    (keep = true → ∀ m, feval noGraph O P m env e = .Stuck →
      ∃ k, feval noGraph O P k env e1 = .Stuck) := by
  simp only [stepAt, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff,
    Bool.and_eq_true, Prod.mk.injEq] at h
  obtain ⟨_, h1, ⟨hi, hi'⟩, _, hT, rfl, rfl⟩ := h
  have hGT := hG (.Tuple [e, s.result])
  obtain ⟨vars, rfl, hv⟩ := id hH
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  obtain ⟨hB, hV, ha⟩ := ctxH_keep ansAsm_mix hH
  -- the facts hold in the environment of the variables of `Γ`
  have hP : PathH (O.withAnswers (mixAns O P)) P (Fs.filter (inPath Γ)) (.Env [] (keepVars Γ vars)) := by
    intro f hf
    obtain ⟨hm, hi⟩ := List.mem_filter.1 hf
    have hf := hF f hm
    clear hm
    match f, hf, hi with
    | .holds d, hf, hi => exact ⟨fuel, by rw [← ha d hi]; exact hf⟩
    | .outer d, hf, hi => exact ⟨fuel, by rw [← ha d hi]; exact hf⟩
    | .binds x v, ⟨w, h1, h2⟩, hi =>
      simp only [inPath, Bool.and_eq_true] at hi
      exact ⟨fuel, w, (lookup_keep.1 hi.1).trans h1, by rw [← ha v hi.2]; exact h2⟩
  obtain ⟨GT', hok, hA⟩ := id hGT
  have run := run_step hE (xr_mono hA (stepIn_xr (stepRoot_part hO hGT s keep) p Γ _ e _ h1)) hok tyAgree_nil
    (fun _ => rfl) hB hV hP (tcE_mono hA _ _ _ hT)
  refine ⟨fun m v hv => ?_, fun hS m hst => ?_⟩
  · rw [ha e hi] at hv
    obtain ⟨N, w, hvw, hN⟩ := (run m).1 v hv
    have hN := hN N (Int.le_refl _)
    exact ⟨N, w, by rw [ha _ hi']; exact hN, hvw, tcv_eval_sub hE.rest hE.call N hGT hT hV
      (fun x _ => hB x) tyAgree_nil hN⟩
  · rw [ha e hi] at hst
    obtain ⟨N, hN⟩ := (run m).2 hS hst
    exact ⟨N, by rw [ha _ hi']; exact hN N (Int.le_refl _)⟩

include hO in
theorem stepArg_follows [AsmsSim P] {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e))
    {s : Step} {keep : Bool} {Γ : List (Id × Ty)} {Fs : List Fact} {p : List Nat}
    {e e' : Expr} (h : stepArg (pCs P) (pSs P) gt (progFuns P) s keep Γ Fs p e = some e') {env : Env}
    (hH : CtxH O P Γ env) {fuel : Int} (hF : ∀ f ∈ Fs, f.Holds O P fuel env) :
    Follows O P (keep = true) env e e' := by
  simp only [stepArg, Option.ite_none_left_eq_some, Bool.not_eq_true] at h
  obtain ⟨hp, h⟩ := h
  split at h
  swap
  · cases h
  next e1 h1 =>
  simp only [Option.ite_none_left_eq_some, Bool.not_eq_true, Option.some.injEq] at h
  obtain ⟨hp', rfl⟩ := h
  obtain ⟨hr, hs⟩ := stepAt_runs hO hG h1 hH hF
  refine ⟨⟨hp, hp'⟩, fun m v hv => ?_, hs⟩
  obtain ⟨k, w, hw, hvw, ht⟩ := hr m v hv
  have := tcv_valTy ht
  simp only [erase] at this
  have hf := hvw.form
  have hvw := hvw.inv
  cases w <;> simp [valTy, baseV] at this
  cases v <;> cases hf
  cases hvw
  exact ⟨_, rfl, k, hw⟩

/-- A term that follows another holds and fails where the other does. -/
theorem refinesH_of_follows {S : Env → Prop} {H : Env → Prop} {Fs : List Fact} {e e' : Expr}
    (h : ∀ fuel env, H env → (∀ f ∈ Fs, f.Holds O P fuel env) → Follows O P (S env) env e e') :
    RefinesH O P H Fs e e' := by
  intro fuel env r hF hH ht
  obtain ⟨⟨hp, hp'⟩, hb, -⟩ := h fuel env hH hF
  obtain ⟨b, e, m, hm⟩ := hb fuel _ (Inox.FMono.ftruth_bool ht fun v hv => (hb fuel v hv).imp fun _ h => h.1)
  cases e
  exact ⟨m, by rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hp', hm]; rfl⟩

theorem follows_not {S : Prop} {env : Env} {e e' : Expr} (h : Follows O P S env e e') :
    Follows O P S env (.Not e) (.Not e') := by
  refine ⟨⟨rfl, rfl⟩, fun m v hv => ?_, fun hS m hst => ?_⟩
  · simp only [fevalA] at hv
    split at hv <;> cases hv
    next c hc =>
    obtain ⟨b, hb, k, hk⟩ := h.2.1 m _ (Inox.Simplified.eval_bool_ok.1 hc)
    cases hb
    exact ⟨_, rfl, k, by simp only [fevalA, Inox.Simplified.eval_bool_ok.2 hk]⟩
  · simp only [fevalA, feval_boolA] at hst
    cases hv : feval noGraph O P m env e with
    | Ok v => obtain ⟨b, rfl, -⟩ := h.2.1 m v hv; rw [hv] at hst; cases hst
    | Stuck =>
      obtain ⟨k, hk⟩ := h.2.2 hS m hv
      exact ⟨k, by simp only [fevalA, feval_boolA, hk]⟩
    | OutOfFuel => rw [hv] at hst; cases hst

include hO in
theorem unstuck_never {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e))
    {Γ : List (Id × Ty)} {B : List Id} {e : Expr}
    (h : unstuck (pCs P) (pSs P) gt (progFuns P) Γ B e = true) {env : Env} (hH : CtxH O P Γ env)
    (hB : BoundIn B env) (n : Int) : feval noGraph O P n env e ≠ .Stuck := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    exact noStuck_never rfl (fun _ _ h => h) (fun c hc tps => construct_noinv' hO rfl hc) 1000 B e n
      env h hB
  · rw [Bool.and_eq_true] at h
    obtain ⟨vars, rfl, -⟩ := id hH
    obtain ⟨hb, hv⟩ := ctxH_bound hH h.1
    have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
    have h2 := h.2
    rw [show progFuns P = pFs P by cases P; rfl, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    swap
    · exact callsRun_sound hO h2 hv hb n
    obtain ⟨v, ⟨k, hk⟩, -⟩ := valued_sound (A := .none O) hE (hG e) 200 tyAgree_nil (.inl fun _ _ _ => trivial) {} Γ e vars h2 lamsOk_none
      (fun x T a hx ha => tcv_oracle (hv x T a hx ha)) hb knownV_nil
    intro hst
    rw [feval_mix] at hst
    have h1 := (hE.eval (Int.le_max_left n k) e (.Env [] vars)).stuck hst
    have h3 := (hE.eval (Int.le_max_right n k) e (.Env [] vars)).ok hk
    rw [h1] at h3
    cases h3

include hO in
/-- The result of `propCheck` holds and fails where the proposition does. -/
theorem propCheck_refines (hTW : O.TypingWF P) (hR : O.Respects) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT)
    {Γ : List (Id × Ty)} {Fs : List Fact} {t t' : Expr}
    (h : propCheck (pCs P) (pSs P) GT (progFuns P) Γ Fs t t' = true) :
    RefinesH O P (CtxH O P Γ) Fs t t' := by
  intro fuel env r hF hH ht
  obtain ⟨vars, rfl, -⟩ := id hH
  obtain ⟨hB, hV, ha⟩ := ctxH_keep ansAsm_mix hH
  simp only [propCheck, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · rw [show progFuns P = pFs P by cases P; rfl] at h
    exact matchCheck_truth hO hR hTW h ht
  · have hk := mergeP_keeps hO hR hTW.toAnswered (Inox.FMono.Lv.asmC (G := noGraph) (P := P) hO) (Fs := []) h
    exact (sim_of_keeps hO Inox.FLocal.asmC_local hk _ (fun _ h => by cases h) r).1 ⟨fuel, ht⟩
  refine propCases_sound hO (fun a r hr => ?_) (fun e he k v hv => ?_) (fun f hf => ?_) h ht
  · split
    · next hi =>
      cases hn : isNeg a with
      | true =>
        simp only [possRes, hn, ite_true]
        cases r with
        | val b => cases b <;> simp
        | _ => simp
      | false =>
        obtain ⟨K, hK⟩ := hr
        refine possRes_ok hO hGT tyAgree_nil hB hV a r ⟨K, fun k hk => ?_⟩
        rw [← hK k hk, atomRes_of hn, atomRes_of hn, ha a hi, feval_mix]
    · cases r with
      | val b => cases b <;> simp
      | _ => simp
  · rw [Bool.and_eq_true] at he
    rw [ha e he.1, ← feval_mix] at hv
    exact isBoolE_ok hO hGT tyAgree_nil hB hV he.2 k v hv
  · obtain ⟨g, hg, he⟩ := List.mem_filterMap.mp hf
    have hg := hF g hg
    refine ⟨fuel, fun k hk => (Inox.FMono.feval_mono_allA hO (Asm.Le.refl _) hk _ _).ok ?_⟩
    cases g <;> cases he
    exact hg

/-- The expression `t` has the result of `u` where the proposition `q` holds, and gets stuck where it
fails. -/
def Assumes (O : Oracle) (P : Program) (q t u : Expr) : Prop :=
  ∀ n env, feval noGraph O P n env t = match (asmC noGraph O P).as env q with
    | some true => feval noGraph O P n env u
    | some false => .Stuck
    | none => .OutOfFuel

theorem assumes_self {q a : Expr} : Assumes O P q (.PropAssume q a) a := fun n env => by
  rw [fevalA]; rfl

theorem assumes_not {q a : Expr} : Assumes O P q (.Not (.PropAssume q a)) (.Not a) := fun n env => by
  simp only [fevalA, feval_boolA]
  cases (asmC noGraph O P).as env q with
  | some x => cases x <;> rfl
  | none => rfl

include hO in
theorem as_refines {H : Env → Prop} {Fs : List Fact} {q q' : Expr} (hq : RefinesH O P H Fs q q')
    {fuel : Int} {env : Env} {r : Bool} (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hH : H env)
    (h : (asmC noGraph O P).as env q = some r) : (asmC noGraph O P).as env q' = some r := by
  obtain ⟨n, hn⟩ := (Inox.FMono.asmC_as_iff hO).1 h
  obtain ⟨m, hm⟩ := hq (max fuel n) env r (facts_mono hO (by omega) hF) hH (truth_up hO (by omega) hn)
  exact (Inox.FMono.asmC_as_iff hO).2 ⟨m, hm⟩

include hO in
/-- Expressions under assumptions keep that they get stuck, where the assumptions refine one another
and what is under them keeps it. -/
theorem assumes_stuck {H : Env → Prop} {Fs : List Fact} {B : List Id} {q q' t t' u u' : Expr}
    (ht : Assumes O P q t u) (ht' : Assumes O P q' t' u') (hq : RefinesH O P H Fs q q')
    (hu : StuckH O P H Fs B u u') : StuckH O P H Fs B t t' := by
  intro hp fuel env hF hH hB h
  rw [ht fuel env] at h
  cases has : (asmC noGraph O P).as env q with
  | some x =>
    rw [has] at h
    cases x with
    | true =>
      obtain ⟨m, hm⟩ := hu hp fuel env hF hH hB h
      exact ⟨m, by rw [ht' m env, as_refines hO hq hF hH has]; exact hm⟩
    | false => exact ⟨fuel, by rw [ht' fuel env, as_refines hO hq hF hH has]⟩
  | none => rw [has] at h; cases h

include hO in
/-- Expressions under assumptions refine one another where the assumptions and what is under them
do. -/
theorem assumes_truth {H : Env → Prop} {Fs : List Fact} {q q' t t' u u' : Expr}
    (ht : Assumes O P q t u) (ht' : Assumes O P q' t' u') (hf : Inox.FMono.propForm t = false)
    (hf' : Inox.FMono.propForm t' = false) (hg : Inox.FMono.propForm u = false)
    (hg' : Inox.FMono.propForm u' = false) (hq : RefinesH O P H Fs q q')
    (hu : RefinesH O P H Fs u u') : RefinesH O P H Fs t t' := by
  intro fuel env r hF hH h
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf, ht fuel env] at h
  cases has : (asmC noGraph O P).as env q with
  | some x =>
    rw [has] at h
    cases x with
    | true =>
      obtain ⟨m, hm⟩ := hu fuel env r hF hH (by rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hg]; exact h)
      refine ⟨m, ?_⟩
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf', ht' m env, as_refines hO hq hF hH has]
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hg'] at hm
      exact hm
    | false => cases h
  | none => rw [has] at h; cases h

/-- The negation of a proposition, which isn't one, gets stuck. -/
theorem not_prop {a : Expr} (h : Inox.FMono.propForm a = true) (n : Int) (env : Env) :
    feval noGraph O P n env (.Not a) = .Stuck := by
  simp only [fevalA, feval_boolA, Inox.FMono.feval_propForm h]

/-- What a step in the body of a quantifier keeps: whether it holds or fails and that it gets stuck,
and those of its negation. -/
def BodyStep (O : Oracle) (P : Program) (H : Env → Prop) (Fs : List Fact) (B : List Id)
    (t t' : Expr) : Prop :=
  (RefinesH O P H Fs t t' ∧ StuckH O P H Fs B t t') ∧
    RefinesH O P H Fs (.Not t) (.Not t') ∧ StuckH O P H Fs B (.Not t) (.Not t')

include hO in
/-- `stepBody` keeps what `f` keeps, where `K` keeps whether a proposition holds or fails. -/
theorem stepBody_refines {K : List (Id × Ty) → List Fact → List Nat → Expr → Option Expr}
    {f : List (Id × Ty) → List Fact → List Id → List Nat → Expr → Option Expr}
    (hK : ∀ Γ Fs p t t', K Γ Fs p t = some t' → RefinesH O P (CtxH O P Γ) Fs t t')
    (hf : ∀ Γ Fs B p t t', f Γ Fs B p t = some t' → BodyStep O P (CtxH O P Γ) Fs B t t') :
    ∀ (Γ : List (Id × Ty)) (Fs : List Fact) (B : List Id) (p : List Nat) (t t' : Expr),
      stepBody K f Γ Fs B p t = some t' → BodyStep O P (CtxH O P Γ) Fs B t t'
  | Γ, Fs, B, p, t, t', h => by
    have rfl' : ∀ {H : Env → Prop} {t : Expr}, RefinesH O P H Fs t t := fun fuel _ _ _ _ h => ⟨fuel, h⟩
    have rflS : ∀ {H : Env → Prop} {t : Expr}, StuckH O P H Fs B t t := fun _ fuel _ _ _ _ h => ⟨fuel, h⟩
    unfold stepBody at h
    split at h
    · obtain ⟨q', hq, rfl⟩ := Option.map_eq_some_iff.mp h
      have hq := hK _ _ _ _ _ hq
      exact ⟨⟨refinesH_PropAssume_1 hO hq, assumes_stuck hO assumes_self assumes_self hq rflS⟩,
        assumes_truth hO assumes_not assumes_not rfl rfl rfl rfl hq rfl',
        assumes_stuck hO assumes_not assumes_not hq rflS⟩
    · split at h
      · next hp =>
        obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨ha, hp'⟩ := Option.filter_eq_some_iff.1 ha
        refine ⟨⟨refinesH_PropAssume_2 hO (hK _ _ _ _ _ ha), assumes_stuck hO assumes_self assumes_self
            rfl' (stuckH_of (stuckG_propForm hp))⟩,
          assumes_truth hO assumes_not assumes_not rfl rfl rfl rfl rfl' fun fuel env r _ _ h => ?_,
          assumes_stuck hO assumes_not assumes_not rfl' fun _ fuel env _ _ _ _ => ⟨fuel, not_prop hp' _ _⟩⟩
        rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl, not_prop hp] at h
        cases h
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := stepBody_refines hK hf _ _ _ _ _ _ ha
        exact ⟨⟨refinesH_PropAssume_2 hO h1, assumes_stuck hO assumes_self assumes_self rfl' h2⟩,
          assumes_truth hO assumes_not assumes_not rfl rfl rfl rfl rfl' h3,
          assumes_stuck hO assumes_not assumes_not rfl' h4⟩
    · exact hf _ _ _ _ _ _ h
termination_by _ _ _ p => p.length
decreasing_by (subst_vars; exact Nat.lt_succ_self _)

include hO in
/-- The step holds and fails where the constraint does. -/
theorem stepK_refines [AsmsSim P] (hTW : O.TypingWF P) (hR : O.Respects) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    {ev : List (Id × Ty) → Step → Expr → Option Expr} (hEv : ∀ Γ s e e', ev Γ s e = some e' → ∀ Fs, RefinesH O P (CtxH O P Γ) Fs e e')
    (hG : ∀ e, GTSub P (gt e)) {tot : Bool} (ht : tot = true → partialFns P = false)
    (s : Step) (n : Nat) (Γ : List (Id × Ty)) (Fs : List Fact) (p : List Nat) (e e' : Expr)
    (h : stepK (pCs P) (pSs P) gt ev (progFuns P) tot s n Γ Fs p e = some e') :
    RefinesH O P (CtxH O P Γ) Fs e e' := by
  unfold stepK at h
  refine rewriteH_refines (H := CtxH O P) hO (bodyFacts_hold hO hTW.toAnswered) (parCtx_hold hO hTW.toAnswered)
    (stepLetCtx_hold hO hG) (fun Fs t t' h => by
      split at h
      · next hc =>
        cases h
        exact Inox.Steps.InhabProg.truthCheckP_refines hO (by cases P; rfl) (by cases P; rfl) ht hTW.toAnswered hc
      · cases h)
    (fun Γ Fs p t t' h => by
      rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
      · rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
        · rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
          · exact refinesH_of_follows (S := fun _ => _) fun _ env hH => stepArg_follows hO hG h hH
          · exact stepOperand_refines hO hTW.toAnswered h
        · split at h
          · next hc =>
            cases h
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
            have ok := fun u hu => propCheck_refines (Γ := Γ) (Fs := Fs) (t := u) (t' := s.result) hO hTW hR
              (hG (.Tuple [t, s.result])) hu
            rcases hc.2 with hc | hc
            · exact ok _ hc
            · exact refinesH_trans hO (inlineProp_refines (H := CtxH O P) hO (bodyFacts_hold hO hTW.toAnswered)
                (parCtx_hold hO hTW.toAnswered) (stepLetCtx_hold hO hG) Γ Fs t) (ok _ hc)
          · cases h
      · have inl := inlineProp_refines (H := CtxH O P) hO (bodyFacts_hold hO hTW.toAnswered)
          (parCtx_hold hO hTW.toAnswered) (stepLetCtx_hold hO hG) Γ Fs t
        rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
        · exact hEv _ _ _ _ h Fs
        · split at h
          · exact refinesH_trans hO inl (hEv _ _ _ _ h Fs)
          · cases h)
    (stepBody_refines hO (fun Γ Fs p t t' h => ?_) fun Γ Fs B p t t' h => ?_) Γ Fs _ e e' h
  · cases n with
    | zero => cases h
    | succ n => exact stepK_refines hTW hR hEv hG ht s n Γ Fs p t t' h
  -- the instances that get stuck are kept, or there are none
  have hf : ∀ fuel env, CtxH O P Γ env → (∀ f ∈ Fs, f.Holds O P fuel env) →
      Follows O P (partialFns P = true ∧ BoundIn B env) env t t' := fun fuel env hH hF => by
    obtain ⟨h1, h2, h3⟩ := stepArg_follows hO hG h hH hF
    refine ⟨h1, h2, fun ⟨hp, hB⟩ => ?_⟩
    cases hk : tot || unstuck (pCs P) (pSs P) gt (progFuns P) Γ B t with
    | false => exact h3 (by rw [hk]; rfl)
    | true =>
      rcases Bool.or_eq_true _ _ ▸ hk with hk | hk
      · rw [ht hk] at hp; cases hp
      · exact fun m hm => absurd hm (unstuck_never hO hG hk hH hB m)
  let S := fun env => partialFns P = true ∧ BoundIn B env
  exact ⟨⟨refinesH_of_follows (S := S) hf,
      fun hp fuel env hF hH hB => (hf fuel env hH hF).2.2 ⟨hp, hB⟩ fuel⟩,
    refinesH_of_follows (S := S) fun fuel env hH hF => follows_not (hf fuel env hH hF),
    fun hp fuel env hF hH hB => (follows_not (hf fuel env hH hF)).2.2 ⟨hp, hB⟩ fuel⟩

include hO in
/-- The step holds and fails where the constraint does. -/
theorem stepC_refines [AsmsSim P] (hTW : O.TypingWF P) (hR : O.Respects) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    {ev : List (Id × Ty) → Step → Expr → Option Expr} (hEv : ∀ Γ s e e', ev Γ s e = some e' → ∀ Fs, RefinesH O P (CtxH O P Γ) Fs e e')
    (hG : ∀ e, GTSub P (gt e)) {tot : Bool} (ht : tot = true → partialFns P = false)
    (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) (s0 : Step) (e' : Expr)
    (h : stepC (pCs P) (pSs P) gt ev (progFuns P) tot Γ Fs e s0 = some e') :
    RefinesH O P (CtxH O P Γ) Fs e e' := by
  rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
  · exact stepK_refines hO hTW hR hEv hG ht _ _ Γ Fs _ e e' h
  · intro fuel env r _ ⟨vars, he, _⟩ hr
    subst he
    have hm := (Option.filter_eq_some_iff.1 h).2
    rw [show progFuns P = pFs P by cases P; rfl] at hm
    exact matchCheck_truth hO hR hTW hm hr

end

/-! ## The steps of a constraint -/

/-- `e` after the step `s0`, if it holds, by `LamBodies.stepXL` or inside of the arguments of calls
(`stepC`), where the variables of `Γ` have values of their types and the facts `Fs` hold. -/
def stepXC1 (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (ev : List (Id × Ty) → Step → Expr → Option Expr) (fns : List FunDef) (fe tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) (s0 : Step) : Option Expr :=
  (Inox.LamBodies.stepXL cs ss fns fe Fs e s0).or
    (stepC cs ss gt ev fns tot Γ Fs e s0)

/-- `e` after the steps of `callSteps`, if each of them holds (`stepXC1`), and the names of the
parameters of the lambdas that `s0` gives (`stepAlpha`). -/
def stepsXC1 (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (ev : List (Id × Ty) → Step → Expr → Option Expr) (fns : List FunDef) (fe tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) (s0 : Step) : List Step → Expr → Option Expr
  | [], e => stepAlpha e s0
  | s :: steps, e => (stepXC1 cs ss gt ev fns fe tot Γ Fs e s).bind (stepsXC1 cs ss gt ev fns fe tot Γ Fs s0 steps)

/-- `stepXC1`, where the step holds as it is or with the names of `e` for the parameters of its
lambdas (`ownStep`), and its own for those of its quantifiers afterwards if they only rename these, where it only renames bound variables (`stepAlpha`), or where the steps in between
hold (`CallSteps.callSteps`). -/
def stepXC2 (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (ev : List (Id × Ty) → Step → Expr → Option Expr) (fns : List FunDef) (fe tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) (s0 : Step) : Option Expr :=
  (((stepXC1 cs ss gt ev fns fe tot Γ Fs e s0).or
    ((ownStep e s0).bind fun s => (stepXC1 cs ss gt ev fns fe tot Γ Fs e s).map fun e1 =>
      if (stepNames s.result s0.result).isEmpty then e1 else (stepAlpha e1 s0).getD e1)).or (stepAlpha e s0)).or
    (match CallSteps.callSteps fns e s0 with
      | [] => none
      | steps => stepsXC1 cs ss gt ev fns fe tot Γ Fs s0 steps e)

/-- `stepXC2`, or the steps that put the value of a let in the places of its variable (`letStep`), or
the arguments of a call in the places of the parameters (`callStep`). -/
def stepXC (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (ev : List (Id × Ty) → Step → Expr → Option Expr) (fns : List FunDef) (fe tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) (s0 : Step) : Option Expr :=
  (stepXC2 cs ss gt ev fns fe tot Γ Fs e s0).or
    ((letStep (stepXC2 cs ss gt ev fns fe tot Γ Fs) e s0).or
      (callStep fns (stepXC2 cs ss gt ev fns fe tot Γ Fs) e s0))

/-- `e` after the steps, if each of them holds (`stepXC`). -/
def stepsApplyXC (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (ev : List (Id × Ty) → Step → Expr → Option Expr) (fns : List FunDef) (fe tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) : List Step → Expr → Option Expr
  | [], e => some e
  | s0 :: steps, e =>
    (stepXC cs ss gt ev fns fe tot Γ Fs e s0).bind (stepsApplyXC cs ss gt ev fns fe tot Γ Fs steps)

/-- `stepsPartialXC`, where the steps of `d` are left out. -/
def stepsLeaveXC (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (ev : List (Id × Ty) → Step → Expr → Option Expr) (fns : List FunDef) (fe tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) : LeftOut → List Step → Expr → Expr
  | _, [], e => e
  | d, s0 :: steps, e => match stepXC cs ss gt ev fns fe tot Γ Fs e (d.step s0) with
    | some e' => stepsLeaveXC cs ss gt ev fns fe tot Γ Fs (d.taken s0) steps e'
    | none => stepsLeaveXC cs ss gt ev fns fe tot Γ Fs (d.leave e s0) steps e

/-- `e` after the steps that hold (`stepXC`), each where those before it that hold have been
taken: after one in a lambda that is left out, the results of the steps have the lambda without it
(`LeftOut`). -/
def stepsPartialXC (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (ev : List (Id × Ty) → Step → Expr → Option Expr) (fns : List FunDef) (fe tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) (steps : List Step) (e : Expr) : Expr :=
  stepsLeaveXC cs ss gt ev fns fe tot Γ Fs {} steps e

section
variable {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P) (hR : O.Respects) [hAs : AsmsSim P]
  {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
  {ft : FunctionTypes} (hP : P = .Program fns cs ss is eqm ft) {fe tot : Bool}
  (hfe : fe = false → funEq P = false) (hfe' : fe = true → funEq P = true)
  (ht : tot = true → partialFns P = false)
  {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e))
  {ev : List (Id × Ty) → Step → Expr → Option Expr} (hEv : ∀ Γ s e e', ev Γ s e = some e' → ∀ Fs, RefinesH O P (CtxH O P Γ) Fs e e')
  (Γ : List (Id × Ty)) (Fs : List Fact)
include hO hTW hR hP hfe hfe' ht hG hEv

theorem stepXC1_refines (e : Expr) (s0 : Step) (e1 : Expr)
    (h : stepXC1 cs ss gt ev fns fe tot Γ Fs e s0 = some e1) : RefinesH O P (CtxH O P Γ) Fs e e1 := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · exact refinesH_of (Inox.LamBodies.stepXL_refines hO hR hTW hP hfe hfe' Fs s0 e e1 h)
  · subst hP
    exact stepC_refines hO hTW hR hEv hG ht Γ Fs e s0 e1 h

theorem stepsXC1_refines (s0 : Step) : ∀ (steps : List Step) (e e' : Expr),
    stepsXC1 cs ss gt ev fns fe tot Γ Fs s0 steps e = some e' → RefinesH O P (CtxH O P Γ) Fs e e'
  | [], _, _, h => stepAlpha_refines hO hR hTW.toAnswered (fun _ ⟨vars, he, _⟩ => ⟨vars, he⟩) h
  | s :: steps, e, e', h => by
    obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact refinesH_trans hO (stepXC1_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs e s e1 h1)
      (stepsXC1_refines s0 steps e1 e' h2)

theorem stepXC2_refines (e : Expr) (s0 : Step) (e1 : Expr)
    (h : stepXC2 cs ss gt ev fns fe tot Γ Fs e s0 = some e1) : RefinesH O P (CtxH O P Γ) Fs e e1 := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · exact stepXC1_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs e s0 e1 h
      · obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨e2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        have h2 := stepXC1_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs e s e2 h2
        split
        · exact h2
        · cases ha : stepAlpha e2 s0 with
          | none => exact h2
          | some e3 =>
            have h3 : RefinesH O P (CtxH O P Γ) Fs e2 e3 :=
              stepAlpha_refines hO hR hTW.toAnswered (fun _ ⟨vars, he, _⟩ => ⟨vars, he⟩) ha
            exact refinesH_trans hO h2 h3
    · exact stepAlpha_refines hO hR hTW.toAnswered (fun _ ⟨vars, he, _⟩ => ⟨vars, he⟩) h
  · split at h
    · cases h
    · exact stepsXC1_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs s0 _ e e1 h

theorem stepXC_refines (e : Expr) (s0 : Step) (e1 : Expr)
    (h : stepXC cs ss gt ev fns fe tot Γ Fs e s0 = some e1) : RefinesH O P (CtxH O P Γ) Fs e e1 := by
  have h2 := stepXC2_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · exact h2 e s0 e1 h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · exact letStep_rel (fun _ => refinesH_of refinesT_refl) (fun h h' => refinesH_trans hO h h') h2 h
  · exact callStep_rel (fun _ => refinesH_of refinesT_refl) (fun h h' => refinesH_trans hO h h') h2 h

theorem stepsApplyXC_refines : ∀ (steps : List Step) (e e' : Expr),
    stepsApplyXC cs ss gt ev fns fe tot Γ Fs steps e = some e' → RefinesH O P (CtxH O P Γ) Fs e e'
  | [], e, e', h => by
    simp only [stepsApplyXC, Option.some.injEq] at h; subst h; exact refinesH_of refinesT_refl
  | s0 :: steps, e, e', h => by
    simp only [stepsApplyXC] at h
    obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact refinesH_trans hO (stepXC_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs e s0 e1 h1)
      (stepsApplyXC_refines steps e1 e' h2)

theorem stepsLeaveXC_refines : ∀ (steps : List Step) (d : LeftOut) (e : Expr),
    RefinesH O P (CtxH O P Γ) Fs e (stepsLeaveXC cs ss gt ev fns fe tot Γ Fs d steps e)
  | [], _, _ => refinesH_of refinesT_refl
  | s0 :: steps, d, e => by
    simp only [stepsLeaveXC]
    split
    · next e1 h =>
      exact refinesH_trans hO (stepXC_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs e _ e1 h)
        (stepsLeaveXC_refines steps _ e1)
    · exact stepsLeaveXC_refines steps _ e

theorem stepsPartialXC_refines (steps : List Step) (e : Expr) :
    RefinesH O P (CtxH O P Γ) Fs e (stepsPartialXC cs ss gt ev fns fe tot Γ Fs steps e) :=
  stepsLeaveXC_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs steps {} e

end

end Inox.Joined
