/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Joined.AlwaysValued
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.GtOf
public import Inox.Joined.InlineLets
public import Inox.Joined.SimStep
public import Inox.Joined.SplitCheck
public import Inox.Joined.SplitProp
public import Inox.Joined.TcvOfTyped
public import Inox.Joined.UnfoldProp
public import Inox.Joined.UnfoldStep
public import Inox.LamBodies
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
closures. Here this is a step of a simplification (`stepC`): on the way to the term, through the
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

/-! ## The types of the variables -/

/-- The variables of `Γ` have values of type-checked closures of their types, and no type argument
binds a type parameter. -/
def CtxH (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (env : Env) : Prop :=
  ∃ vars, env = .Env [] vars ∧ ∀ x T, ibVarTy Γ x = some T →
    ∃ v, lookup_var vars x = .Ok v ∧ TCV O P (erase T) v

/-- Whether the values of the type are of type-checked closures. -/
def ctxTy (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  tcvTy ss (tcvSorts cs ss) (erase T) ||
    ((cs.all fun | .Constructor _ _ fs => HasPsOk ss fs) && HasTyOk ss T)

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
def stepLetCtx (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (Γ : List (Id × Ty))
    (x : Id) (v : Expr) : List (Id × Ty) :=
  match if inCtx Γ v then tcE cs ss (gtOf fns cs ss v) [] Γ v else none with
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
variable {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P)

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
theorem tcv_of_ctxTy {T : Ty} (hT : ctxTy (pCs P) (pSs P) T = true) {E : List Binding} {v : Value}
    (h : openAns O (.has_type P (.Env [] E) v T) = true) : TCV O P (erase T) v := by
  simp only [ctxTy, Bool.or_eq_true, Bool.and_eq_true] at hT
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  rcases hT with hT | ⟨hF, hT⟩
  · have := tcv_of_typed hO hTW v [] T E (by rw [QEquiv.resolveT_nil]; exact hT) (open_type hTW h)
    rwa [QEquiv.resolveT_nil] at this
  · have := tcv_of_parts hO hTW (hasTy_parts (hasTyFieldsB_ok hF)) v [] T E
      (by rw [QEquiv.resolveT_nil, hasTyOk_erase]; exact hT) (open_type hTW h)
    rwa [QEquiv.resolveT_nil] at this

include hO hTW in
theorem parTys_hold {vars : List Binding} :
    ∀ {ps : List Param} {vs : List Value} {vars' bs : List Binding},
      openAns O (.params_have_types P (.Env [] vars') vs ps) = true →
      bind_all (param_ids ps) vs = .Ok bs →
      CtxH O P (parTys (ctxTy (pCs P) (pSs P)) ps) (.Env [] (append_env bs vars))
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
    BodyCtx O P (CtxH O P Γ) (CtxH O P (parCtx (ctxTy (pCs P) (pSs P)) Γ ps)) ps := by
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
    {e : Expr} (hi : inCtx Γ e = true) : CtxBound Γ vars e ∧ CtxV O P Γ vars := by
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
theorem stepLetCtx_hold (Γ : List (Id × Ty)) (x : Id) (v : Expr) (n : Int) (env : Env) (w : Value)
    (hH : CtxH O P Γ env) (hw : feval noGraph O P n env v = .Ok w) :
    CtxH O P (stepLetCtx (pCs P) (pSs P) (progFuns P) Γ x v) (env_bind env x w) := by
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
    have := tcv_eval hE.rest hE.call n _ (gtOf_ok P v) [] Γ v T [] vars hT.2
      (fun x T a hx ha => tcv_oracle (hV x T a hx ha)) hB tyAgree_nil w hw
    obtain ⟨_, e, hd⟩ := hd
    cases e
    refine ⟨_, rfl, fun y U hy => ?_⟩
    simp only [ibVarTy] at hy
    split at hy
    · next e => subst e; cases hy; exact ⟨w, by simp [lookup_var], tcv_oracle this⟩
    · exact hd y U hy
  · exact hd

/-! ## The step in the term -/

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

theorem ctxFacts_hold {Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding}
    (hB : Bnd Γ vs) (hV : CtxV O P Γ vs) {n : Int} :
    ∀ f ∈ ctxFacts Γ, f.Holds O P n (.Env tys vs) := by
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

theorem PathHolds.fact {env : Env} {f : Fact} (hE : EvalOk (O.withAnswers (mixAns O P)) P)
    (hp : isPath f = true) (h : PathHolds (O.withAnswers (mixAns O P)) P env f) :
    ∃ k, ∀ n, k ≤ n → f.Holds O P n env := by
  cases f <;> simp only [isPath, Bool.false_eq_true] at hp
  case binds x v =>
    obtain ⟨m, w, h1, h2⟩ := h
    exact ⟨m, fun n hn => ⟨w, h1, by rw [← h2]; exact (feval_mix n env v).trans (by
      rw [h2]; exact (hE.eval hn v env).ok h2)⟩⟩
  all_goals
    obtain ⟨m, h⟩ := h
    exact ⟨m, fun n hn => (feval_mix n env _).trans ((hE.eval hn _ env).ok h)⟩

/-- The facts of a path hold together with enough fuel. -/
theorem pathH_facts {env : Env} (hE : EvalOk (O.withAnswers (mixAns O P)) P) : ∀ {Fs : List Fact},
    PathH (O.withAnswers (mixAns O P)) P Fs env →
      ∃ k, ∀ n, k ≤ n → ∀ f ∈ Fs.filter isPath, f.Holds O P n env
  | [], _ => ⟨0, fun _ _ f hf => by simp at hf⟩
  | g :: Fs, h => by
    obtain ⟨k, hk⟩ := pathH_facts hE (Fs := Fs) fun f hf => h f (.tail _ hf)
    by_cases hg : isPath g = true
    · obtain ⟨k', hk'⟩ := (h g (.head _)).fact hE hg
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
variable (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty))

/-- Whether a step of the rule from `t` to `t'` keeps the value of `t`. -/
def oneWay (rule : String) (Fs : List Fact) (t t' : Expr) : Bool :=
  ruleCheck cs ss rule Fs t t' || Inox.Steps.stepCheck rule Fs t t' ||
    rule == "beta" && (betaCheck t t' || betaVarCheck t t' || betaLetsCheck t t') ||
    rule == "logic" && (letLitCheck t t' || testerCheck t t') ||
    (rule == "evaluate" || rule == "unfold" || rule == "rename") && memberCheck cs ss Fs t t'

/-- Whether the term `t` never gets stuck, where the variables of `Γ` have values: it is of a form
that never does (`noStuck`), or it always has a value (`valued`). -/
def freeOfStuck (fns : List FunDef) (Γ : List (Id × Ty)) (t : Expr) : Bool :=
  noStuck fns cs (noInvCtor cs ss) (Γ.map Prod.fst) 1000 t || valued fns cs ss GT noRich 200 false [] [] Γ t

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
    (if bool && valued fns cs ss GT noRich 200 false [] [] Γ a then [] else [.oof])

/-- Whether the terms compare as those of `byCases`, both Booleans or `t` of another type. -/
def casesCheck (fns : List FunDef) (keep : Bool) (Γ : List (Id × Ty)) (Fs : List Fact)
    (t t' : Expr) : Bool :=
  let b := isBoolE cs ss GT Γ t
  (!b || isBoolE cs ss GT Γ t') &&
    byCases keep b (possRes cs ss GT fns Γ) (Fs.filterMap Fact.expr?) t t'

/-- Whether the propositions compare as those of `propCases`, where the types of the variables that
`Γ` has are known, or whether they match up to the unfolding of a call (`matchCheck`). -/
def propCheck (fns : List FunDef) (Γ : List (Id × Ty)) (Fs : List Fact) (t t' : Expr) : Bool :=
  matchCheck fns t t' ||
  propCases (fun a => if inCtx Γ a then possRes cs ss GT fns Γ a else [.val true, .val false, .stuck, .oof])
    (fun e => inCtx Γ e && isBoolE cs ss GT Γ e) (Fs.filterMap Fact.expr?) t t'

/-- The result of the step `s` of the term `t`, for variables of the types `Γ` and under the facts
`Gs` of the path, if the term type checks and the step keeps its value. With `keep`, the result also
gets stuck where the term does: the rule has the same results (`revCheck`), the term never gets stuck,
or the result keeps what may get stuck in it (`keepsStuck`). A call may be unfolded (`unfoldCheck`),
and a rule with the same results or an unfolding may go back. A step of any rule is one where the
results of the conditions in the two terms make them the same (`casesCheck`). -/
def stepRoot (fns : List FunDef) (s : Step) (keep : Bool) (Γ : List (Id × Ty)) (Gs : List Fact)
    (t : Expr) : Option Expr :=
  let Fs := ctxFacts Γ ++ Gs.filter isPath
  if (tcE cs ss GT [] Γ t).isSome && (oneWay cs ss s.rule Fs t s.result &&
      (!keep || revCheck cs ss s.rule Fs t s.result || freeOfStuck cs ss GT fns Γ t ||
        keepsStuck cs (noInvCtor cs ss) (freeOfStuck cs ss GT fns Γ) t s.result) ||
      oneWay cs ss s.rule Fs s.result t && revCheck cs ss s.rule Fs s.result t ||
      s.rule == "unfold" && (unfoldCheck fns t s.result || unfoldCheck fns s.result t) ||
      casesCheck cs ss GT fns keep Γ Fs t s.result) then some s.result
  else none

end

section
variable (cs : List Constructor) (ss : List ADTSort)

/-- The term `e` after the step `s` at the position `p` of it, inside of the arguments of calls, of
lambdas and of all other terms (`stepIn`), where the facts `Fs` hold, with its type. With `keep`, it
gets stuck where `e` does. -/
def stepAt (fns : List FunDef) (s : Step) (keep : Bool) (Γ : List (Id × Ty)) (Fs : List Fact)
    (p : List Nat) (e : Expr) : Option (Expr × Ty) :=
  let GT := gtOf fns cs ss (.Tuple [e, s.result])
  (stepIn cs ss GT [] (stepRoot cs ss GT fns s keep) Γ (Fs.filter (inPath Γ)) p e).bind fun e' =>
  if inCtx Γ e && inCtx Γ e' then (tcE cs ss GT [] Γ e').map (e', ·) else none

/-- The Boolean term `e` after the step `s` at the position `p` of it (`stepAt`). -/
def stepArg (fns : List FunDef) (s : Step) (keep : Bool) (Γ : List (Id × Ty)) (Fs : List Fact)
    (p : List Nat) (e : Expr) : Option Expr :=
  if Inox.FMono.propForm e then none
  else match stepAt cs ss fns s keep Γ Fs p e with
    | some (e', .BooleanType) => if Inox.FMono.propForm e' then none else some e'
    | _ => none

/-- Whether the body `e` of a quantifier over the variables `B` has no instances that get stuck: it
is of a form that never does (`noStuck`), or it always has a value (`valued`). -/
def unstuck (fns : List FunDef) (Γ : List (Id × Ty)) (B : List Id) (e : Expr) : Bool :=
  noStuck fns cs (noInvCtor cs ss) B 1000 e ||
    inCtx Γ e && valued fns cs ss (gtOf fns cs ss e) noRich 200 false [] [] Γ e

/-- `e` after the step `s0`, inside of the arguments of calls (`stepArg`) of a term under the
connectives, the quantifiers and the lets of `e`, or one that keeps the truth of a proposition there
(`truthCheck`, with the checks for total functions where `tot` says that they are, and `propCheck`,
also with the values of the lets in their places, `inlineProp`). Where the instances of quantifiers
that get stuck don't count, the step in the body of a quantifier keeps those that do, unless there are
none. -/
def stepK (fns : List FunDef) (tot : Bool) (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr)
    (s : Step) : Option Expr :=
  rewriteH (bodyFacts cs ss) (parCtx (ctxTy cs ss)) (stepLetCtx cs ss fns)
    (fun Fs t => if Inox.Steps.truthCheck tot s.rule Fs t s.result then some s.result else none)
    (fun Γ Fs p e => (stepArg cs ss fns s false Γ Fs p e).or
      (if p.isEmpty && (let GT := gtOf fns cs ss (.Tuple [e, s.result])
          propCheck cs ss GT fns Γ Fs e s.result ||
            propCheck cs ss GT fns Γ Fs (inlineProp (bodyFacts cs ss) (parCtx (ctxTy cs ss))
              (stepLetCtx cs ss fns) Γ Fs e) s.result)
        then some s.result else none))
    (fun Γ Fs B p e => stepArg cs ss fns s (!(tot || unstuck cs ss fns Γ B e)) Γ Fs p e) Γ Fs s.pos e

/-- `e` with the result of the step `s` at its position. -/
def stepPut (fns : List FunDef) (Γ : List (Id × Ty)) (e : Expr) (s : Step) : Option Expr :=
  let put := fun p e => stepIn cs ss (gtOf fns cs ss e) [] (fun _ _ _ => some s.result) Γ [] p e
  rewriteH (fun _ _ => []) (fun _ _ => ()) (fun _ _ _ => ()) (fun _ _ => none)
    (fun _ _ p e => put p e) (fun _ _ _ p e => put p e) () [] s.pos e

/-- `e` after the step `s0`: by the checks at its position (`stepK`), or where the constraints before
and after it match (`matchCheck`), whatever the types of their terms. -/
def stepC (fns : List FunDef) (tot : Bool) (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr)
    (s0 : Step) : Option Expr :=
  let s := renameStep e s0
  (stepK cs ss fns tot Γ Fs e s).or ((stepPut cs ss fns Γ e s).filter (matchCheck fns e))

end

include hO in
theorem oneWay_ok {rule : String} {Fs : List Fact} {t t' : Expr}
    (h : oneWay (pCs P) (pSs P) rule Fs t t' = true) :
    Inox.Simplified.Refines (A := asmC noGraph O P) O P Fs t t' := by
  simp only [oneWay, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((h | h) | ⟨_, (h | h) | h⟩) | ⟨_, h | h⟩) | ⟨_, h⟩
  · exact ruleCheck_refines hO (by cases P; exact ⟨_, _, _, _, rfl⟩) h
  · exact Inox.Steps.stepCheck_refines hO Inox.FLocal.asmC_local h
  · exact betaCheck_refines hO h
  · exact betaVarCheck_refines hO h
  · exact betaLetsCheck_refines hO h
  · exact letLitCheck_refines hO h
  · exact testerCheck_refines h
  · cases P; exact memberCheck_refines hO rfl h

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
theorem freeOfStuck_ok {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
    {t : Expr} (h : freeOfStuck (pCs P) (pSs P) GT (progFuns P) Γ t = true) {tys : List TypeBinding}
    {vs : List Binding} (hσ : TyAgree [] tys) (hB : Bnd Γ vs)
    (hV : CtxV (O.withAnswers (mixAns O P)) P Γ vs) (n : Int) :
    feval noGraph O P n (.Env tys vs) t ≠ .Stuck := by
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    exact noStuck_never rfl (fun _ _ h => h) (fun c hc tps => construct_noinv' hO rfl hc) 1000 _ t n
      _ h fun x hx => (hB x).1 (ibVarTy_of_mem hx)
  · rw [show progFuns P = pFs P by cases P; rfl] at h
    obtain ⟨v, ⟨k, hk⟩, -⟩ := valued_sound hE hGT rich_none 200 _ hσ [] Γ t vs h hV (fun x _ => hB x)
      (fun f Ts w hf => by simp at hf) fun h => by cases h
    intro hst
    rw [feval_mix] at hst
    have h1 := (hE.eval (Int.le_max_left n k) t _).stuck hst
    rw [(hE.eval (Int.le_max_right n k) t _).ok hk] at h1
    cases h1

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
theorem isBoolE_ok {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vs : List Binding} (hσ : TyAgree [] tys) (hB : Bnd Γ vs)
    (hV : CtxV (O.withAnswers (mixAns O P)) P Γ vs) {e : Expr}
    (hb : isBoolE (pCs P) (pSs P) GT Γ e = true) (n : Int) (w : Value)
    (hw : feval noGraph O P n (.Env tys vs) e = .Ok w) : ∃ b, w = .BoolV b := by
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  unfold isBoolE at hb
  split at hb
  · next hT =>
    have := tcv_valTy (tcv_eval hE.rest hE.call n _ hGT [] Γ _ _ _ _ hT hV (fun x _ => hB x) hσ w
      (by rw [← feval_mix]; exact hw))
    simp only [erase] at this
    cases w <;> simp [valTy, baseV] at this
    exact ⟨_, rfl⟩
  · cases hb

include hO in
/-- `possRes` has the results of the term. -/
theorem possRes_ok {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vs : List Binding} (hσ : TyAgree [] tys) (hB : Bnd Γ vs)
    (hV : CtxV (O.withAnswers (mixAns O P)) P Γ vs) (a : Expr) (r : Res4)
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
    fun hT n w hw => tcv_valTy (tcv_eval hE.rest hE.call n _ hGT [] Γ _ _ _ _ hT hV
      (fun x _ => hB x) hσ w (by rw [← feval_mix]; exact hw))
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
      obtain ⟨v, ⟨k, hk⟩, -⟩ := valued_sound hE hGT rich_none 200 _ hσ [] Γ a vs hn.2 hV (fun x _ => hB x)
        (fun f Ts w hf => by simp at hf) fun h => by cases h
      have h1 := (hE.eval (Int.le_max_right K k) a _).ok hk
      rw [← feval_mix] at h1
      have h2 := hK _ (Int.le_max_left K k)
      rw [h1] at h2
      cases v <;> cases h2
    · simp

include hO in
/-- A step of `casesCheck` keeps the value, and with `keep` what gets stuck. -/
theorem casesCheck_keeps {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {keep : Bool}
    {Γ : List (Id × Ty)} {Fs : List Fact} {t t' : Expr} {tys : List TypeBinding} {vs : List Binding}
    (hσ : TyAgree [] tys) (hB : Bnd Γ vs) (hV : CtxV (O.withAnswers (mixAns O P)) P Γ vs)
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

include hO in
theorem stepRoot_part {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) (s : Step)
    (keep : Bool) (Γ : List (Id × Ty)) (Gs : List Fact) (e e' : Expr)
    (h : stepRoot (pCs P) (pSs P) GT (progFuns P) s keep Γ Gs e = some e') :
    PartStep (O.withAnswers (mixAns O P)) P (keep = true) GT [] Γ Gs e e' := by
  simp only [stepRoot, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨h, rfl⟩ := h
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true (unfoldCheck _ _ _)] at h
  obtain ⟨h3, h⟩ := h
  refine ⟨Option.isSome_iff_exists.1 h3, fun tys vs hσ h0 hB hV hF => ?_⟩
  obtain rfl := h0 rfl
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  have hV' : CtxV O P Γ vs := fun x T a hx ha => tcv_oracle (hV x T a hx ha)
  -- the facts hold with enough fuel, and so does the step
  obtain ⟨k, hk⟩ := pathH_facts hE hF
  have hFs : ∀ n, k ≤ n → ∀ f ∈ ctxFacts Γ ++ Gs.filter isPath, f.Holds O P n (.Env [] vs) :=
    fun n hn f hf => (List.mem_append.1 hf).elim (ctxFacts_hold hB hV' f) (hk n hn f)
  rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨-, h | h⟩) | h
  rotate_left
  · -- the rule goes back from the result to the term
    have hq : ∀ m, eval (O.withAnswers (mixAns O P)) P true (max m k) (.Env [] vs) s.result =
        eval (O.withAnswers (mixAns O P)) P true (max m k) (.Env [] vs) e := fun m => by
      have hr := oneWay_ok hO h1
      rw [← feval_mix, ← feval_mix]
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      exact revCheck_equiv rfl hr h2 _ _ (hFs _ (Int.le_max_right _ _))
    exact ⟨fun m v hv => ⟨_, (hq m).trans ((hE.eval (Int.le_max_left m k) _ _).ok hv)⟩,
      fun _ m hm => ⟨_, (hq m).trans ((hE.eval (Int.le_max_left m k) _ _).stuck hm)⟩⟩
  · rw [show progFuns P = pFs P by cases P; rfl] at h
    have hu := unfoldCheck_keeps hO h vs
    simp only [feval_mix] at hu
    exact ⟨fun m v hv => ⟨m, (hu m).ok hv⟩, fun _ m hm => ⟨m, (hu m).stuck hm⟩⟩
  · rw [show progFuns P = pFs P by cases P; rfl] at h
    have hu := fun m => unfoldCheck_back hO h vs (max m 0) (Int.le_max_right m 0)
    simp only [feval_mix] at hu
    exact ⟨fun m v hv => ⟨_, (hu m).ok ((hE.eval (Int.le_max_left m 0) _ _).ok hv)⟩,
      fun _ m hm => ⟨_, (hu m).stuck ((hE.eval (Int.le_max_left m 0) _ _).stuck hm)⟩⟩
  · exact casesCheck_keeps hO hGT hσ hB hV h fun f hf => ⟨k, fun n hn => hFs n hn f hf⟩
  have hr := oneWay_ok hO h1
  refine ⟨fun m v hv => ⟨max m k, ?_⟩, fun hk m hm => ⟨max m k, ?_⟩⟩
  · have hv := (hE.eval (Int.le_max_left m k) _ _).ok hv
    rw [← feval_mix] at hv ⊢
    exact hr _ _ v (hFs _ (Int.le_max_right _ _)) hv
  · have hm := (hE.eval (Int.le_max_left m k) _ _).stuck hm
    rw [← feval_mix] at hm ⊢
    subst hk
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h2
    rcases h2 with (h2 | h2) | h2
    · rw [← hm]
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      exact (revCheck_equiv rfl hr h2 _ _ (hFs _ (Int.le_max_right _ _))).symm
    · exact absurd hm (freeOfStuck_ok hO hGT h2 hσ hB hV _)
    · have never := fun a (ha : freeOfStuck (pCs P) (pSs P) GT (progFuns P) Γ a = true) =>
        freeOfStuck_ok hO hGT ha hσ hB hV (max m k)
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      exact keepsStuck_sound hO rfl (fun c hc tps => construct_noinv' hO rfl hc) never h2 hm

/-- The values of `e` are Booleans that `e'` has too, and, given `S`, `e'` gets stuck where `e`
does. -/
def Follows (O : Oracle) (P : Program) (S : Prop) (env : Env) (e e' : Expr) : Prop :=
  (Inox.FMono.propForm e = false ∧ Inox.FMono.propForm e' = false) ∧
    (∀ m v, feval noGraph O P m env e = .Ok v →
      ∃ b, v = .BoolV b ∧ ∃ k, feval noGraph O P k env e' = .Ok (.BoolV b)) ∧
    (S → ∀ m, feval noGraph O P m env e = .Stuck → ∃ k, feval noGraph O P k env e' = .Stuck)

/-- The terms over the variables of `Γ` have the same results with the bindings of these alone. -/
theorem ctxH_keep {Γ : List (Id × Ty)} {vars : List Binding} (hH : CtxH O P Γ (.Env [] vars)) :
    Bnd Γ (keepVars Γ vars) ∧ CtxV (O.withAnswers (mixAns O P)) P Γ (keepVars Γ vars) ∧
      ∀ a, inCtx Γ a = true → ∀ m, feval noGraph O P m (.Env [] vars) a =
        eval (O.withAnswers (mixAns O P)) P true m (.Env [] (keepVars Γ vars)) a := by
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
  · rw [feval_mix]
    exact Inox.Local.eval_local (fun z hz => (lookup_keep.1 (inCtx_free ha hz)).symm) m

include hO in
/-- The term after the step has the value of the term, up to the bodies of function values, of its
type, and with `keep` it gets stuck where the term does. -/
theorem stepAt_runs {s : Step} {keep : Bool} {Γ : List (Id × Ty)} {Fs : List Fact} {p : List Nat}
    {e e1 : Expr} {T : Ty}
    (h : stepAt (pCs P) (pSs P) (progFuns P) s keep Γ Fs p e = some (e1, T)) {env : Env}
    (hH : CtxH O P Γ env) {fuel : Int} (hF : ∀ f ∈ Fs, f.Holds O P fuel env) :
    (∀ m v, feval noGraph O P m env e = .Ok v → ∃ k w, feval noGraph O P k env e1 = .Ok w ∧
      VR (O.withAnswers (mixAns O P)) P (keep = true) v w ∧
        TCV (O.withAnswers (mixAns O P)) P (erase T) w) ∧
    (keep = true → ∀ m, feval noGraph O P m env e = .Stuck →
      ∃ k, feval noGraph O P k env e1 = .Stuck) := by
  simp only [stepAt, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff,
    Bool.and_eq_true, Prod.mk.injEq] at h
  obtain ⟨_, h1, ⟨hi, hi'⟩, _, hT, rfl, rfl⟩ := h
  have hGT := gtOf_ok P (.Tuple [e, s.result])
  obtain ⟨vars, rfl, hv⟩ := id hH
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  obtain ⟨hB, hV, ha⟩ := ctxH_keep hH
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
  have run := run_step hE (stepIn_xr (stepRoot_part hO hGT s keep) p Γ _ e _ h1) hGT tyAgree_nil
    (fun _ => rfl) hB hV hP hT
  refine ⟨fun m v hv => ?_, fun hS m hst => ?_⟩
  · rw [ha e hi] at hv
    obtain ⟨N, w, hvw, hN⟩ := (run m).1 v hv
    have hN := hN N (Int.le_refl _)
    exact ⟨N, w, by rw [ha _ hi']; exact hN, hvw, tcv_eval hE.rest hE.call N _ hGT [] Γ _ _ [] _ hT hV
      (fun x _ => hB x) tyAgree_nil w hN⟩
  · rw [ha e hi] at hst
    obtain ⟨N, hN⟩ := (run m).2 hS hst
    exact ⟨N, by rw [ha _ hi']; exact hN N (Int.le_refl _)⟩

include hO in
theorem stepArg_follows {s : Step} {keep : Bool} {Γ : List (Id × Ty)} {Fs : List Fact} {p : List Nat}
    {e e' : Expr} (h : stepArg (pCs P) (pSs P) (progFuns P) s keep Γ Fs p e = some e') {env : Env}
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
  obtain ⟨hr, hs⟩ := stepAt_runs hO h1 hH hF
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
theorem unstuck_never {Γ : List (Id × Ty)} {B : List Id} {e : Expr}
    (h : unstuck (pCs P) (pSs P) (progFuns P) Γ B e = true) {env : Env} (hH : CtxH O P Γ env)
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
    rw [show progFuns P = pFs P by cases P; rfl] at h2
    have hG := gtOf_ok P e
    rw [show progFuns P = pFs P by cases P; rfl] at hG
    obtain ⟨v, ⟨k, hk⟩, -⟩ := valued_sound hE hG rich_none 200 _ tyAgree_nil [] Γ e vars h2
      (fun x T a hx ha => tcv_oracle (hv x T a hx ha)) hb (fun f Ts w hf => by simp at hf)
      fun h => by cases h
    intro hst
    rw [feval_mix] at hst
    have h1 := (hE.eval (Int.le_max_left n k) e (.Env [] vars)).stuck hst
    have h3 := (hE.eval (Int.le_max_right n k) e (.Env [] vars)).ok hk
    rw [h1] at h3
    cases h3

include hO hTW in
/-- The result of `propCheck` holds and fails where the proposition does. -/
theorem propCheck_refines (hR : O.Respects) {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {Γ : List (Id × Ty)} {Fs : List Fact} {t t' : Expr}
    (h : propCheck (pCs P) (pSs P) GT (progFuns P) Γ Fs t t' = true) :
    RefinesH O P (CtxH O P Γ) Fs t t' := by
  intro fuel env r hF hH ht
  obtain ⟨vars, rfl, -⟩ := id hH
  obtain ⟨hB, hV, ha⟩ := ctxH_keep hH
  simp only [propCheck, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [show progFuns P = pFs P by cases P; rfl] at h
    exact matchCheck_truth hO hR hTW h ht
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

include hO hTW in
/-- The step holds and fails where the constraint does. -/
theorem stepK_refines (hR : O.Respects) {tot : Bool} (ht : tot = true → partialFns P = false)
    (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) (s : Step) (e' : Expr)
    (h : stepK (pCs P) (pSs P) (progFuns P) tot Γ Fs e s = some e') :
    RefinesH O P (CtxH O P Γ) Fs e e' := by
  refine rewriteH_refines (H := CtxH O P) hO (bodyFacts_hold hO hTW) (parCtx_hold hO hTW)
    (stepLetCtx_hold hO) (fun Fs t t' h => by
      split at h
      · next hc => cases h; exact Inox.Steps.truthCheck_refines hO ht hTW hc
      · cases h)
    (fun Γ Fs p t t' h => by
      rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
      · exact refinesH_of_follows (S := fun _ => _) fun _ env hH => stepArg_follows hO h hH
      · split at h
        · next hc =>
          cases h
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
          rcases hc.2 with hc | hc
          · exact propCheck_refines hO hTW hR (gtOf_ok P _) hc
          · exact refinesH_trans hO (inlineProp_refines (H := CtxH O P) hO (bodyFacts_hold hO hTW)
              (parCtx_hold hO hTW) (stepLetCtx_hold hO) Γ Fs t)
              (propCheck_refines hO hTW hR (gtOf_ok P _) hc)
        · cases h)
    (fun Γ Fs B p t t' h => ?_) Γ Fs _ e e' h
  -- the instances that get stuck are kept, or there are none
  have hf : ∀ fuel env, CtxH O P Γ env → (∀ f ∈ Fs, f.Holds O P fuel env) →
      Follows O P (partialFns P = true ∧ BoundIn B env) env t t' := fun fuel env hH hF => by
    obtain ⟨h1, h2, h3⟩ := stepArg_follows hO h hH hF
    refine ⟨h1, h2, fun ⟨hp, hB⟩ => ?_⟩
    cases hk : tot || unstuck (pCs P) (pSs P) (progFuns P) Γ B t with
    | false => exact h3 (by rw [hk]; rfl)
    | true =>
      rcases Bool.or_eq_true _ _ ▸ hk with hk | hk
      · rw [ht hk] at hp; cases hp
      · exact fun m hm => absurd hm (unstuck_never hO hk hH hB m)
  let S := fun env => partialFns P = true ∧ BoundIn B env
  exact ⟨⟨refinesH_of_follows (S := S) hf,
      fun hp fuel env hF hH hB => (hf fuel env hH hF).2.2 ⟨hp, hB⟩ fuel⟩,
    refinesH_of_follows (S := S) fun fuel env hH hF => follows_not (hf fuel env hH hF),
    fun hp fuel env hF hH hB => (follows_not (hf fuel env hH hF)).2.2 ⟨hp, hB⟩ fuel⟩

include hO hTW in
/-- The step holds and fails where the constraint does. -/
theorem stepC_refines (hR : O.Respects) {tot : Bool} (ht : tot = true → partialFns P = false)
    (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) (s0 : Step) (e' : Expr)
    (h : stepC (pCs P) (pSs P) (progFuns P) tot Γ Fs e s0 = some e') :
    RefinesH O P (CtxH O P Γ) Fs e e' := by
  rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
  · exact stepK_refines hO hTW hR ht Γ Fs e _ e' h
  · intro fuel env r _ ⟨vars, he, _⟩ hr
    subst he
    have hm := (Option.filter_eq_some_iff.1 h).2
    rw [show progFuns P = pFs P by cases P; rfl] at hm
    exact matchCheck_truth hO hR hTW hm hr

end

/-! ## The steps of a constraint -/

/-- `e` after the step `s0`, if it holds, by `LamBodies.stepXL` or inside of the arguments of calls
(`stepC`), where the variables of `Γ` have values of their types and the facts `Fs` hold. -/
def stepXC (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) (s0 : Step) : Option Expr :=
  (Inox.LamBodies.stepXL cs ss fns fe Fs e s0).or
    (stepC cs ss fns tot Γ Fs e s0)

/-- `e` after the steps, if each of them holds (`stepXC`). -/
def stepsApplyXC (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) : List Step → Expr → Option Expr
  | [], e => some e
  | s0 :: steps, e =>
    (stepXC cs ss fns fe tot Γ Fs e s0).bind (stepsApplyXC cs ss fns fe tot Γ Fs steps)

/-- `e` after the steps that hold (`stepXC`), each where those before it that hold have been
taken. -/
def stepsPartialXC (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) : List Step → Expr → Expr
  | [], e => e
  | s0 :: steps, e => stepsPartialXC cs ss fns fe tot Γ Fs steps
      ((stepXC cs ss fns fe tot Γ Fs e s0).getD e)

section
variable {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P) (hR : O.Respects)
  {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
  {ft : FunctionTypes} (hP : P = .Program fns cs ss is eqm ft) {fe tot : Bool}
  (hfe : fe = false → funEq P = false) (hfe' : fe = true → funEq P = true)
  (ht : tot = true → partialFns P = false)
  (Γ : List (Id × Ty)) (Fs : List Fact)
include hO hTW hR hP hfe hfe' ht

theorem stepXC_refines (e : Expr) (s0 : Step) (e1 : Expr)
    (h : stepXC cs ss fns fe tot Γ Fs e s0 = some e1) : RefinesH O P (CtxH O P Γ) Fs e e1 := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · exact refinesH_of (Inox.LamBodies.stepXL_refines hO hR hTW hP hfe hfe' Fs s0 e e1 h)
  · subst hP
    exact stepC_refines hO hTW hR ht Γ Fs e s0 e1 h

theorem stepsApplyXC_refines : ∀ (steps : List Step) (e e' : Expr),
    stepsApplyXC cs ss fns fe tot Γ Fs steps e = some e' → RefinesH O P (CtxH O P Γ) Fs e e'
  | [], e, e', h => by
    simp only [stepsApplyXC, Option.some.injEq] at h; subst h; exact refinesH_of refinesT_refl
  | s0 :: steps, e, e', h => by
    simp only [stepsApplyXC] at h
    obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact refinesH_trans hO (stepXC_refines hO hTW hR hP hfe hfe' ht Γ Fs e s0 e1 h1)
      (stepsApplyXC_refines steps e1 e' h2)

theorem stepsPartialXC_refines : ∀ (steps : List Step) (e : Expr),
    RefinesH O P (CtxH O P Γ) Fs e (stepsPartialXC cs ss fns fe tot Γ Fs steps e)
  | [], _ => refinesH_of refinesT_refl
  | s0 :: steps, e => by
    simp only [stepsPartialXC]
    refine refinesH_trans hO ?_ (stepsPartialXC_refines steps _)
    cases h : stepXC cs ss fns fe tot Γ Fs e s0 with
    | none => exact refinesH_of refinesT_refl
    | some e1 => exact stepXC_refines hO hTW hR hP hfe hfe' ht Γ Fs e s0 e1 h

end

end Inox.Joined
