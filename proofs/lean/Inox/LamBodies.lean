/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ClosedEval
public import Inox.Closures
public import Inox.Extensional
public import Inox.PropContext
public import Inox.Steps.OpLams
public import Inox.Steps.RenameLam
public import Inox.Steps.FuelFree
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
# Steps in the lambdas of extensional equalities

Where the program compares functions by their values, an equality of lambdas is the proposition
`ExtEquals`, which the oracle answers from the results of the closures under the semantics'
`eval`. A step in the body of such a lambda keeps the truth of the equality where the body has
the same results under `eval`: the checks of the steps (`Simplified.revCheck`) prove that the body
has the same results under `feval`, which is `eval` on the expressions without calls, quantifiers
or closures (`ffrag`, `feval_eval`), so the closures of the bodies have the same results at the
same arguments (`appSame_body`), and the equality holds or fails alike (`ftruth_extEq_same`).

An equality of two lambdas that are the same up to the names of their parameters, of integers or
Booleans, whose bodies have integers or Booleans as values, holds (`lamEq_truth`): the oracle
determines it (`Bridge.wf_ext_equal_closure`), and the closures have the same results.

`stepXL` takes such steps (`stepL`) where `Closures.stepX` doesn't, through the connectives of
propositions, or `PropContext.stepC`, and keeps the truth of the constraint (`stepXL_refines`).
-/

namespace Inox.LamBodies

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Simplified Inox.Closures Inox.Steps.RenameLam Inox.Steps.Quant
open Inox.Steps.Drop Inox.Scoped Inox.Bridge
open Inox.Joined (capsOf not_mem_capsOf bind_all_length)

/-! ## Expressions that `feval` evaluates as `eval` -/

/-- Expressions without calls, applications, quantifiers, propositions or closures, whose
constructions are of sorts without invariants, `n` deep. -/
def ffrag (cs : List Constructor) (ss : List ADTSort) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    let all (es : List Expr) : Bool := es.all (ffrag cs ss n)
    match e with
    | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ | .UnitLiteral => true
    | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
    | .GreaterEquals a b | .Equals a b | .Implies a b | .Let _ a b => ffrag cs ss n a && ffrag cs ss n b
    | .Not a | .UMinus a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => ffrag cs ss n a
    | .IfExpr c a b => ffrag cs ss n c && ffrag cs ss n a && ffrag cs ss n b
    | .And es | .Or es | .Tuple es => all es
    | .ADT c _ es => noInvCtor cs ss c && all es
    | _ => false

/-- Closes an equality of two matches of the same results with the same branches, whose
auxiliary functions differ. -/
macro "mclose" : tactic => `(tactic| (repeat' (first | rfl | (split <;> (try simp_all)))))

section
variable {O : Oracle} {qa : Question → Bool} {P : Program}

theorem construct_eval_noinv (_hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {c : Id} (h : noInvCtor cs ss c = true) {tps : List Ty}
    (A : Asm) (fuel : Int) (env : Env) (vs : List Value) :
    fconstructA A noGraph O P fuel env c tps vs = construct_with O qa P true fuel env c tps vs := by
  subst hP
  unfold noInvCtor at h
  cases hc : lookup_ctor cs c with
  | Ok k =>
    obtain ⟨_, s, _⟩ := k
    rw [hc] at h
    simp only at h
    cases hs : lookup_sort ss s with
    | Ok srt =>
      rw [hs] at h
      obtain ⟨_, _, inv, _⟩ := srt
      cases inv
      · simp [fconstructA, construct_with, hc, hs]
      · simp at h
    | _ => rw [hs] at h; cases h
  | _ => rw [hc] at h; cases h

set_option maxHeartbeats 1000000 in
theorem feval_eval (hO : O.Sound) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) :
    ∀ (n : Nat) (e : Expr), ffrag cs ss n e = true → ∀ (A : Asm) (fuel : Int) (env : Env),
      fevalA A noGraph O P fuel env e = eval_with O qa P true fuel env e
  | 0, _, h, _, _, _ => by simp [ffrag] at h
  | n + 1, e, h, A, fuel, env => by
    have ih := feval_eval hO hP n
    have hb : ∀ a, ffrag cs ss n a = true → ∀ env,
        feval_boolA A noGraph O P fuel env a = eval_bool_with O qa P true fuel env a := fun a ha env => by
      rw [feval_boolA, eval_bool_with, ih a ha]; mclose
    have hl : ∀ (es : List Expr), (∀ a ∈ es, ffrag cs ss n a = true) → ∀ env,
        feval_listA A noGraph O P fuel env es = eval_list_with O qa P true fuel env es ∧
        feval_andA A noGraph O P fuel env es = eval_and_with O qa P true fuel env es ∧
        feval_orA A noGraph O P fuel env es = eval_or_with O qa P true fuel env es := by
      intro es
      induction es with
      | nil => intro _ env; rw [feval_listA, eval_list_with, feval_andA, eval_and_with, feval_orA, eval_or_with]
               exact ⟨rfl, rfl, rfl⟩
      | cons a as iha =>
        intro hall env
        have ha := hall a List.mem_cons_self
        obtain ⟨h1, h2, h3⟩ := iha (fun x hx => hall x (List.mem_cons_of_mem _ hx)) env
        refine ⟨?_, ?_, ?_⟩
        · rw [feval_listA, eval_list_with, ih a ha, h1]; mclose
        · rw [feval_andA, eval_and_with, hb a ha, h2]; mclose
        · rw [feval_orA, eval_or_with, hb a ha, h3]; mclose
    unfold ffrag at h
    split at h
    all_goals simp only [Bool.and_eq_true, List.all_eq_true] at h
    all_goals first
      | (rw [fevalA, eval_with]; done)
      | (rw [fevalA, eval_with]; simp only [ih _ h.1, ih _ h.2]; mclose)
      | (rw [fevalA, eval_with]; simp only [ih _ h]; mclose)
      | (rw [fevalA, eval_with]; simp only [hb _ h.1, hb _ h.2]; mclose)
      | (rw [fevalA, eval_with]; simp only [hb _ h]; mclose)
      | (rw [fevalA, eval_with]; simp only [hb _ h.1.1, ih _ h.1.2, ih _ h.2]; mclose)
      | (rw [fevalA, eval_with]; exact (hl _ h env).2.1)
      | (rw [fevalA, eval_with]; exact (hl _ h env).2.2)
      | (rw [fevalA, eval_with]; simp only [(hl _ h env).1]; mclose)
      | (rw [fevalA, eval_with]; simp only [(hl _ h.2 env).1, construct_eval_noinv (qa := qa) hO hP h.1]; mclose)
      | (simp at h)

/-! ## Closures of bodies with the same results -/

/-- The closures of a lambda and of the same lambda with a body that has the same results under
`eval`, in the same environment, have the same results at the same arguments: each body is of
`inScope` of the parameters and of the variables that it captures. -/
theorem appSame_body (hO : O.Sound) {ps : List Param} {b b' : Expr}
    (hb : ∀ qa n env, eval_with O qa P true n env b = eval_with O qa P true n env b')
    (hs : inScope (param_ids ps ++ capsOf ps b) b = true)
    (hs' : inScope (param_ids ps ++ capsOf ps b') b' = true)
    (hf : ∀ x ∈ capsOf ps b, occurs_free x (.Lambda ps b) = true)
    (hf' : ∀ x ∈ capsOf ps b', occurs_free x (.Lambda ps b') = true) (env : Env) :
    AppSame O P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps b' (capture env (.Lambda ps b'))) := by
  obtain ⟨tys, V⟩ := env
  refine .inr ⟨ps, b, _, ps, b', _, rfl, rfl, rfl, rfl, fun qa n ws r => ?_⟩
  have hv1 : ∀ x ∈ capsOf ps b,
      lookup_var (sort_bindings (trim_vars (.Lambda ps b) [] V)) x = lookup_var V x :=
    fun x hx => Inox.Canon.lookup_sort_trim (hf x hx) V
  have hv2 : ∀ x ∈ capsOf ps b',
      lookup_var (sort_bindings (trim_vars (.Lambda ps b') [] V)) x = lookup_var V x :=
    fun x hx => Inox.Canon.lookup_sort_trim (hf' x hx) V
  simp only [capture]
  generalize sort_bindings (trim_vars (.Lambda ps b) [] V) = vs1 at hv1
  generalize sort_bindings (trim_vars (.Lambda ps b') [] V) = vs2 at hv2
  rw [apply_with, apply_with]
  split
  · exact Iff.rfl
  cases hcs : bind_all (param_ids ps) ws with
  | Ok cs =>
    simp only []
    have hk : bkeys cs = param_ids ps := bind_all_keys hcs
    have h1 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hs (tys := tys) (tys' := tys)
      (vs := append_env cs vs1) (vs' := append_env cs V)
      (fun x hx => by rw [← hk] at hx; exact lookup_append_eq hv1 cs x hx) r
    have h3 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hs' (tys := tys) (tys' := tys)
      (vs := append_env cs V) (vs' := append_env cs vs2)
      (fun x hx => by rw [← hk] at hx; exact (lookup_append_eq hv2 cs x hx).symm) r
    rw [h1, hb qa, h3]
  | Stuck => simp
  | OutOfFuel => simp

/-! ## Equalities of lambdas the same up to the names of their parameters -/

/-- The integer and the Boolean types. -/
def ibT : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

theorem baseTy_of_ibT {T : Ty} (h : ibT T = true) : BaseTy T := by
  cases T <;> simp [ibT] at h <;> trivial

/-- A body whose values are integers or Booleans, where the parameters `ps` are: one of them, a
literal, or a comparison or Boolean operation. -/
def ibRes (ps : List Param) : Expr → Bool
  | .Variable x => (param_ids ps).contains x
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | .LessThan .. | .GreaterThan .. | .LessEquals .. | .GreaterEquals .. | .Equals ..
  | .Not _ | .And _ | .Or _ | .Implies .. => true
  | _ => false

theorem lookup_bound (X : List Binding) : ∀ {ids : List Id} {ws : List Value} {cs : List Binding},
    bind_all ids ws = .Ok cs → ∀ x ∈ ids, ∃ w ∈ ws, lookup_var (append_env cs X) x = .Ok w
  | [], [], _, _, _, hx => by simp at hx
  | [], _ :: _, _, h, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _ => by simp [bind_all] at h
  | a :: ids, u :: ws, cs, h, x, hx => by
    simp only [bind_all] at h
    split at h
    · next cs' hc =>
      cases h
      simp only [append_env, lookup_var]
      by_cases hxa : x = a
      · subst hxa; exact ⟨u, List.mem_cons_self, by simp⟩
      · obtain ⟨w, hw, hl⟩ := lookup_bound X hc x (by simpa [hxa] using hx)
        exact ⟨w, List.mem_cons_of_mem _ hw, by simp [hxa, hl]⟩
    · cases h
    · cases h

theorem eval_and_base {env : Env} {n : Int} : ∀ {es : List Expr} {v : Value},
    eval_and_with O qa P true n env es = .Ok v → BaseV v
  | [], v, h => by rw [eval_and_with] at h; cases h; trivial
  | e :: rest, v, h => by
    rw [eval_and_with] at h
    split at h
    · split at h
      · exact eval_and_base h
      · cases h; trivial
    · cases h
    · cases h

theorem eval_or_base {env : Env} {n : Int} : ∀ {es : List Expr} {v : Value},
    eval_or_with O qa P true n env es = .Ok v → BaseV v
  | [], v, h => by rw [eval_or_with] at h; cases h; trivial
  | e :: rest, v, h => by
    rw [eval_or_with] at h
    split at h
    · split at h
      · cases h; trivial
      · exact eval_or_base h
    · cases h
    · cases h

theorem ibRes_eval {ps : List Param} {ws : List Value} {cs : List Binding}
    (hws : ∀ w ∈ ws, BaseV w) (hcs : bind_all (param_ids ps) ws = .Ok cs) {X : List Binding}
    {tys : List TypeBinding} {n : Int} {e : Expr} (he : ibRes ps e = true) {v : Value}
    (hv : eval_with O qa P true n (.Env tys (append_env cs X)) e = .Ok v) : BaseV v := by
  cases e <;> simp only [ibRes, reduceCtorEq] at he
  case Variable x =>
    obtain ⟨w, hw, hl⟩ := lookup_bound X hcs x (by simpa using he)
    rw [eval_with] at hv
    simp only [env_vars, hl, Result.Ok.injEq] at hv
    subst hv; exact hws w hw
  case And => rw [eval_with] at hv; exact eval_and_base hv
  case Or => rw [eval_with] at hv; exact eval_or_base hv
  all_goals
    rw [eval_with] at hv
    repeat' (first | (cases hv; done) | (cases hv; trivial) | split at hv)

theorem have_types_baseV (hO : O.Sound) (env : Env) : ∀ {vs : List Value} {Ts : List Ty},
    (∀ T ∈ Ts, BaseTy T) → O.have_types P env vs Ts = true → ∀ w ∈ vs, BaseV w
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by rw [hO.have_types _ _ _ _ (by wf_leaf)] at h; simp at h
  | v :: vs, T :: Ts, hT, h => by
    rw [hO.have_types _ _ _ _ (have_types_base_wf hO env hT)] at h
    simp only [Bool.and_eq_true] at h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (has_type_base hO (hT T List.mem_cons_self) env env w).2 h.1
    · exact have_types_baseV hO env (fun U hU => hT U (List.mem_cons_of_mem _ hU)) h.2 w hw

/-- A value of `BaseV` is extensionally equal to itself. -/
theorem det_ext_self (hO : O.Sound) {x : Value} (hx : BaseV x) :
    O.Det (.ext_equal P x x) true := by
  have hd := hO.det_answer (wf_ext_equal_base (O := O) (P := P) hx x)
  have h1 : O.ext_equal P x x = true :=
    (ext_equal_base hO hx x).2 ⟨0, (value_eq_base (fuel := 0) hO hx x).2 rfl⟩
  simp only [Oracle.answer] at hd
  rwa [h1] at hd

/-- Lambdas the same up to the names of their parameters (`lamRenS`), of integers or Booleans,
whose bodies have integers or Booleans as values (`ibRes`). -/
def lamEq (ps : List Param) (b : Expr) (ps' : List Param) (b' : Expr) : Bool :=
  lamRenS [] ps b ps' b' && (param_types ps).all ibT && ibRes ps b

/-- The oracle determines that the closures of such lambdas are equal. -/
theorem lamEq_det (hO : O.Sound) (hE : IsExt P) {ps ps' : List Param} {b b' : Expr}
    (h : lamEq ps b ps' b' = true) (env : Env) :
    O.Det (.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps' b' (capture env (.Lambda ps' b')))) true := by
  unfold lamEq at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hr, hT⟩, hb⟩ := h
  obtain ⟨tys, V⟩ := env
  have hap := fun qa n ws r => apply_lamRenS (O := O) (qa := qa) (P := P) (n := n) hO hr
    (tys := tys) (V := V) (fun p hp => by simp at hp) ws r
  have hBT : ∀ T ∈ param_types ps, BaseTy T := fun T hT' => baseTy_of_ibT (hT T hT')
  have hTs : erase_all (O.resolve_all (env_types (capture (.Env tys V) (.Lambda ps b)))
      (param_types ps)) = param_types ps := by
    simp only [capture, env_types]; rw [resolve_all_base hO _ hBT, erase_all_base hBT]
  have hres : ∀ (qa : Question → Bool) ws, (∀ w ∈ ws, BaseV w) → ∀ n x,
      apply_with O qa P true n (.ClosureV ps b (capture (.Env tys V) (.Lambda ps b))) ws = .Ok x →
        BaseV x := by
    intro qa ws hws n x hx
    simp only [capture] at hx
    rw [apply_with] at hx
    split at hx
    · cases hx
    · split at hx
      · next cs hcs => exact ibRes_eval hws hcs hb hx
      · cases hx
      · cases hx
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  simp only [IsExt] at hE
  subst hE
  refine Oracle.Det.step fun qa hqa => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  rw [hTs]
  intro ws
  have hw := have_types_base_wf (P := .Program fs cs ss is .ExtensionalEquality ft) hO noEnv
    (vs := ws) hBT
  rw [hqa _ _ (hO.det_answer hw)]
  cases hty : O.answer (.have_types (.Program fs cs ss is .ExtensionalEquality ft) noEnv ws
      (param_types ps))
  · simp
  · have hws := have_types_baseV hO noEnv hBT hty
    by_cases hex : ∃ n x, apply_with O qa (.Program fs cs ss is .ExtensionalEquality ft) true n
        (.ClosureV ps b (capture (.Env tys V) (.Lambda ps b))) ws = .Ok x
    · obtain ⟨n, x, hx⟩ := hex
      have hq := hqa _ _ (det_ext_self (P := .Program fs cs ss is .ExtensionalEquality ft) hO
        (hres qa ws hws n x hx))
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true]
      exact .inr (.inr ⟨n, x, x, ⟨hx, (hap qa n ws x).1 hx⟩, hq⟩)
    · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true,
        decide_eq_false_iff_not]
      exact .inr (.inl fun n x => ⟨fun h => hex ⟨n, x, h⟩,
        fun h => hex ⟨n, x, (hap qa n ws x).2 h⟩⟩)

/-- An equality of such lambdas holds. -/
theorem lamEq_truth (hO : O.Sound) (hE : IsExt P) {ps ps' : List Param} {b b' : Expr}
    (h : lamEq ps b ps' b' = true) (A : Asm) (G : Graph) (m : Int) (env : Env) :
    ftruthA A G O P m env (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) =
      ftruthA A G O P m env (.BooleanLiteral true) := by
  have hd := lamEq_det hO hE h env
  have h1 := hO.det hd
  have e1 : fevalA A G O P m env (.Lambda ps b) =
      .Ok (.ClosureV ps b (capture env (.Lambda ps b))) := by rw [fevalA]
  have e2 : fevalA A G O P m env (.Lambda ps' b') =
      .Ok (.ClosureV ps' b' (capture env (.Lambda ps' b'))) := by rw [fevalA]
  have e3 : fevalA A G O P m env (.BooleanLiteral true) = .Ok (.BoolV true) := by rw [fevalA]
  have e4 : ftruthA A G O P m env (.BooleanLiteral true) = .Ok true := by
    rw [ftruthA.eq_def]; simp only [e3]
  rw [e4, ftruthA]
  simp only [e1, e2]
  have hd' : O.Det (.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps' b' (capture env (.Lambda ps' b'))))
      (O.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
        (.ClosureV ps' b' (capture env (.Lambda ps' b')))) := by
    simp only [Oracle.answer] at h1 ⊢; rw [h1]; exact hd
  rw [dite_eq_left_of_eq_true (eq_true (Or.inl hd'))]
  simp only [Oracle.answer] at h1 ⊢
  rw [h1]

end

/-! ## Steps in the bodies of the lambdas of extensional equalities -/

/-- The facts of the path to a lambda that hold in its body, wherever it is applied: those of
propositions whose value doesn't depend on the fuel (`FuelFree.fuelFree`) of the variables that
the lambda captures. -/
def lamFacts (cs : List Constructor) (ss : List ADTSort) (ps : List Param) (b : Expr)
    (Fs : List Fact) : List Fact :=
  Fs.filter fun
    | .holds e => ffrag cs ss 1000 e && Inox.Steps.FuelFree.fuelFree 1000 e && inScope (capsOf ps b) e
    | _ => false

/-- The rewriting of the body `b` of a lambda of the parameters `ps` by the step `s` at the
position `p`, where the step keeps the results both ways (`revCheck`), and both bodies are of
`ffrag` and of `inScope` of the parameters and of what they capture, under the facts of the
path to the lambda that hold in its body (`lamFacts`). -/
def bodyRw (cs : List Constructor) (ss : List ADTSort) (s : Step) (ps : List Param)
    (Fs : List Fact) (p : List Nat) (b : Expr) : Option Expr :=
  (rewriteAt (fun Fs t => (if ruleCheck cs ss s.rule Fs t s.result ||
      Inox.Steps.stepCheck s.rule Fs t s.result then some s.result else none).filter
        (revCheck cs ss s.rule Fs t))
    (fun Fs t t' => revCheck cs ss s.rule Fs t t') (lamFacts cs ss ps b Fs) p b).filter fun b' =>
      ffrag cs ss 1000 b && ffrag cs ss 1000 b' && inScope (param_ids ps ++ capsOf ps b) b &&
      inScope (param_ids ps ++ capsOf ps b') b' &&
      (capsOf ps b).all (fun x => occurs_free x (.Lambda ps b)) &&
      (capsOf ps b').all (fun x => occurs_free x (.Lambda ps b'))

/-- Whether an expression is the literal `true`. -/
def isTrue : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

/-- `e` after the step `s` at the position `p`, through the connectives of propositions: in the
body of a lambda of an extensional equality (`bodyRw`), or, where functions are compared by their
values (`fe`), `evaluate` of an equality of lambdas the same up to the names of their parameters
(`lamEq`) into `true`. -/
def stepL (cs : List Constructor) (ss : List ADTSort) (fe : Bool) (s : Step) (Fs : List Fact) :
    List Nat → Expr → Option Expr
  | [], .ExtEquals (.Lambda ps b) (.Lambda ps' b') =>
    if fe && s.rule == "evaluate" && isTrue s.result && lamEq ps b ps' b' then
      some (.BooleanLiteral true)
    else none
  | 1 :: p, .PropNot a => (stepL cs ss fe s Fs p a).map .PropNot
  | (i + 1) :: p, .PropAnd es => (atIdx (stepL cs ss fe s Fs p) i es).map .PropAnd
  | (i + 1) :: p, .PropOr es => (atIdx (stepL cs ss fe s Fs p) i es).map .PropOr
  | 1 :: p, .PropImplies a b => (stepL cs ss fe s Fs p a).map (.PropImplies · b)
  | 2 :: p, .PropImplies a b => (stepL cs ss fe s Fs p b).map (.PropImplies a ·)
  | 1 :: 2 :: p, .ExtEquals (.Lambda ps b) c =>
    (bodyRw cs ss s ps Fs p b).map fun b' => .ExtEquals (.Lambda ps b') c
  | 2 :: 2 :: p, .ExtEquals c (.Lambda ps b) =>
    (bodyRw cs ss s ps Fs p b).map fun b' => .ExtEquals c (.Lambda ps b')
  | _, _ => none
termination_by p => p.length

section
variable {O : Oracle} {P : Program}

/-- The closures of a lambda and of the same lambda with a body that has the same results under
`eval` wherever the parameters are bound in the environment where it is built, have the same
results at the same arguments. -/
theorem appSame_bodyF (hO : O.Sound) {ps : List Param} {b b' : Expr} {tys : List TypeBinding}
    {V : List Binding}
    (hb : ∀ qa n (bs : List Binding), bkeys bs = param_ids ps →
      eval_with O qa P true n (.Env tys (append_env bs V)) b =
        eval_with O qa P true n (.Env tys (append_env bs V)) b')
    (hs : inScope (param_ids ps ++ capsOf ps b) b = true)
    (hs' : inScope (param_ids ps ++ capsOf ps b') b' = true)
    (hf : ∀ x ∈ capsOf ps b, occurs_free x (.Lambda ps b) = true)
    (hf' : ∀ x ∈ capsOf ps b', occurs_free x (.Lambda ps b') = true) :
    AppSame O P (.ClosureV ps b (capture (.Env tys V) (.Lambda ps b)))
      (.ClosureV ps b' (capture (.Env tys V) (.Lambda ps b'))) := by
  refine .inr ⟨ps, b, _, ps, b', _, rfl, rfl, rfl, rfl, fun qa n ws r => ?_⟩
  have hv1 : ∀ x ∈ capsOf ps b,
      lookup_var (sort_bindings (trim_vars (.Lambda ps b) [] V)) x = lookup_var V x :=
    fun x hx => Inox.Canon.lookup_sort_trim (hf x hx) V
  have hv2 : ∀ x ∈ capsOf ps b',
      lookup_var (sort_bindings (trim_vars (.Lambda ps b') [] V)) x = lookup_var V x :=
    fun x hx => Inox.Canon.lookup_sort_trim (hf' x hx) V
  simp only [capture]
  generalize sort_bindings (trim_vars (.Lambda ps b) [] V) = vs1 at hv1
  generalize sort_bindings (trim_vars (.Lambda ps b') [] V) = vs2 at hv2
  rw [apply_with, apply_with]
  split
  · exact Iff.rfl
  cases hcs : bind_all (param_ids ps) ws with
  | Ok cs =>
    simp only []
    have hk : bkeys cs = param_ids ps := bind_all_keys hcs
    have h1 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hs (tys := tys) (tys' := tys)
      (vs := append_env cs vs1) (vs' := append_env cs V)
      (fun x hx => by rw [← hk] at hx; exact lookup_append_eq hv1 cs x hx) r
    have h3 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hs' (tys := tys) (tys' := tys)
      (vs := append_env cs V) (vs' := append_env cs vs2)
      (fun x hx => by rw [← hk] at hx; exact (lookup_append_eq hv2 cs x hx).symm) r
    rw [h1, hb qa _ cs hk, h3]
  | Stuck => simp
  | OutOfFuel => simp

/-- The facts of `lamFacts` that hold where a lambda is built hold in its body, with any fuel,
wherever its parameters are bound. -/
theorem lamFacts_hold (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {ps : List Param} {b : Expr} {Fs : List Fact}
    {tys : List TypeBinding} {V : List Binding} {m0 : Int}
    (hF : ∀ f ∈ Fs, f.Holds O P m0 (.Env tys V)) (n : Int) (bs : List Binding)
    (hk : bkeys bs = param_ids ps) :
    ∀ f ∈ lamFacts cs ss ps b Fs, f.Holds O P n (.Env tys (append_env bs V)) := by
  intro f hf
  obtain ⟨hfm, hc⟩ := List.mem_filter.mp hf
  cases f with
  | holds e =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hff, hfu⟩, hsc⟩ := hc
    have h0 := hF _ hfm
    simp only [Fact.Holds] at h0 ⊢
    rw [feval_eval (qa := fun _ => true) hO hP 1000 e hff] at h0 ⊢
    rw [Inox.Steps.FuelFree.fuelFree_eval hO 1000 e hfu _ m0 n] at h0
    exact (eval_with_scoped hO hsc (fun x hx => (Inox.Steps.Drop.lookup_append_out bs V x
      (by rw [hk]; exact not_mem_capsOf hx)).symm) _).mp h0
  | _ => simp at hc

theorem bodyRw_spec (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {s : Step} {ps : List Param} {Fs : List Fact}
    {p : List Nat} {b b' : Expr} (h : bodyRw cs ss s ps Fs p b = some b') (env : Env) {m0 : Int}
    (hF : ∀ f ∈ Fs, f.Holds O P m0 env) :
    AppSame O P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps b' (capture env (.Lambda ps b'))) := by
  obtain ⟨h1, hc⟩ := filter_some h
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hf, hf'⟩, hs⟩, hs'⟩, ho⟩, ho'⟩ := hc
  have heq := rewriteAt_equiv (O := O) (P := P) hO Inox.FLocal.asmC_local (fun Fs t t' ht => by
    obtain ⟨ht, hq⟩ := filter_some ht
    split at ht
    · next hc =>
      cases ht
      have hr : Refines O P Fs t s.result := by
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · exact ruleCheck_refines hO ⟨fns, is, eqm, _, hP⟩ hc
        · exact Inox.Steps.stepCheck_refines hO Inox.FLocal.asmC_local hc
      exact revCheck_equiv hP hr hq
    · cases ht) _ p b b' h1
  obtain ⟨tys, V⟩ := env
  refine appSame_bodyF hO (fun qa n bs hk => ?_) hs hs' ho ho'
  rw [← feval_eval (qa := qa) hO hP 1000 b hf (asmC noGraph O P),
    ← feval_eval (qa := qa) hO hP 1000 b' hf' (asmC noGraph O P)]
  exact heq n _ (lamFacts_hold hO hP hF n bs hk)

theorem ftruth_all_replace {A : Asm} {G : Graph} {m : Int} {env : Env} {t t' : Expr}
    (ht : ftruthA A G O P m env t = ftruthA A G O P m env t') (post : List Expr) :
    ∀ pre : List Expr, ftruth_allA A G O P m env (pre ++ t :: post) =
      ftruth_allA A G O P m env (pre ++ t' :: post) ∧
      ftruth_anyA A G O P m env (pre ++ t :: post) =
      ftruth_anyA A G O P m env (pre ++ t' :: post)
  | [] => by
    simp only [List.nil_append]
    rw [ftruth_allA, ftruth_allA, ftruth_anyA, ftruth_anyA, ht]
    exact ⟨rfl, rfl⟩
  | a :: pre => by
    obtain ⟨h1, h2⟩ := ftruth_all_replace ht post pre
    simp only [List.cons_append]
    rw [ftruth_allA, ftruth_allA, ftruth_anyA, ftruth_anyA, h1, h2]
    exact ⟨rfl, rfl⟩

theorem ftruth_all_at {A : Asm} {G : Graph} {m : Int} {env : Env} {t t' : Expr}
    {es post : List Expr} {i : Nat} (hd : es.drop i = t :: post)
    (ht : ftruthA A G O P m env t = ftruthA A G O P m env t') :
    ftruth_allA A G O P m env es = ftruth_allA A G O P m env (es.take i ++ t' :: post) ∧
    ftruth_anyA A G O P m env es = ftruth_anyA A G O P m env (es.take i ++ t' :: post) := by
  have e : es.take i ++ t :: post = es := by rw [← hd, List.take_append_drop]
  have h := ftruth_all_replace ht post (es.take i)
  rw [e] at h
  exact h

/-- A step of `stepL` keeps whether the proposition holds or fails, with each fuel. -/
theorem stepL_truth (hO : O.Sound) (hTW : O.Answered) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {fe : Bool} (hfe : fe = true → IsExt P) (s : Step)
    (Fs : List Fact) :
    ∀ (p : List Nat) (e e' : Expr), stepL cs ss fe s Fs p e = some e' →
      ∀ A G m env m0, (∀ f ∈ Fs, f.Holds O P m0 env) →
        ftruthA A G O P m env e = ftruthA A G O P m env e'
  | p, e, e', h => by
    unfold stepL at h
    split at h
    · split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true] at hc
        exact fun _ _ _ _ _ _ => lamEq_truth hO (hfe hc.1.1.1) hc.2 _ _ _ _
      · cases h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      intro A G m env m0 hF
      have ih := stepL_truth hO hTW hP hfe s Fs _ _ _ ht' A G m env m0 hF
      rw [ftruthA, ftruthA]
      exact (ftruth_all_at hd ih).1
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      intro A G m env m0 hF
      have ih := stepL_truth hO hTW hP hfe s Fs _ _ _ ht' A G m env m0 hF
      rw [ftruthA, ftruthA]
      exact (ftruth_all_at hd ih).2
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      refine ftruth_extEq_same hO hTW (.inr ⟨_, _, by rw [fevalA], by rw [fevalA],
        bodyRw_spec hO hP hb env hF⟩) (.inl rfl)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      refine ftruth_extEq_same hO hTW (.inl rfl) (.inr ⟨_, _, by rw [fevalA], by rw [fevalA],
        bodyRw_spec hO hP hb env hF⟩)
    · cases h
termination_by p => p.length
decreasing_by all_goals (simp_all)

theorem isExt_of_funEq (h : funEq P = true) : IsExt P := by
  obtain ⟨_, _, _, _, eq, _⟩ := P
  cases eq <;> simp_all [funEq, IsExt]

theorem refinesT_of_truth {Fs : List Fact} {e e' : Expr}
    (h : ∀ A G m env, ftruthA A G O P m env e = ftruthA A G O P m env e') : RefinesT O P Fs e e' :=
  fun fuel env _ _ ht => ⟨fuel, (h _ _ fuel env) ▸ ht⟩

end

/-- `evaluate`: a term without free variables, which may call the functions `fns`, is the literal
`t'` wherever it has a value (`ClosedEval.ceval`). -/
def closedCheck (cs : List Constructor) (fns : List FunDef) (t t' : Expr) : Bool :=
  match Inox.ClosedEval.ceval fns cs 300 .nil t with
  | .lit v => (Inox.ClosedEval.litE v).any (Inox.Lowered.exprEq 1000 · t')
  | _ => false

/-- `e` after the step `s`, where it evaluates a call of functions of the program
(`closedCheck`). -/
def stepE (cs : List Constructor) (fns : List FunDef) (Fs : List Fact) (s : Step) (e : Expr) :
    Option Expr :=
  if s.rule == "evaluate" then
    rewriteAt (fun _ t => if closedCheck cs fns t s.result then some s.result else none)
      (fun _ _ _ => false) Fs s.pos e
  else none

/-- `e` after the step `s0`, if it holds: by `Closures.stepX`, or in the bodies of the lambdas of
extensional equalities and between equal lambdas (`stepL`), or where what the proposition says
around its position holds (`PropContext.stepC`), or as an operation of a quantifier that becomes the
application of a lambda (`OpLams.stepO`), or by the evaluation of the functions of the program
(`stepE`). -/
def stepXL (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) (e : Expr) (s0 : Step) : Option Expr :=
  ((((stepX cs ss fns fe Fs e s0).or (stepL cs ss fe s0 Fs s0.pos e)).or
    (Inox.PropContext.stepC cs ss fns fe Fs e s0)).or (Inox.Steps.OpLams.stepO cs ss fe s0 s0.pos e)).or
      (stepE cs fns Fs s0 e)

/-- `e` after the steps `ss`, if each of them holds (`stepXL`). -/
def stepsApplyXL (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) : List Step → Expr → Option Expr
  | [], e => some e
  | s0 :: steps, e => (stepXL cs ss fns fe Fs e s0).bind (stepsApplyXL cs ss fns fe Fs steps)

section
variable {O : Oracle} {P : Program}

theorem stepE_refines (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) (Fs : List Fact) (s : Step) (e e1 : Expr)
    (h : stepE cs fns Fs s e = some e1) : RefinesT O P Fs e e1 := by
  unfold stepE at h
  split at h
  swap
  · cases h
  refine refinesT_of (S := false) hO (refinesX_of (rewriteAt_refines hO Inox.FLocal.asmC_local
    (fun Fs t t' ht => ?_) (fun _ _ _ _ hq => by cases hq) Fs s.pos e e1 h))
  split at ht
  swap
  · cases ht
  next hc =>
  cases ht
  unfold closedCheck at hc
  split at hc
  swap
  · cases hc
  next v hv =>
  obtain ⟨l, hl, hle⟩ := (Option.any_eq_true _ _).mp hc
  cases Inox.Lowered.exprEq_eq _ _ _ hle
  intro fuel env w _ hw
  obtain ⟨tys, vars⟩ := env
  have := Inox.ClosedEval.ceval_sound hO hP 300 .nil _ fuel tys vars w
    (by simp [Inox.ClosedEval.RepE]) hw
  rw [hv] at this
  cases (by simpa [Inox.ClosedEval.Rep] using this : w = v)
  exact Inox.ClosedEval.litE_eval hl fuel _

theorem stepXL_refines (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {fe : Bool} (hfe : fe = false → funEq P = false)
    (hfe' : fe = true → funEq P = true) (Fs : List Fact) (s0 : Step) (e e1 : Expr)
    (h : stepXL cs ss fns fe Fs e s0 = some e1) : RefinesT O P Fs e e1 := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  swap
  · exact stepE_refines hO hP Fs s0 e e1 h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  swap
  · exact Inox.Steps.OpLams.stepO_refines hO hP hfe h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · exact stepX_refines hO hR hTW hP hfe Fs s0 e e1 h
    · exact fun fuel env _ hF ht => ⟨fuel, (stepL_truth hO hTW hP (fun h => isExt_of_funEq (hfe' h))
        s0 Fs _ e e1 h _ _ fuel env fuel hF) ▸ ht⟩
  · exact Inox.PropContext.stepC_refines hO hR hTW hP hfe Fs s0 e e1 h

end

end Inox.LamBodies
