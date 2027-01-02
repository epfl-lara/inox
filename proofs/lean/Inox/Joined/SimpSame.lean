/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AnswerAsm
public import Inox.Joined.LamSteps
public import Inox.Joined.PerSteps
public import Inox.Joined.SameDeep
public import Inox.Joined.TypedOfTy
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
# Lambdas that are the same once simplified

The steps of the simplifications of the input that keep the results of a term both ways, with every
assignment of truth to the assumptions (`eqStep`), keep those of the body of a lambda with every
oracle of `World`. Closures of two lambdas whose bodies they make the same, up to the names of the
variables, are thus of one class (`csame_of_bodies`), where the results have no collections of functions
(`DeepTy`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Simplified Inox.Bridge Follow

/-! ## The steps -/

/-- The datatypes of one constructor say of the variables of `Γ` of their types that they are of
this constructor. -/
def ctorFacts (cs : List Constructor) (Γ : List (Id × Ty)) : List Fact :=
  (Γ.map Prod.fst).filterMap fun x => match ibVarTy Γ x with
    | some T => match erase T with
      | .ADTType s _ => match cs.filter fun | .Constructor _ s' _ => s' == s with
        | [.Constructor c _ _] => some (.holds (.IsConstructor (.Variable x) c))
        | _ => none
      | _ => none
    | none => none

/-- `e` after the step `s`, if it keeps the results of `e` both ways, where the facts `Fs0` hold. -/
def eqStep (R : InputRead) (Fs0 : List Fact) (e : Expr) (s : Step) : Expr :=
  (rewriteAt (fun Fs t => if Inox.Steps.Exact.factLit Fs t s.result ||
        Inox.Steps.Exact.exactCheck R.ctors Fs t s.result || expandCheck Fs t s.result ||
        (ruleCheck R.ctors R.sorts s.rule Fs t s.result || Inox.Steps.stepCheck s.rule Fs t s.result) &&
        revCheck R.ctors R.sorts s.rule Fs t s.result then some s.result else none)
    (fun _ _ _ => true) Fs0 s.pos e).getD e

/-- `e` after the step `s`, if the result has the values of `e` and only these, where the variables have
values of the types `Γ` and the facts `Fs0` hold. -/
def bothStep (R : InputRead) (Γ : List (Id × Ty)) (Fs0 : List Fact) (e : Expr) (s : Step) : Expr :=
  (typedStep R.ctors R.sorts R.stepGt R.funs Γ e s).getD (eqStep R Fs0 e s)

/-- The operands of the sum or the product `e` of the operation `op`, which `parts` takes apart. -/
def chainOf (parts : Expr → Option (Expr × Expr)) : Nat → Expr → List Expr
  | 0, e => [e]
  | n + 1, e => match parts e with
    | some (a, b) => chainOf parts n a ++ chainOf parts n b
    | none => [e]

/-- The operands `es` of `op`, where those next to each other that `own` takes none of are one, nested to the right. -/
def groupRuns (own : Expr → Bool) (op : Expr → Expr → Expr) : List Expr → List Expr
  | [] => []
  | e :: es => match groupRuns own op es with
    | r :: rs => if own e || own r then e :: r :: rs else op e r :: rs
    | [] => [e]

/-- The operation `op` on the operands `es`, nested to the right, and `e` where there are none. -/
def nestR (op : Expr → Expr → Expr) (e : Expr) : List Expr → Expr
  | [] => e
  | [a] => a
  | a :: as => op a (nestR op e as)

/-- `e`, `n` deep, where the operands of a sum or of a product that mention none of the variables `xs` are one operand if they are
next to each other: `x + (c + y)` is `(x + c) + y` where `xs` has `y`. A lambda captures their value. -/
def groupCaps (xs : List Id) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let go := groupCaps xs n
    let own (e : Expr) : Bool := xs.any (occurs_free · e)
    let chain (op : Expr → Expr → Expr) (parts : Expr → Option (Expr × Expr)) : Expr :=
      nestR op e (groupRuns own op ((chainOf parts 1000 e).map go))
    match e with
    | .Plus _ _ => chain .Plus fun | .Plus a b => some (a, b) | _ => none
    | .Times _ _ => chain .Times fun | .Times a b => some (a, b) | _ => none
    | .Minus a b => .Minus (go a) (go b)
    | .Division a b => .Division (go a) (go b)
    | .Remainder a b => .Remainder (go a) (go b)
    | .Modulo a b => .Modulo (go a) (go b)
    | .UMinus a => .UMinus (go a)
    | .LessThan a b => .LessThan (go a) (go b)
    | .GreaterThan a b => .GreaterThan (go a) (go b)
    | .LessEquals a b => .LessEquals (go a) (go b)
    | .GreaterEquals a b => .GreaterEquals (go a) (go b)
    | .Equals a b => .Equals (go a) (go b)
    | .Not a => .Not (go a)
    | .Implies a b => .Implies (go a) (go b)
    | .IfExpr c a b => .IfExpr (go c) (go a) (go b)
    | .Assume c a => .Assume (go c) (go a)
    | .IsConstructor a c => .IsConstructor (go a) c
    | .ADTSelector a f => .ADTSelector (go a) f
    | .TupleSelect a i => .TupleSelect (go a) i
    | .And es => .And (es.map go)
    | .Or es => .Or (es.map go)
    | .Tuple es => .Tuple (es.map go)
    | .ADT c tps es => .ADT c tps (es.map go)
    | .Application f es => .Application (go f) (es.map go)
    | .FunctionInvocation f tps es => .FunctionInvocation f tps (es.map go)
    | e => e

/-- The body `b` of a lambda of the parameters `ps` with its sums and products grouped by `groupCaps`, if this is another body: it
is the same with these nested to the right (`Inox.Steps.Assoc.sumNorm`). -/
def grouped (ps : List Param) (b : Expr) : Option Expr :=
  let c := groupCaps (param_ids ps) 1000 b
  if !Inox.Lowered.exprEq 1000 c b && Inox.Lowered.exprEq 1000 (Inox.Steps.Assoc.sumNorm 1000 c) (Inox.Steps.Assoc.sumNorm 1000 b)
  then some c else none

/-- The bodies that the steps of the simplifications of the input make of the body `b` of a lambda of
the parameters `ps`, with the same results where its variables have values of the types `Γ` and the facts
`Fs0` hold, `b` first, and these with their sums and products grouped by what the lambda captures (`grouped`). -/
def sameBodies (R : InputRead) (Γ : List (Id × Ty)) (Fs0 : List Fact) (ps : List Param) (b : Expr) : List Expr :=
  let bs := b :: if asmsInvsFixed R.program then simpBodies R (bothStep R Γ Fs0) [] ps b else []
  bs ++ bs.filterMap (grouped ps)

section
variable {O : Oracle}

theorem ctorFacts_hold {R : InputRead} {As : Asm} {Γ : List (Id × Ty)} {env : Env} (fuel : Int)
    (h : CtxH O R.program Γ env) :
    ∀ f ∈ ctorFacts R.ctors Γ, f.Holds (A := As) O R.program fuel env := by
  intro f hf
  obtain ⟨x, -, hf⟩ := List.mem_filterMap.mp hf
  split at hf
  swap
  · cases hf
  next T hT =>
  split at hf
  swap
  · cases hf
  next s tps he =>
  split at hf
  swap
  · cases hf
  next c s' fs hc =>
  cases hf
  obtain ⟨vars, rfl, hv⟩ := h
  obtain ⟨v, hx, ht⟩ := hv x T hT
  rw [he] at ht
  obtain ⟨d, xs, Fs, rfl, hF, -⟩ := tcv_adt ht
  have hd : d = c := by
    unfold ctorTys at hF
    split at hF
    swap
    · cases hF
    next d' s1 fs1 _ tparams _ _ hl _ =>
    split at hF
    swap
    · cases hF
    next hs =>
    obtain ⟨hm, _, _, he'⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases he'
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    have : Constructor.Constructor d s1 fs1 ∈ [Constructor.Constructor c s' fs] :=
      hc ▸ List.mem_filter.mpr ⟨hm, by simpa using hs.1⟩
    simp only [List.mem_singleton, Constructor.Constructor.injEq] at this
    exact this.1
  subst hd
  simp [Fact.Holds, fevalA, env_vars, hx]

/-- A step keeps the results, with every assignment of truth to the assumptions. -/
theorem eqStep_equiv (hO : O.Sound) {As : Asm} (hA : Inox.FLocal.ALocal As) {R : InputRead}
    {Fs0 : List Fact} (e : Expr) (s : Step) :
    Equiv (A := As) O R.program Fs0 e (eqStep R Fs0 e s) := by
  unfold eqStep
  generalize h : rewriteAt _ _ _ _ _ = o
  cases o with
  | none => exact fun _ _ _ => rfl
  | some e1 =>
    refine rewriteAt_equiv (P := R.program) hO hA (fun Fs t t' ht => ?_) _ s.pos e e1 h
    split at ht
    swap
    · cases ht
    next hc =>
    cases ht
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with ((hc | hc) | hc) | ⟨hc, hr⟩
    · exact Inox.Steps.Exact.factLit_equiv hc
    · exact Inox.Steps.Exact.exactCheck_equiv hc
    · exact expandCheck_equiv hc
    · refine revCheck_equiv (P := R.program) rfl (hc.elim ?_ ?_) hr
      · exact ruleCheck_refines hO ⟨_, _, _, _, rfl⟩
      · exact Inox.Steps.stepCheck_refines hO hA

theorem bothStep_vals {R : InputRead} [Follow.AsmsSim R.program] (hO : O.Sound) (hG : ∀ e, GTSub R.program (R.stepGt e))
    {Γ : List (Id × Ty)} {Fs : List Fact} (e : Expr) (s : Step) :
    ValsTo O R.program Γ Fs e (bothStep R Γ Fs e s) ∧ ValsTo O R.program Γ Fs (bothStep R Γ Fs e s) e := by
  unfold bothStep
  cases h : typedStep R.ctors R.sorts R.stepGt R.funs Γ e s with
  | some e' => exact typedStep_vals hO hG h
  | none =>
    have hq : ∀ (qa : Question → Bool) (env : Env), (∀ m : Int, ∀ f ∈ Fs, f.Holds (A := answerAsm qa R.program) O R.program m env) →
        ∀ m, eval (O.withAnswers qa) R.program true m env e =
          eval (O.withAnswers qa) R.program true m env (eqStep R Fs e s) := fun qa env hF m => by
      rw [eval_withAnswers_eq, eval_withAnswers_eq]
      exact eqStep_equiv hO (answerAsm_local qa) e s _ _ (hF m)
    exact ⟨fun qa env _ hF m v hv => ⟨m, hq qa env hF m ▸ hv⟩, fun qa env _ hF m v hv => ⟨m, (hq qa env hF m).trans hv⟩⟩

theorem ValsTo.trans {P : Program} {Γ : List (Id × Ty)} {Fs : List Fact} {a b c : Expr}
    (h1 : ValsTo O P Γ Fs a b) (h2 : ValsTo O P Γ Fs b c) : ValsTo O P Γ Fs a c := fun qa env hH hF m v hv =>
  let ⟨_, h⟩ := h1 qa env hH hF m v hv
  h2 qa env hH hF _ v h

theorem grouped_vals {P : Program} {Γ : List (Id × Ty)} {Fs : List Fact} {ps : List Param} {b c : Expr}
    (h : grouped ps b = some c) : ValsTo O P Γ Fs b c ∧ ValsTo O P Γ Fs c b := by
  unfold grouped at h
  dsimp only at h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true] at hc
  have he := Inox.Lowered.exprEq_eq _ _ _ hc.2
  have hs : ∀ (qa : Question → Bool) (env : Env) (m : Int) (v : Value),
      eval (O.withAnswers qa) P true m env b = .Ok v ↔
        eval (O.withAnswers qa) P true m env (groupCaps (param_ids ps) 1000 b) = .Ok v := fun qa env m v => by
    rw [eval_withAnswers_eq, eval_withAnswers_eq]
    have h1 := Inox.Steps.Assoc.sumNorm_same (As := answerAsm qa P) (O := O) (P := P) (fuel := m) (env := env) 1000 b v
    have h2 := Inox.Steps.Assoc.sumNorm_same (As := answerAsm qa P) (O := O) (P := P) (fuel := m) (env := env) 1000
      (groupCaps (param_ids ps) 1000 b) v
    rw [he] at h2
    exact h1.symm.trans h2
  exact ⟨fun qa env _ _ m v hv => ⟨m, (hs qa env m v).mp hv⟩, fun qa env _ _ m v hv => ⟨m, (hs qa env m v).mpr hv⟩⟩

theorem sameBodies_vals (hO : O.Sound) {R : InputRead} (hG : ∀ e, GTSub R.program (R.stepGt e))
    {Γ : List (Id × Ty)} {Fs : List Fact} {ps : List Param} {b c : Expr} (h : c ∈ sameBodies R Γ Fs ps b) :
    ValsTo O R.program Γ Fs b c ∧ ValsTo O R.program Γ Fs c b := by
  have rf : ∀ e, ValsTo O R.program Γ Fs e e ∧ ValsTo O R.program Γ Fs e e := fun e =>
    ⟨fun _ _ _ _ m _ hv => ⟨m, hv⟩, fun _ _ _ _ m _ hv => ⟨m, hv⟩⟩
  have hb : ∀ c ∈ b :: (if asmsInvsFixed R.program then simpBodies R (bothStep R Γ Fs) [] ps b else []), ValsTo O R.program Γ Fs b c ∧ ValsTo O R.program Γ Fs c b := by
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact rf _
    split at h
    on_goal 2 => cases h
    next hfix =>
      have := Follow.asmsSim_of_fixed hfix
      obtain ⟨⟨e, ss⟩, -, rfl⟩ := List.mem_map.mp h
      exact lamBodySteps_ind (Q := fun a b => ValsTo O R.program Γ Fs a b ∧ ValsTo O R.program Γ Fs b a)
        rf (fun h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩) (bothStep_vals hO hG) ss e b
  rcases List.mem_append.mp h with h | h
  · exact hb c h
  · obtain ⟨d, hd, hg⟩ := List.mem_filterMap.mp h
    have h1 := hb d hd
    have h2 := grouped_vals (O := O) (P := R.program) (Γ := Γ) (Fs := Fs) hg
    exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

end

/-! ## The closures -/

variable [Inox.Bridge.FunTyping] [ByResults]
variable {O : Oracle}

/-- Every oracle of `World` is the oracle with some answers. -/
theorem world_answers {P : Program} {W : Oracle} (h : World O P W) : ∃ qa, W = O.withAnswers qa := by
  rcases h with h | ⟨-, qa, -, h⟩
  · exact ⟨O.answer, h⟩
  · exact ⟨qa, h⟩

/-- The closure of the lambda of a body that has the values of the body of another has the results of its
closure. -/
theorem apply_valsTo (hO : O.Sound) {R : InputRead} {Γ : List (Id × Ty)} {Fs0 : List Fact} {ps : List Param}
    {b c : Expr} (h : ValsTo O R.program Γ Fs0 b c) {vs : List Binding} {xs : List Value}
    (hC : ∀ bx, bind_all (param_ids ps) xs = .Ok bx → CtxH O R.program Γ (.Env [] (append_env bx vs)))
    (hE : ∀ bx, bind_all (param_ids ps) xs = .Ok bx → ∀ (As : Asm) (m : Int), ∀ f ∈ Fs0,
      f.Holds (A := As) O R.program m (.Env [] (append_env bx vs)))
    {W : Oracle} (hW : World O R.program W) {n : Int} {r : Value}
    (hr : apply W R.program true n (.ClosureV ps b (.Env [] vs)) xs = .Ok r) :
    ∃ m, apply W R.program true m (.ClosureV ps c (.Env [] vs)) xs = .Ok r := by
  obtain ⟨qa, rfl⟩ := world_answers hW
  rw [apply] at hr
  split at hr
  · cases hr
  next hn =>
  cases hb : bind_all (param_ids ps) xs with
  | Ok bx =>
    simp only [hb] at hr
    obtain ⟨k, hk⟩ := h qa _ (hC bx hb) (hE bx hb _) _ _ hr
    refine ⟨max k 0 + 1, ?_⟩
    rw [apply]
    split
    · omega
    · simp only [hb]
      exact ((evalOk_withAnswers (P := R.program) hO qa).eval (by omega) _ _).ok hk
  | _ => simp only [hb] at hr; cases hr

/-- The closures of a lambda and of the lambda of a body that the steps make of its body have the same
results. -/
theorem apply_sameBodies (hO : O.Sound) {R : InputRead} (hG : ∀ e, GTSub R.program (R.stepGt e))
    {Γ : List (Id × Ty)} {Fs0 : List Fact} {ps : List Param} {b c : Expr} (h : c ∈ sameBodies R Γ Fs0 ps b)
    {vs : List Binding} {xs : List Value}
    (hC : ∀ bx, bind_all (param_ids ps) xs = .Ok bx → CtxH O R.program Γ (.Env [] (append_env bx vs)))
    (hE : ∀ bx, bind_all (param_ids ps) xs = .Ok bx → ∀ (As : Asm) (m : Int), ∀ f ∈ Fs0,
      f.Holds (A := As) O R.program m (.Env [] (append_env bx vs)))
    {W : Oracle} (hW : World O R.program W) (r : Value) :
    (∃ n, apply W R.program true n (.ClosureV ps b (.Env [] vs)) xs = .Ok r) ↔
      ∃ n, apply W R.program true n (.ClosureV ps c (.Env [] vs)) xs = .Ok r :=
  have hv := sameBodies_vals (O := O) hO hG h
  ⟨fun ⟨_, hr⟩ => apply_valsTo hO hv.1 hC hE hW hr, fun ⟨_, hr⟩ => apply_valsTo hO hv.2 hC hE hW hr⟩

/-- Whether functions with equivalent results of the type `U` are of one class (`csame_of_ev_results`): `U` has no
collections of functions (`DeepTy`). -/
def resOkB (R : InputRead) (U : Ty) : Bool := deepTyB (pCs R.program) (pSs R.program) (erase U)

theorem resOkB_spec {R : InputRead} {U : Ty} (h : resOkB R U = true) : DeepTy R.program (erase U) := deepTyB_spec h

/-- Equivalent functions have equivalent results. -/
theorem apply_equiv (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P) {W : Oracle} (w : World O P W)
    {f g : Value} (hfg : Inox.Equivalent.EV f g) {n : Int} {xs : List Value} {r : Value}
    (hr : apply W P true n f xs = .Ok r) :
    ∃ r', apply W P true n g xs = .Ok r' ∧ Inox.Equivalent.EV r r' := by
  have := (runs_world hO hTW w).ev (n := n) hfg (Inox.Equivalent.values_refl' xs)
  rw [hr] at this
  cases hg : apply W P true n g xs with
  | Ok r' => rw [hg] at this; exact ⟨r', rfl, this⟩
  | _ => rw [hg] at this; exact this.elim

/-- **The function values of two lambdas whose bodies are the same once simplified**, up to the names
of the variables, are of one class, where the results are of a first-order type and the variables that
the match pairs have equivalent values. -/
theorem csame_of_bodies (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program)
    (hG : ∀ e, GTSub R.program (R.stepGt e))
    {Ts : List Ty} {U : Ty} (hU : DeepTy R.program U) {Γ1 Γ2 : List (Id × Ty)} {F1 F2 : List Fact}
    {ps1 ps2 : List Param} {b1 b2 c1 c2 : Expr} (h1 : c1 ∈ sameBodies R Γ1 F1 ps1 b1)
    (h2 : c2 ∈ sameBodies R Γ2 F2 ps2 b2)
    {vs1 vs2 : List Binding}
    (f1 : SelfT O R.program (.FunctionType Ts U) (.ClosureV ps1 b1 (.Env [] vs1)))
    (f2 : SelfT O R.program (.FunctionType Ts U) (.ClosureV ps2 b2 (.Env [] vs2)))
    (hC1 : ∀ xs, TCVL O R.program Ts xs → ∀ bx, bind_all (param_ids ps1) xs = .Ok bx →
      CtxH O R.program Γ1 (.Env [] (append_env bx vs1)))
    (hC2 : ∀ xs, TCVL O R.program Ts xs → ∀ bx, bind_all (param_ids ps2) xs = .Ok bx →
      CtxH O R.program Γ2 (.Env [] (append_env bx vs2)))
    (hE1 : ∀ xs, TCVL O R.program Ts xs → ∀ bx, bind_all (param_ids ps1) xs = .Ok bx →
      ∀ (As : Asm) (m : Int), ∀ f ∈ F1, f.Holds (A := As) O R.program m (.Env [] (append_env bx vs1)))
    (hE2 : ∀ xs, TCVL O R.program Ts xs → ∀ bx, bind_all (param_ids ps2) xs = .Ok bx →
      ∀ (As : Asm) (m : Int), ∀ f ∈ F2, f.Holds (A := As) O R.program m (.Env [] (append_env bx vs2)))
    (hev : Inox.Equivalent.EV (.ClosureV ps1 c1 (.Env [] vs1)) (.ClosureV ps2 c2 (.Env [] vs2))) :
    CSame O R.program (.FunctionType Ts U) (.ClosureV ps1 b1 (.Env [] vs1))
      (.ClosureV ps2 b2 (.Env [] vs2)) := by
  have b1 := sameBodies_vals (O := O) hO hG h1
  have b2 := sameBodies_vals (O := O) hO hG h2
  refine csame_of_ev_results hO hTW hU f1 f2.1 (fun {_} w {n xs r} hx hr => ?_) fun {_} w {n xs r} hx hr => ?_
  · obtain ⟨_, hr⟩ := apply_valsTo hO b1.1 (hC1 xs hx) (hE1 xs hx) w hr
    obtain ⟨r', hr', he⟩ := apply_equiv hO hTW w hev hr
    obtain ⟨m, hr'⟩ := apply_valsTo hO b2.2 (hC2 xs hx) (hE2 xs hx) w hr'
    exact ⟨m, r', hr', he⟩
  · obtain ⟨_, hr⟩ := apply_valsTo hO b2.1 (hC2 xs hx) (hE2 xs hx) w hr
    obtain ⟨r', hr', he⟩ := apply_equiv hO hTW w (Inox.Equivalent.eqv_symm hev) hr
    obtain ⟨m, hr'⟩ := apply_valsTo hO b1.2 (hC1 xs hx) (hE1 xs hx) w hr'
    exact ⟨m, r', hr', he⟩

end Inox.Joined
