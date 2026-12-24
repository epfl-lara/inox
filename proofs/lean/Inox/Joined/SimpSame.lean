/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AnswerAsm
public import Inox.Joined.LamSteps
public import Inox.Joined.SameResults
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
variables, are thus of one class where the results hold no function values (`csame_of_bodies`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Simplified Inox.Bridge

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

/-- The bodies that the steps of the simplifications of the input make of the body `b` of a lambda of
the parameters `ps`, with the same results where the facts `Fs0` hold, `b` first. -/
def sameBodies (R : InputRead) (Fs0 : List Fact) (ps : List Param) (b : Expr) : List Expr :=
  b :: simpBodies R (eqStep R Fs0) [] ps b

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

theorem sameBodies_equiv (hO : O.Sound) {As : Asm} (hA : Inox.FLocal.ALocal As) {R : InputRead}
    {Fs0 : List Fact} {ps : List Param} {b c : Expr} (h : c ∈ sameBodies R Fs0 ps b) :
    Equiv (A := As) O R.program Fs0 b c := by
  rcases List.mem_cons.mp h with rfl | h
  · exact fun _ _ _ => rfl
  · obtain ⟨⟨e, ss⟩, -, rfl⟩ := List.mem_map.mp h
    exact lamBodySteps_ind (Q := Equiv (A := As) O R.program Fs0)
      (fun _ _ _ _ => rfl) (fun h1 h2 n env hF => (h1 n env hF).trans (h2 n env hF))
      (eqStep_equiv hO hA) ss e b

end

/-! ## The closures -/

variable [Inox.Bridge.FunTyping] [ByResults]
variable {O : Oracle}

/-- Every oracle of `World` is the oracle with some answers. -/
theorem world_answers {P : Program} {W : Oracle} (h : World O P W) : ∃ qa, W = O.withAnswers qa := by
  rcases h with h | ⟨-, qa, -, h⟩
  · exact ⟨O.answer, h⟩
  · exact ⟨qa, h⟩

/-- The closures of a lambda and of the lambda of a body that the steps make of its body have the same
results. -/
theorem apply_sameBodies (hO : O.Sound) {R : InputRead} {Fs0 : List Fact} {ps : List Param}
    {b c : Expr} (h : c ∈ sameBodies R Fs0 ps b) {vs : List Binding} {xs : List Value}
    (hE : ∀ bx, bind_all (param_ids ps) xs = .Ok bx → ∀ (As : Asm) (m : Int), ∀ f ∈ Fs0,
      f.Holds (A := As) O R.program m (.Env [] (append_env bx vs)))
    {W : Oracle} (hW : World O R.program W) (n : Int) :
    apply W R.program true n (.ClosureV ps b (.Env [] vs)) xs =
      apply W R.program true n (.ClosureV ps c (.Env [] vs)) xs := by
  obtain ⟨qa, rfl⟩ := world_answers hW
  rw [apply, apply]
  split
  · rfl
  · cases hb : bind_all (param_ids ps) xs with
    | Ok bx =>
      simp only [eval_withAnswers_eq]
      exact sameBodies_equiv hO (answerAsm_local qa) h _ _ (hE bx hb _ _)
    | _ => rfl

/-- Closures of two lambdas that match, in environments that give the variables that the match pairs
equivalent values, or none, are equivalent. -/
theorem clo_ev_pairs {ps ps' : List Param} {b b' : Expr} {xs : List IdPair}
    (h : pair_expr [] [] [] (.Lambda ps b) (.Lambda ps' b') = some xs) {vs vs' : List Binding}
    (hv : ∀ x y, IdPair.IdPair x y ∈ xs →
      Inox.Equivalent.RR Inox.Equivalent.EV (lookup_var vs x) (lookup_var vs' y)) :
    Inox.Equivalent.EV (.ClosureV ps b (.Env [] vs)) (.ClosureV ps' b' (.Env [] vs')) := by
  refine Inox.Equivalent.ev_closure (pairs := xs) (by unfold pair_expr at h; exact h) ?_
  rw [Inox.Equivalent.captures_iff]
  intro x y hm
  rw [Inox.Equivalent.lookup_eq]
  have := hv x y hm
  cases h1 : lookup_var vs x <;> cases h2 : lookup_var vs' y <;> rw [h1, h2] at this
  case Ok.Ok => simpa [Inox.Equivalent.lk, Inox.Equivalent.RR] using this
  case Stuck.Stuck => simp [Inox.Equivalent.lk]
  case OutOfFuel.OutOfFuel => exact absurd h1 (Inox.Equivalent.lookup_not_oof _ _)
  all_goals exact this.elim

/-- **The function values of two lambdas whose bodies are the same once simplified**, up to the names
of the variables, are of one class, where the results are of a first-order type and the variables that
the match pairs have equivalent values. -/
theorem csame_of_bodies (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {R : InputRead}
    {Ts : List Ty} {U : Ty} (hU : FoTy R.program U) {F1 F2 : List Fact} {ps1 ps2 : List Param}
    {b1 b2 c1 c2 : Expr} (h1 : c1 ∈ sameBodies R F1 ps1 b1) (h2 : c2 ∈ sameBodies R F2 ps2 b2)
    {vs1 vs2 : List Binding}
    (f1 : SelfT O R.program (.FunctionType Ts U) (.ClosureV ps1 b1 (.Env [] vs1)))
    (f2 : SelfT O R.program (.FunctionType Ts U) (.ClosureV ps2 b2 (.Env [] vs2)))
    (hE1 : ∀ xs, TCVL O R.program Ts xs → ∀ bx, bind_all (param_ids ps1) xs = .Ok bx →
      ∀ (As : Asm) (m : Int), ∀ f ∈ F1, f.Holds (A := As) O R.program m (.Env [] (append_env bx vs1)))
    (hE2 : ∀ xs, TCVL O R.program Ts xs → ∀ bx, bind_all (param_ids ps2) xs = .Ok bx →
      ∀ (As : Asm) (m : Int), ∀ f ∈ F2, f.Holds (A := As) O R.program m (.Env [] (append_env bx vs2)))
    (hev : Inox.Equivalent.EV (.ClosureV ps1 c1 (.Env [] vs1)) (.ClosureV ps2 c2 (.Env [] vs2))) :
    CSame O R.program (.FunctionType Ts U) (.ClosureV ps1 b1 (.Env [] vs1))
      (.ClosureV ps2 b2 (.Env [] vs2)) := by
  have key : ∀ {W : Oracle}, World O R.program W → ∀ {f g : Value}, Inox.Equivalent.EV f g →
      ∀ {n : Int} {xs : List Value} {r : Value}, apply W R.program true n f xs = .Ok r →
        ∃ r', apply W R.program true n g xs = .Ok r' ∧ Inox.Equivalent.EV r r' := by
    intro W w f g hfg n xs r hr
    have := (runs_world hO hTW w).ev (n := n) hfg (Inox.Equivalent.values_refl' xs)
    rw [hr] at this
    cases hg : apply W R.program true n g xs with
    | Ok r' => rw [hg] at this; exact ⟨r', rfl, this⟩
    | _ => rw [hg] at this; exact this.elim
  have fo : ∀ {W : Oracle}, World O R.program W → ∀ {f : Value},
      SelfT O R.program (.FunctionType Ts U) f → ∀ {n : Int} {xs : List Value} {r : Value},
      TCVL O R.program Ts xs → apply W R.program true n f xs = .Ok r → FoVal r := by
    intro W w f hf n xs r hx hr
    have hrun := runs_world hO hTW w
    exact foVal_of_tcv (tcv_apply (fun _ => tcv_eval hrun.rest hrun.mono _) (hf W w).1 (tcvl_oracle hx) hr) hU
  refine csame_of_same hO hTW hU f1 f2 (fun W w xs hx n r hr => ?_) fun W w xs hx n r hr => ?_
  · have hr' := hr
    rw [apply_sameBodies hO h1 (hE1 xs hx) w] at hr'
    obtain ⟨r', h, he⟩ := key w hev hr'
    rw [← apply_sameBodies hO h2 (hE2 xs hx) w] at h
    exact ⟨n, r', h, canonD_ev (fo w f1 hx hr) he⟩
  · have hr' := hr
    rw [apply_sameBodies hO h2 (hE2 xs hx) w] at hr'
    obtain ⟨r', h, he⟩ := key w (Inox.Equivalent.eqv_symm hev) hr'
    rw [← apply_sameBodies hO h1 (hE1 xs hx) w] at h
    exact ⟨n, r', h, canonD_ev (fo w f2 hx hr) he⟩

end Inox.Joined
