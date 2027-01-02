/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.LamBodies
public import Inox.Joined.EqStep
public import Inox.Joined.LamBeta
public import Inox.Joined.LamTR
public import Inox.Joined.Names
public import Inox.Joined.SameValue
public import Inox.Joined.StepCtx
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
# The bodies of lambdas that Inox simplified

Inox simplifies the bodies of the functions and the constraints of the input before it unfolds them,
with the steps that the certificate gives. A lambda of the query is then the simplified one, whose
body is not that of the input: `m + a + a` is `(+ m a a)`. `simpBodies` are the bodies that the
steps make of that of a lambda of the input, each step where it holds.

The lambdas with the two bodies are different closures. Wherever the application of the first has a
value, that of the second has it too (`runTo_of_simpBodies`), up to the bodies of the function
values in it, which a value of a type of `stepResTy` doesn't have (`ext_stepResTy`).

A step may be at any position of the body, also inside of arguments of calls and of lambdas
(`lamStepAt`), where the body type checks and its values hold no functions. The variables of the
body have values of the types that their kinds in the query tell (`CtxH`), so both hold in the
environments of the applications (`BodyArgs`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Closures Inox.Lowered

/-! ## The steps in the body of a lambda -/

/-- The position in `letsE ds b` that the position `p` of `e` is, if it is in the body `b` of a
lambda of the parameters `ps` or in the value of a variable of `ds`: `ks` are the variables of `ds`,
and `acc` is the position so far. -/
def relPos (ks ps : List Id) : List Nat → Expr → Option (List Nat) → Option (List Nat)
  | [], _, acc => acc
  | i :: p, e, acc =>
    match e with
    | .Lambda ps' b =>
      if i != 2 then acc
      else if param_ids ps' == ps then some (List.replicate ks.length 2 ++ p)
      else relPos ks ps p b acc
    | .Let x v b => match i, p with
      | 2, p => relPos ks ps p b acc
      | 1, 0 :: 1 :: p' => relPos ks ps p' v (match ks.idxOf? x with
        | some n => some (List.replicate n 2 ++ 1 :: 0 :: 1 :: p')
        | none => acc)
      | _, _ => acc
    | e => match operandAt i e with
      | some e' => relPos ks ps p e' acc
      | none => acc
termination_by p => p.length

/-- `e` after the step `s` at any position of it (`stepAt`), where its variables have values of the
types `Γ` and those of `e` are of a type of `sameValTy`, if the functions assume nothing about function values. -/
def lamStepAt (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) (s : Step) : Option Expr :=
  (stepAt R.ctors R.sorts R.stepGt R.funs s false Γ [] s.pos e).bind fun (e', T) =>
    if sameValTy R.funs R.ctors R.sorts T && asmsInvsFixed R.program then some e' else none

/-- `e` after the step `s`, if it holds, with the same value (`rewriteAt`), or, where `x`, with one
that is the same up to the bodies of the function values in it. -/
def lamBodyStep? (R : InputRead) (x : Bool) (e : Expr) (s : Step) : Option Expr :=
  if x then stepV R.ctors R.sorts R.funs R.extEq s [] s.pos e
  else rewriteAt (fun Fs t => if Inox.Steps.Values.valCheck R.funs R.ctors R.sorts s.rule Fs t s.result
      then some s.result else none)
    (fun Fs t t' => revCheck R.ctors R.sorts s.rule Fs t t') [] s.pos e

/-- `e` after the step `s`, if it holds (`lamBodyStep?`, `lamStepAt`), where the variables have values
of the types `Γ`. A variable that the simplifier replaces by `true` or `false`, as the conditions
around the lambda decide it, may be bound to this value by a let of the body: the step then expands
the variable. -/
def lamBodyStep (R : InputRead) (Γ : List (Id × Ty)) (x : Bool) (e : Expr) (s : Step) : Expr :=
  (((lamBodyStep? R x e s).or (if s.result matches .BooleanLiteral _ then
    lamBodyStep? R x e { s with rule := "expand" } else none)).or (lamStepAt R Γ e s)).getD e

/-- `e` after the step `s` at any position of it, if the step back gives `e` (`lamStepAt`): wherever
the result has a value, `e` has it. -/
def lamStepBack (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) (s : Step) : Option Expr :=
  (partAt s.pos e).bind fun t =>
  (stepIn R.ctors R.sorts (R.stepGt (.Tuple [e, s.result])) []
    (fun _ _ _ => some s.result) Γ [] s.pos e).bind fun e' =>
  if (lamStepAt R Γ e' { s with result := t }).any (exprEq 1000 · e) then some e' else none

/-- `e` after the step `s`, if it holds and also fails exactly where `e` does (`revCheck`, `factLit`),
as the expansion of a variable of a let does, or with some more fuel (`bothCheck`). -/
def lamBodyStepRev? (R : InputRead) (e : Expr) (s : Step) : Option Expr :=
  rewriteAt (fun Fs t => if expandCheck Fs t s.result ||
        Inox.Steps.Values.valCheck R.funs R.ctors R.sorts s.rule Fs t s.result &&
          (revCheck R.ctors R.sorts s.rule Fs t s.result || Inox.Steps.Exact.factLit Fs t s.result) ||
        Inox.Steps.Values.bothCheck R.funs R.ctors R.sorts s.rule Fs t s.result then some s.result else none)
    (fun Fs t t' => revCheck R.ctors R.sorts s.rule Fs t t') [] s.pos e

/-- `e` after the step `s`, if `lamBodyStepRev?` takes it, or if it has a value only where `e` has it
(`lamStepBack`). The variables have values of the types `Γ`. -/
def lamBodyStepRev (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) (s : Step) : Expr :=
  ((lamBodyStepRev? R e s).or (lamStepBack R Γ e s)).getD e

/-- The body `b`, under the lets of the variables `ks`, of a lambda of the parameters `ps` in `e`
after the steps `ss` of the simplification of `e`, each of which `step` takes. -/
def lamBodySteps (R : InputRead) (step : Expr → Step → Expr) (ks ps : List Id) :
    List Step → Expr → Expr → Expr
  | [], _, b => b
  | s0 :: ss, e, b =>
    let s := renameStep e s0
    lamBodySteps R step ks ps ss
      ((stepXC R.ctors R.sorts R.stepGt R.stepEv R.funs R.extEq R.total R.ctx [] e s0).getD e)
      (match relPos ks ps s.pos e none with
        | some p => step b { s with pos := p }
        | none => b)

mutual
/-- The types whose values, where they are the same up to the bodies or the names of function
values, are the same: scalars and tuples of them. -/
def stepResTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TupleType Ts => stepResTys Ts
  | _ => false

def stepResTys : List Ty → Bool
  | [] => true
  | T :: Ts => stepResTy T && stepResTys Ts
end

/-- The bodies that the steps of the simplifications of the input, each of which `step` takes, make
of the body `b`, under the lets of the variables `ks`, of a lambda of the parameters `ps`. -/
def simpBodies (R : InputRead) (step : Expr → Step → Expr) (ks : List Id) (ps : List Param)
    (b : Expr) : List Expr :=
  (R.simps.filter fun (e, _) =>
    (param_ids ps).all fun x => (binders 1000 e).any (·.1 == x)).map fun (e, ss) =>
      lamBodySteps R step ks (param_ids ps) ss e b

/-- What the steps `ss` make of the proposition `e` of the input, one after the other: each step, with the
names of the binders of the proposition that it is of, and this proposition. -/
def stepTrail (R : InputRead) : List Step → Expr → List (Expr × Step)
  | [], _ => []
  | s0 :: ss, e =>
    (e, renameStep e s0) :: stepTrail R ss
      ((stepXC R.ctors R.sorts R.stepGt R.stepEv R.funs R.extEq R.total R.ctx [] e s0).getD e)

/-- The propositions that the input simplifies, with their steps (`stepTrail`). -/
def simpTrails (R : InputRead) : List (Expr × Thunk (List (Expr × Step))) :=
  R.simps.map fun (e, ss) => (e, Thunk.mk fun _ => stepTrail R ss e)

theorem lamBodySteps_eq_trail (R : InputRead) (step : Expr → Step → Expr) (ks ps : List Id) :
    ∀ (ss : List Step) (e b : Expr), lamBodySteps R step ks ps ss e b =
      (stepTrail R ss e).foldl (fun b q => match relPos ks ps q.2.pos q.1 none with
        | some p => step b { q.2 with pos := p }
        | none => b) b
  | [], _, _ => rfl
  | _ :: ss, _, _ => lamBodySteps_eq_trail R step ks ps ss _ _

/-- `simpBodies`, which takes the propositions between the steps from `simpTrails`: these are the same
for all lambdas. -/
def simpBodiesOnce (R : InputRead) (step : Expr → Step → Expr) (ks : List Id) (ps : List Param)
    (b : Expr) : List Expr :=
  let xs := param_ids ps
  ((simpTrails R).filter fun q => xs.all fun x => (binders 1000 q.1).any (·.1 == x)).map fun q =>
    q.2.get.foldl (fun b q => match relPos ks xs q.2.pos q.1 none with
      | some p => step b { q.2 with pos := p }
      | none => b) b

@[csimp] theorem simpBodies_eq_once : @simpBodies = @simpBodiesOnce := by
  funext R step ks ps b
  simp only [simpBodies, simpBodiesOnce, simpTrails, List.filter_map, List.map_map]
  exact List.map_congr_left fun q _ => lamBodySteps_eq_trail R step ks (param_ids ps) q.2 q.1 b

/-- What `step` makes of `b` where the condition `c` holds: of the branch `b` of a conditional expression
on `c`, whose facts have the condition. -/
def condStep1 (c : Expr) (step : Expr → Step → Expr) (b : Expr) (s : Step) : Expr :=
  match step (.IfExpr c b b) { s with pos := 2 :: s.pos } with
  | .IfExpr c' b' _ => if exprBeq c' c then b' else b
  | _ => b

/-- What `step` makes of `b` where the conditions `cs` hold (`condStep1`). -/
def condStep : List Expr → (Expr → Step → Expr) → Expr → Step → Expr
  | [], step => step
  | c :: cs, step => condStep cs (condStep1 c step)

/-- The functions that `e` calls, to the depth `n`. -/
def calleesIn : Nat → Expr → List Id
  | 0, _ => []
  | n + 1, e =>
    let all (es : List Expr) : List Id := es.flatMap (calleesIn n)
    match e with
    | .FunctionInvocation f _ es => f :: all es
    | .Let _ a b => all [a, b]
    | .Application f es => all (f :: es)
    | .ADT _ _ es => all es
    | .IsConstructor a _ | .ADTSelector a _ => calleesIn n a
    | e => match operands e with
      | some (_, es) => all es
      | none => []

/-- The lambdas that are operations, which the body `q` of the query applies: those that `L` has of
the functions that `q` calls, and of the variables of the query that `q` calls (`lamBodies`). Those of fewer
parameters come first: the solver's lambda takes only the operands that aren't constants, so that `(x, y) => f(x, y)`
stands for no operation that `y => f(c, y)` does. -/
def opLams (L : Link) (q : Expr) : List (Expr → Option Expr) :=
  if L.lf.isEmpty && L.lc.isEmpty && L.lm.isEmpty then [] else
  let ms := (calleesIn 1000 q).eraseDups.filterMap fun c =>
    ((L.lf.lookup c).or ((L.lc.lookup c).or (L.lm.lookup c))).bind fun (ps, a, _) =>
      if (opArgs a).isSome then some (ps.length, asApplied ps a) else none
  (ms.mergeSort fun a b => a.1 ≤ b.1).map Prod.snd

/-- `b` with the operations that `ms` takes as applications of lambdas (`applyOps`), and `b` with those of them that
mention a variable that isn't one of the input, which `known` tells: the solver has no lambda for an operation on
constants alone, which may be of the same form. -/
def appliedOps (known : Id → Bool) (ms : List (Expr → Option Expr)) (b : Expr) : List Expr :=
  let every := applyOps ms 100 b
  let own := applyOps (ms.map fun m t => if (fvE t).all known then none else m t) 100 b
  if Inox.exprBeq every own then [every] else [own, every]

theorem mem_appliedOps {known : Id → Bool} {ms : List (Expr → Option Expr)} {b b' : Expr}
    (h : b' ∈ appliedOps known ms b) : ∃ ms' k, b' = applyOps ms' k b := by
  unfold appliedOps at h
  dsimp only at h
  split at h
  · exact ⟨_, _, List.mem_singleton.mp h⟩
  · rcases List.mem_cons.mp h with h | h
    · exact ⟨_, _, h⟩
    · exact ⟨_, _, List.mem_singleton.mp h⟩

/-- The bodies `bs`, and those with the operations that the body `q` of the query applies as lambdas
as such applications (`appliedOps`). -/
def opBodies (L : Link) (q : Expr) (bs : List Expr) : List Expr :=
  let ms := opLams L q
  if ms.isEmpty then bs else bs ++ bs.flatMap (appliedOps (fun x => L.ρ.any (·.1 == x)) ms)

/-! The steps don't read the interpretations of the uninterpreted functions. -/

theorem lamBodySteps_interps (R : InputRead) (is : List Interpretation) {step : Expr → Step → Expr}
    {ks ps : List Id} : ∀ (ss : List Step) (e b : Expr),
      lamBodySteps { R with interps := is } step ks ps ss e b = lamBodySteps R step ks ps ss e b
  | [], _, _ => rfl
  | _ :: ss, _, _ => lamBodySteps_interps R is ss _ _

theorem simpBodies_interps (R : InputRead) (is : List Interpretation) (Γ : List (Id × Ty))
    (c : List Expr) (x : Bool) :
    simpBodies { R with interps := is } (condStep c (lamBodyStep { R with interps := is } Γ x)) =
      simpBodies R (condStep c (lamBodyStep R Γ x)) := by
  funext ks ps b
  simp only [simpBodies, lamBodySteps_interps]
  rfl

theorem simpBodiesRev_interps (R : InputRead) (is : List Interpretation) (Γ : List (Id × Ty))
    (c : List Expr) :
    simpBodies { R with interps := is } (condStep c (lamBodyStepRev { R with interps := is } Γ)) =
      simpBodies R (condStep c (lamBodyStepRev R Γ)) := by
  funext ks ps b
  simp only [simpBodies, lamBodySteps_interps]
  rfl

/-! ## The values of the simplified body -/

/-- Wherever `b` has a value in an environment of `E`, `b'` has it too, or, where `x`, one that is
the same up to the bodies of function values. -/
def RunTo (O : Oracle) (P : Program) (E : Env → Prop) (x : Bool) (b b' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (v : Value), E env → feval noGraph O P fuel env b = .Ok v →
    ∃ m v', feval noGraph O P m env b' = .Ok v' ∧ (v' = v ∨ x = true ∧ Ext O P false v v')

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {E : Env → Prop}

theorem runTo_refl {x : Bool} {b : Expr} : RunTo O P E x b b :=
  fun n _ v _ h => ⟨n, v, h, .inl rfl⟩

theorem runTo_trans {x : Bool} {a b c : Expr} (h1 : RunTo O P E x a b) (h2 : RunTo O P E x b c) :
    RunTo O P E x a c := by
  intro fuel env v hE h
  obtain ⟨m, v1, hv1, e1⟩ := h1 fuel env v hE h
  obtain ⟨k, v2, hv2, e2⟩ := h2 m env v1 hE hv1
  refine ⟨k, v2, hv2, ?_⟩
  rcases e1 with rfl | ⟨hx, e1⟩
  · exact e2
  · rcases e2 with rfl | ⟨-, e2⟩
    · exact .inr ⟨hx, e1⟩
    · exact .inr ⟨hx, ext_trans e1 e2⟩

/-- A step at any position of the body keeps its value. -/
theorem lamStepAt_runTo (hO : O.Sound) {R : InputRead}
    (hG : ∀ e, GTSub R.program (R.stepGt e)) {Γ : List (Id × Ty)} {x : Bool} {e e' : Expr}
    {s : Step} (h : lamStepAt R Γ e s = some e') : RunTo O R.program (CtxH O R.program Γ) x e e' := by
  simp only [lamStepAt, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.exists] at h
  obtain ⟨_, T, h, hT, rfl⟩ := h
  obtain ⟨hT, hfix⟩ := (Bool.and_eq_true ..).mp hT
  have := Follow.asmsSim_of_fixed hfix
  intro n env v hH hv
  obtain ⟨k, w, hw, hr, ht⟩ := (stepAt_runs hO (P := R.program) hG h hH (fuel := 0) (by simp)).1 n v hv
  refine ⟨k, w, hw, .inl (sameValTy_same (P := R.program) hT hr ht).symm⟩

theorem lamBodyStep?_runTo (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} (hTW : O.TypingWF R.program)
    {x : Bool} {e e1 : Expr} {s : Step} (h : lamBodyStep? R x e s = some e1) :
    RunTo O R.program E x e e1 := by
  unfold lamBodyStep? at h
  split at h
  · intro fuel env v _ hv
    obtain ⟨v', hv', hx⟩ := stepV_refines (P := R.program) hO hRsp hTW rfl
      (by intro h; simp [funEq, InputRead.program, h]) s [] s.pos e e1 h fuel env v (by simp) hv
    exact ⟨fuel, v', hv', .inr ⟨by assumption, hx⟩⟩
  · intro fuel env v _ hv
    refine ⟨fuel, v, rewriteAt_refines (P := R.program) hO Inox.FLocal.asmC_local ?_ ?_ [] s.pos e e1 h fuel env v (by simp)
      hv, .inl rfl⟩
    · intro Fs t t' ht
      split at ht
      · next hc =>
        cases ht
        exact Inox.Steps.Values.valCheck_refines hO Inox.FLocal.asmC_local hc
      · cases ht
    · intro Fs t t' ht hq
      split at ht
      · next hc =>
        cases ht
        exact revCheck_equiv (P := R.program) rfl
          (Inox.Steps.Values.valCheck_refines hO Inox.FLocal.asmC_local hc) hq
      · cases ht

theorem lamBodyStep_runTo (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} (hTW : O.TypingWF R.program)
    (hG : ∀ e, GTSub R.program (R.stepGt e)) (Γ : List (Id × Ty)) (x : Bool) (e : Expr) (s : Step) :
    RunTo O R.program (CtxH O R.program Γ) x e (lamBodyStep R Γ x e s) := by
  unfold lamBodyStep
  generalize h : Option.or _ (lamStepAt R Γ e s) = o
  cases o with
  | none => exact runTo_refl
  | some e1 =>
    rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact lamBodyStep?_runTo hO hRsp hTW h
      · split at h
        · exact lamBodyStep?_runTo hO hRsp hTW h
        · cases h
    · exact lamStepAt_runTo hO hG h

theorem lamBodyStepRev_runTo (hO : O.Sound) {R : InputRead}
    (hG : ∀ e, GTSub R.program (R.stepGt e)) (Γ : List (Id × Ty)) (e : Expr) (s : Step) :
    RunTo O R.program (CtxH O R.program Γ) false (lamBodyStepRev R Γ e s) e := by
  unfold lamBodyStepRev lamBodyStepRev?
  generalize h : rewriteAt _ _ _ _ _ = o
  cases o with
  | none =>
    simp only [Option.none_or]
    cases h : lamStepBack R Γ e s with
    | none => exact runTo_refl
    | some e1 =>
      simp only [lamStepBack, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
        Option.any_eq_true, Option.some.injEq] at h
      obtain ⟨t, -, _, -, ⟨e2, h2, he⟩, rfl⟩ := h
      rw [← exprEq_eq _ _ _ he]
      exact lamStepAt_runTo hO hG h2
  | some e1 =>
    simp only [Option.some_or, Option.getD_some]
    intro fuel env v _ hv
    have hb := Inox.Steps.rewriteAt_both (A := asmC noGraph O R.program) (P := R.program) hO
      Inox.FLocal.asmC_local ?_ [] s.pos e e1 h
    · obtain ⟨-, m, -, hm⟩ := hb fuel env (by simp)
      exact ⟨m, v, hm.ok hv, .inl rfl⟩
    intro Fs t t' ht
    split at ht
    · next hc =>
      cases ht
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with (hc | ⟨hc, hr⟩) | hc
      · exact Inox.Steps.both_of_equiv (expandCheck_equiv hc)
      · exact Inox.Steps.both_of_equiv (hr.elim (revCheck_equiv (P := R.program) rfl
          (Inox.Steps.Values.valCheck_refines hO Inox.FLocal.asmC_local hc)) Inox.Steps.Exact.factLit_equiv)
      · exact Inox.Steps.Values.bothCheck_both hO Inox.FLocal.asmC_local hc
    · cases ht

/-- What each step keeps, the steps of the simplification keep. -/
theorem lamBodySteps_ind {R : InputRead} {step : Expr → Step → Expr} {Q : Expr → Expr → Prop}
    (h0 : ∀ e, Q e e) (ht : ∀ {a b c}, Q a b → Q b c → Q a c) (hs : ∀ e s, Q e (step e s))
    {ks ps : List Id} : ∀ (ss : List Step) (e b : Expr), Q b (lamBodySteps R step ks ps ss e b)
  | [], _, _ => h0 _
  | s0 :: ss, e, b => by
    refine ht ?_ (lamBodySteps_ind h0 ht hs ss _ _)
    split
    · exact hs b _
    · exact h0 _

theorem runTo_mono {E' : Env → Prop} {x : Bool} {b b' : Expr} (h : RunTo O P E x b b')
    (hE : ∀ env, E' env → E env) : RunTo O P E' x b b' := fun n env v he hv => h n env v (hE env he) hv

/-- The conditions `c` hold in the environment. -/
def CondsH (O : Oracle) (P : Program) (c : List Expr) (env : Env) : Prop :=
  ∀ e ∈ c, ∃ m, feval noGraph O P m env e = .Ok (.BoolV true)

/-- Under its condition, a conditional expression has the values of its first branch. -/
theorem runTo_if (hO : O.Sound) {C : List Expr} {c b b' d d' : Expr} {x : Bool}
    (h : RunTo O P (fun env => E env ∧ CondsH O P C env) x (.IfExpr c b d) (.IfExpr c b' d')) :
    RunTo O P (fun env => E env ∧ CondsH O P (c :: C) env) x b b' := by
  intro fuel env v ⟨hE, hc⟩ hv
  obtain ⟨m, hm⟩ := hc c List.mem_cons_self
  have up : ∀ {n k : Int} {e : Expr} {v : Value}, n ≤ k → feval noGraph O P n env e = .Ok v →
      feval noGraph O P k env e = .Ok v := fun hn h =>
    (Inox.FMono.feval_mono_all hO hn _ _).ok h
  obtain ⟨k, v', hk, he⟩ := h (max m fuel) env v ⟨hE, fun e he => hc e (List.mem_cons_of_mem _ he)⟩ (by
    simp only [fevalA, eval_bool_ok.mpr (up (Int.le_max_left m fuel) hm)]
    exact up (Int.le_max_right m fuel) hv)
  simp only [fevalA] at hk
  split at hk <;> try cases hk
  next b0 hb0 =>
  have h1 := up (Int.le_max_left k m) (eval_bool_ok.mp hb0)
  rw [up (Int.le_max_right k m) hm] at h1
  cases h1
  exact ⟨k, v', hk, he⟩

/-- A relation of expressions that the steps keep, and that conditional expressions give to their first
branches where their conditions hold, is one that the steps keep where conditions hold. -/
theorem condStep_ind {Q : List Expr → Expr → Expr → Prop} (hrefl : ∀ C e, Q C e e)
    (hif : ∀ {C c b b' d d'}, Q C (.IfExpr c b d) (.IfExpr c b' d') → Q (c :: C) b b') :
    ∀ (cs : List Expr) {C : List Expr} {step : Expr → Step → Expr}, (∀ e s, Q C e (step e s)) →
      ∀ e s, Q (cs.reverse ++ C) e (condStep cs step e s)
  | [], _, _, h, e, s => h e s
  | c :: cs, C, step, h, e, s => by
    rw [List.reverse_cons, List.append_assoc]
    refine condStep_ind hrefl hif cs (C := c :: C) (fun e s => ?_) e s
    unfold condStep1
    split
    · next c' b' d heq =>
      split
      · next hc =>
        cases exprBeq_eq _ _ hc
        exact hif (heq ▸ h (.IfExpr c e e) _)
      · exact hrefl _ _
    · exact hrefl _ _

theorem condStep_runTo (hO : O.Sound) {step : Expr → Step → Expr} {x : Bool}
    (hs : ∀ e s, RunTo O P E x e (step e s)) (c : List Expr) (e : Expr) (s : Step) :
    RunTo O P (fun env => E env ∧ CondsH O P c env) x e (condStep c step e s) :=
  runTo_mono (condStep_ind (Q := fun C a b => RunTo O P (fun env => E env ∧ CondsH O P C env) x a b)
    (fun _ _ => runTo_refl) (runTo_if hO) c (C := []) (fun e s => runTo_mono (hs e s) fun _ h => h.1) e s)
    fun _ h => ⟨h.1, fun e he => h.2 e (by simpa using he)⟩

theorem condStepRev_runTo (hO : O.Sound) {step : Expr → Step → Expr}
    (hs : ∀ e s, RunTo O P E false (step e s) e) (c : List Expr) (e : Expr) (s : Step) :
    RunTo O P (fun env => E env ∧ CondsH O P c env) false (condStep c step e s) e :=
  runTo_mono (condStep_ind (Q := fun C a b => RunTo O P (fun env => E env ∧ CondsH O P C env) false b a)
    (fun _ _ => runTo_refl) (runTo_if hO) c (C := []) (fun e s => runTo_mono (hs e s) fun _ h => h.1) e s)
    fun _ h => ⟨h.1, fun e he => h.2 e (by simpa using he)⟩

/-- The environments where the variables have values of the types `Γ` and the conditions `c` hold. -/
def BodyH (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (c : List Expr) (env : Env) : Prop :=
  CtxH O P Γ env ∧ CondsH O P c env

/-- **The steps of the simplification keep the values of the body of a lambda** where its condition
holds. -/
theorem runTo_of_simpBodies (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} (hTW : O.TypingWF R.program)
    (hG : ∀ e, GTSub R.program (R.stepGt e)) {Γ : List (Id × Ty)} {c : List Expr} {x : Bool} {ks : List Id} {ps : List Param} {b b' : Expr}
    (h : b' ∈ simpBodies R (condStep c (lamBodyStep R Γ x)) ks ps b) :
    RunTo O R.program (BodyH O R.program Γ c) x b b' := by
  obtain ⟨⟨e, ss⟩, -, rfl⟩ := List.mem_map.mp h
  exact lamBodySteps_ind (fun _ => runTo_refl) runTo_trans
    (condStep_runTo hO (lamBodyStep_runTo hO hRsp hTW hG Γ x) c) ss e b

/-- Where its condition holds, the body has the values of what the steps that also fail where it does
make of it. -/
theorem runTo_of_simpBodiesRev (hO : O.Sound) {R : InputRead}
    (hG : ∀ e, GTSub R.program (R.stepGt e)) {Γ : List (Id × Ty)} {c : List Expr}
    {ks : List Id} {ps : List Param} {b b' : Expr}
    (h : b' ∈ simpBodies R (condStep c (lamBodyStepRev R Γ)) ks ps b) :
    RunTo O R.program (BodyH O R.program Γ c) false b' b := by
  obtain ⟨⟨e, ss⟩, -, rfl⟩ := List.mem_map.mp h
  exact lamBodySteps_ind (Q := fun a b => RunTo O R.program (BodyH O R.program Γ c) false b a)
    (fun _ => runTo_refl) (fun h1 h2 => runTo_trans h2 h1)
    (condStepRev_runTo hO (lamBodyStepRev_runTo hO hG Γ) c) ss e b

theorem runTo_weaken {x : Bool} {b b' : Expr} (h : RunTo O P E false b b') : RunTo O P E x b b' := by
  intro n env v hE hv
  obtain ⟨m, v', hv', h⟩ := h n env v hE hv
  exact ⟨m, v', hv', .inl (h.resolve_right (by simp))⟩

/-- The operations as applications of lambdas keep the values of the body, and the reverse. -/
theorem runTo_of_opBodies (hO : O.Sound) {L : Link} {q : Expr} {bs : List Expr} {b' : Expr}
    (h : b' ∈ opBodies L q bs) : ∃ b ∈ bs, RunTo O P E false b b' ∧ RunTo O P E false b' b := by
  unfold opBodies at h
  simp only at h
  split at h
  · exact ⟨b', h, runTo_refl, runTo_refl⟩
  · rcases List.mem_append.mp h with h | h
    · exact ⟨b', h, runTo_refl, runTo_refl⟩
    · obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
      obtain ⟨ms', k, rfl⟩ := mem_appliedOps h
      refine ⟨b, hb, fun n env v _ h => ?_, fun n env v _ h => ?_⟩
      · obtain ⟨m, hm⟩ := (applyOps_vals hO _ _).1 h
        exact ⟨m, v, hm, .inl rfl⟩
      · obtain ⟨m, hm⟩ := (applyOps_vals hO _ _).2 h
        exact ⟨m, v, hm, .inl rfl⟩

/-- Wherever an application of `w` to arguments of `A` has a value, that of `w'` has it too, or, where
`x`, one that is the same up to the bodies of function values. -/
def AppsTo (O : Oracle) (P : Program) (A : List Value → Prop) (x : Bool) (w w' : Value) : Prop :=
  ∀ {n : Int} {as : List Value} {r : Value}, A as → fapply noGraph O P n w as = .Ok r →
    ∃ m r', fapply noGraph O P m w' as = .Ok r' ∧ (r' = r ∨ x = true ∧ Ext O P false r r')

/-- The arguments `as` that the parameters `ps` take in an environment of `E`, with the variables
`vs` around the lambda. -/
def BodyArgs (E : Env → Prop) (ps : List Param) (env : Env) (as : List Value) : Prop :=
  ∀ bs, bind_all (param_ids ps) as = .Ok bs → E (.Env (env_types env) (append_env bs (env_vars env)))

/-- The applications of the closure of the simplified body have the values of those of the
closure of the body. -/
theorem appsTo_of_runTo (hO : O.Sound) {x : Bool} {b b' : Expr} (h : RunTo O P E x b b') {ps : List Param}
    {env : Env} {w : Value} (hw : ∀ {n as r}, fapply noGraph O P n w as = .Ok r →
      ∃ m, fapply noGraph O P m (.ClosureV ps b env) as = .Ok r) :
    AppsTo O P (BodyArgs E ps env) x w (.ClosureV ps b' env) := by
  intro n as r hA hr
  obtain ⟨m, hr⟩ := hw hr
  obtain ⟨tys, vs⟩ := env
  rw [fapplyA_closure] at hr
  split at hr
  · cases hr
  cases hb : bind_all (param_ids ps) as with
  | Ok bs =>
    rw [hb] at hr
    obtain ⟨k, r', hr', he⟩ := h _ _ _ (hA _ hb) hr
    refine ⟨max k 0 + 1, r', ?_, he⟩
    rw [fapplyA_closure, dite_eq_right (by omega)]
    simp only [hb, Int.add_sub_cancel]
    exact (Inox.FMono.feval_mono_all hO (show k ≤ max k 0 by omega) _ _).ok hr'
  | _ => rw [hb] at hr; cases hr


/-- `appsTo_of_runTo`, where the conditions hold in the environments of the applications. -/
theorem appsTo_of_body (hO : O.Sound) {Γ : List (Id × Ty)} {c : List Expr} {x : Bool} {b b' : Expr}
    (h : RunTo O P (BodyH O P Γ c) x b b') {ps : List Param} {tys : List TypeBinding} {vs : List Binding}
    (hc : ∀ as bs, bind_all (param_ids ps) as = .Ok bs → CondsH O P c (.Env tys (append_env bs vs)))
    {w : Value} (hw : ∀ {n as r}, fapply noGraph O P n w as = .Ok r →
      ∃ m, fapply noGraph O P m (.ClosureV ps b (.Env tys vs)) as = .Ok r) :
    AppsTo O P (BodyArgs (CtxH O P Γ) ps (.Env tys vs)) x w (.ClosureV ps b' (.Env tys vs)) :=
  fun hA hr => appsTo_of_runTo hO h hw (fun bs hb => ⟨hA bs hb, hc _ bs hb⟩) hr

mutual
/-- Values of one class of a type of `stepResTy` are the same. -/
theorem same_stepResTy {cs : List Constructor} {ss : List ADTSort} :
    ∀ (U : Ty) {r r' : Value}, stepResTy U = true → valTy cs ss U r = true →
      Inox.Classes.Same r r' → r' = r
  | U, r, r', hU, hb, hs => by
    cases U
    case TupleType Ts =>
      cases r with
      | TupleV xs =>
        obtain ⟨ws, rfl, hw⟩ := Inox.SameValues.same_tuple hs
        simp only [stepResTy, valTy] at hU hb
        rw [same_stepResTys Ts hU hb hw]
      | _ => simp [valTy, baseV] at hb
    all_goals
      rcases hs.scalar_or with h | ⟨h1, _⟩
      · exact h.symm
      · cases r <;> simp only [Inox.Equivalent.scalar, Bool.true_eq_false] at h1 <;>
          simp_all [stepResTy, valTy, baseV]

theorem same_stepResTys {cs : List Constructor} {ss : List ADTSort} :
    ∀ (Ts : List Ty) {xs ws : List Value}, stepResTys Ts = true → valTys cs ss Ts xs = true →
      List.Forall₂ Inox.Classes.Same xs ws → ws = xs
  | [], _, _, _, _, .nil => rfl
  | T :: Ts, x :: xs, w :: ws, hT, hb, .cons h hs => by
    simp only [stepResTys, valTys, Bool.and_eq_true] at hT hb
    rw [same_stepResTy T hT.1 hb.1 h, same_stepResTys Ts hT.2 hb.2 hs]
  | [], _ :: _, _, _, hb, _ => by simp [valTys] at hb
  | _ :: _, [], _, _, hb, _ => by simp [valTys] at hb
end

/-- A value of a type of `stepResTy` holds no function values that a step may have changed. -/
theorem ext_stepResTy {U : Ty} (hU : stepResTy U = true) {r r' : Value} (hr : TR Ws P U r r)
    (h : Ext O P false r r') : r' = r := by
  have hb := tr_valTy_r hr
  cases h with
  | refl => rfl
  | ev _ _ hs => exact same_stepResTy U hU hb hs
  | _ => cases U <;> simp_all [stepResTy, valTy, baseV]

end

end Inox.Joined
