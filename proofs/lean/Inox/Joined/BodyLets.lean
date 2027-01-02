/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InlineLets
public import Inox.Joined.StepCtx
public import Inox.PropLets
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
# Lets that are the body of a quantifier

The body of a quantifier may be a let around another quantifier, as in `∀w. let x = f(w) in ∀z. p`.
`openBodies` puts the values of such lets in the places of their variables and leaves the lets out, for
any values. A quantifier also counts the instances of its body that get stuck, where functions are
partial. The values may not get stuck there (`letsRun`), as the body without the lets doesn't.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Closures Inox.FMono

/-- The body of the lets of `e`. -/
def letsBody : Expr → Expr
  | .Let _ _ b => letsBody b
  | e => e

mutual
/-- The positions of the bodies of the quantifiers under the connectives and lets of `e` that are lets
of propositions, but not those inside of these bodies, and of those that have lets that a quantifier mentions
(`quantLets`), the inner ones first. -/
def letBodies : Nat → Expr → List (List Nat)
  | 0, _ => []
  | n + 1, e => match e with
    | .PropNot a => (letBodies n a).map (1 :: ·)
    | .Forall _ b =>
      if propForm b then (letBodies n b).map (2 :: ·) ++ if (quantLets b).isEmpty then [] else [[2]]
      else if propForm (letsBody b) then [[2]]
      else []
    | .PropAnd es | .PropOr es => letBodiesL n 1 es
    | .PropImplies a b | .PropEquals a b | .PropAssume a b =>
      (letBodies n a).map (1 :: ·) ++ (letBodies n b).map (2 :: ·)
    | .PropIf c a b =>
      (letBodies n c).map (1 :: ·) ++ (letBodies n a).map (2 :: ·) ++ (letBodies n b).map (3 :: ·)
    | .Assume _ a | .Let _ _ a => (letBodies n a).map (2 :: ·)
    | .IfExpr _ a b => (letBodies n a).map (2 :: ·) ++ (letBodies n b).map (3 :: ·)
    | _ => []
/-- The positions of `letBodies` in the operands `es`, the first of which is the operand `i`. -/
def letBodiesL : Nat → Nat → List Expr → List (List Nat)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, i, e :: es => (letBodies n e).map (i :: ·) ++ letBodiesL n (i + 1) es
end

/-- Whether `e` is a proposition under lets whose values never get stuck, with values of the variables `B`
and of the types `Γ`. -/
def letsRun (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef) :
    List (Id × Ty) → List Id → Expr → Bool
  | Γ, B, .Let x v b =>
    unstuck cs ss gt fns Γ B v && letsRun cs ss gt fns (stepLetCtx cs ss gt Γ x v) (x :: B) b
  | _, _, e => propForm e

/-- The variables of the lets around the body of the lets of `e`. -/
def outerLets : Expr → List Id
  | .Let x _ b => x :: outerLets b
  | _ => []

/-- `e` without the lets of the variables that `u` accepts, under its connectives, that the rest doesn't mention,
the inner ones first, as the value of a let may mention the variables of those around it. -/
def dropLetsOf (u : Id → Bool) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match e with
    | .Let x v b =>
      let b' := dropLetsOf u n b
      let r := Inox.PropLets.propSub x v 1000 b'
      if u x && !occurs_free x b' && !occurs_free x r then r else .Let x v b
    | e => Inox.PropLets.mapOperands (dropLetsOf u n) e

/-- `e` with what `f` makes of the body of its lets, in the context and with the facts of that body. -/
def underLets (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (f : List (Id × Ty) → List Fact → Expr → Expr) :
    List (Id × Ty) → List Fact → Expr → Expr
  | Γ, Fs, .Let x v b => .Let x v (underLets cs ss gt f (stepLetCtx cs ss gt Γ x v) (letFacts Fs x v) b)
  | Γ, Fs, e => f Γ Fs e

/-- The body `e` of a quantifier, with the values of its lets in the places of their variables
(`inlineProp`, `dropLetsOf`) in what `f` makes of what it says, if it is then a proposition. -/
def openBody (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef) (tot : Bool)
    (f : List (Id × Ty) → List Fact → Expr → Expr)
    (Γ : List (Id × Ty)) (Fs : List Fact) (B : List Id) (e : Expr) : Option Expr :=
  if propForm (letsBody e) && (tot || letsRun cs ss gt fns Γ B e) then
    (some (dropLetsOf ((outerLets e).contains ·) 1000
      (inlineProp (bodyFacts cs ss) (parCtx (ctxTy fns cs ss)) (stepLetCtx cs ss gt) Γ Fs
        (underLets cs ss gt f Γ Fs e)))).filter propForm
  else none

/-- `e` with the values of the lets that a quantifier mentions (`quantLets`) in the places of their variables,
and without these lets. -/
def openTop (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef)
    (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) : Expr :=
  let xs := quantLets e
  if xs.isEmpty then e else dropLetsOf (xs.contains ·) 1000
    (inlineProp (bodyFacts cs ss) (parCtx (ctxTy fns cs ss)) (stepLetCtx cs ss gt) Γ Fs e)

/-- `e` where the bodies of its quantifiers, and of those in these bodies, `n` deep, are without the lets around
propositions (`openBody`), and without those that a quantifier mentions (`openTop`). -/
def openBodies (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef) (tot : Bool) :
    Nat → List (Id × Ty) → List Fact → Expr → Expr
  | 0, _, _, e => e
  | n + 1, Γ, Fs, e =>
    (letBodies 1000 e).foldl (fun e p =>
      (rewriteH (bodyFacts cs ss) (parCtx (ctxTy fns cs ss)) (stepLetCtx cs ss gt) (fun _ _ => none)
        (fun Γ Fs p e => if p.isEmpty then some (openTop cs ss gt fns Γ Fs e) else none)
        (fun Γ Fs B p e =>
          if p.isEmpty then openBody cs ss gt fns tot (openBodies cs ss gt fns tot n) Γ Fs B e else none)
        Γ Fs p e).getD e) e

/-- `e` with the values of the lets that a quantifier mentions (`quantLets`) in the places of their variables,
and without these lets, also where they are in the body of a quantifier (`openBodies`). -/
def openLetsAt (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef) (tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) : Expr :=
  openBodies cs ss gt fns tot 20 Γ Fs (openTop cs ss gt fns Γ Fs e)

mutual
/-- The position in `openLetsAt` of `e` of what is at the position `p` of `e`: that of the body of a let that
is left out for its value. -/
def openPos : List Nat → Expr → List Nat
  | [], _ => []
  | 2 :: p, .Forall _ b =>
    if !propForm b && propForm (letsBody b) then 2 :: openLetPos p b else 2 :: openPos p b
  | i :: p, .Let x v b =>
    if inQuant x b then (if i == 2 then openPos p b else [])
    else i :: (if i == 2 then openPos p b else ((CallSteps.termAt [i] (.Let x v b)).map (openPos p)).getD p)
  | i :: p, e => i :: ((CallSteps.termAt [i] e).map (openPos p)).getD p
/-- `openPos` in the body `e` of a quantifier, whose lets are left out. -/
def openLetPos : List Nat → Expr → List Nat
  | [], _ => []
  | i :: p, .Let _ _ b => if i == 2 then openLetPos p b else []
  | 2 :: p, .Forall _ b =>
    if !propForm b && propForm (letsBody b) then 2 :: openLetPos p b else 2 :: openPos p b
  | i :: p, e => i :: ((CallSteps.termAt [i] e).map (openPos p)).getD p
end

/-- `o` after the steps of `e`, where `o` is `e` without the lets that quantifiers mention (`openLetsAt`): each
step holds between the terms without these lets, which may be the same, as where a step puts the value of one let
in another. -/
def stepsOpenXC (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (ev : List (Id × Ty) → Step → Expr → Option Expr)
    (fns : List FunDef) (fe tot : Bool) (Γ : List (Id × Ty)) (Fs : List Fact) :
    List Step → Expr → Expr → Option Expr
  | [], _, o => some o
  | s0 :: steps, e, o =>
    let s := renameStep e s0
    (putTerm s.result 1000 s.pos e).bind fun e' =>
      let o' := openLetsAt cs ss gt fns tot Γ [] e'
      if Inox.Lowered.exprEq 1000 o o' then stepsOpenXC cs ss gt ev fns fe tot Γ Fs steps e' o else
      let p := openPos s.pos e
      (CallSteps.termAt p o').bind fun r =>
        (stepXC cs ss gt ev fns fe tot Γ Fs o ⟨s.rule, p, r⟩).bind
          (stepsOpenXC cs ss gt ev fns fe tot Γ Fs steps e')

/-- `e` after the steps (`stepsApplyXC`), or without the lets that quantifiers mention after them, where it has
such lets (`stepsOpenXC`). -/
def stepsBodyXC (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (ev : List (Id × Ty) → Step → Expr → Option Expr)
    (fns : List FunDef) (fe tot : Bool) (Γ : List (Id × Ty)) (Fs : List Fact) (steps : List Step) (e : Expr) :
    Option Expr :=
  (stepsApplyXC cs ss gt ev fns fe tot Γ Fs steps e).or
    (if (letBodies 1000 e).isEmpty && (quantLets e).isEmpty then none
      else stepsOpenXC cs ss gt ev fns fe tot Γ Fs steps e (openLetsAt cs ss gt fns tot Γ [] e))

section
variable {O : Oracle} {P : Program}

/-- A constraint holds or fails as it does without such lets. -/
theorem dropLetsOf_sound (hO : O.Sound) {u : Id → Bool} {f : Int} : ∀ (n : Nat) (e : Expr) (env : Env) (r : Bool),
    ftruth noGraph O P f env e = .Ok r → ftruth noGraph O P f env (dropLetsOf u n e) = .Ok r
  | 0, _, _, _, h => by simpa [dropLetsOf] using h
  | n + 1, e, env, r, h => by
    unfold dropLetsOf
    split
    · next x v b =>
      simp only
      split
      · next hx =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
        obtain ⟨w, hw, hb⟩ := ftruth_let hO Inox.FLocal.asmC_local h
        exact Inox.PropLets.propSub_sound hO Inox.FLocal.asmC_local x hw 1000 _ hx.2 r (dropLetsOf_sound hO n b _ r hb)
      · exact h
    · cases he : Inox.PropLets.operands e with
      | none => rwa [Inox.PropLets.mapOperands_none he]
      | some es =>
        exact Inox.PropLets.mapOperands_sound he (fun a _ r => dropLetsOf_sound hO n a env r) h

theorem underLets_refines (hO : O.Sound) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    (hG : ∀ e, GTSub P (gt e)) {f : List (Id × Ty) → List Fact → Expr → Expr}
    (hf : ∀ Γ Fs e, RefinesH O P (CtxH O P Γ) Fs e (f Γ Fs e)) : ∀ (e : Expr) (Γ : List (Id × Ty)) (Fs : List Fact),
      RefinesH O P (CtxH O P Γ) Fs e (underLets (pCs P) (pSs P) gt f Γ Fs e)
  | e, Γ, Fs => by
    unfold underLets
    split
    · next x v b =>
      exact refinesH_Let_2 hO (fun n env w => stepLetCtx_hold hO hG Γ x v n env w) (underLets_refines hO hG hf b _ _)
    · exact hf _ _ _
termination_by e => sizeOf e

/-- A proposition under lets has no other value than one that holds it. -/
theorem letsBody_value : ∀ (e : Expr) {n : Int} {env : Env} {v : Value}, propForm (letsBody e) = true →
    feval noGraph O P n env e = .Ok v → ∃ p E, v = .PropV p E
  | e, n, env, v, hp, h => by
    unfold letsBody at hp
    split at hp
    · next x w b =>
      rw [fevalA] at h
      split at h
      · exact letsBody_value b hp h
      all_goals cases h
    · cases e <;> simp [propForm] at hp <;> (rw [fevalA] at h; cases h; exact ⟨_, _, rfl⟩)

/-- The negation of a proposition under lets, as a term, has no value. -/
theorem letsBody_not {e : Expr} (hp : propForm (letsBody e) = true) {n : Int} {env : Env} {v : Value} :
    feval noGraph O P n env (.Not e) ≠ .Ok v := by
  intro h
  simp only [fevalA, feval_boolA] at h
  cases hv : feval noGraph O P n env e with
  | Ok w => obtain ⟨p, E, rfl⟩ := letsBody_value e hp hv; rw [hv] at h; cases h
  | Stuck => rw [hv] at h; cases h
  | OutOfFuel => rw [hv] at h; cases h

theorem not_propForm_stuck {e : Expr} (hp : propForm e = true) (n : Int) (env : Env) :
    feval noGraph O P n env (.Not e) = .Stuck := by
  cases e <;> simp [propForm] at hp <;> simp only [fevalA, feval_boolA]

theorem letsRun_never (hO : O.Sound) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    (hG : ∀ e, GTSub P (gt e)) : ∀ (e : Expr) {Γ : List (Id × Ty)} {B : List Id} {env : Env},
    letsRun (pCs P) (pSs P) gt (progFuns P) Γ B e = true → CtxH O P Γ env → BoundIn B env → ∀ n : Int,
      feval noGraph O P n env e ≠ .Stuck
  | e, Γ, B, env, h, hH, hB, n => by
    unfold letsRun at h
    split at h
    · next x v b =>
      rw [Bool.and_eq_true] at h
      have hv := unstuck_never hO hG h.1 hH hB n
      rw [fevalA]
      split
      · next w hw =>
        exact letsRun_never hO hG b h.2 (stepLetCtx_hold hO hG _ _ _ _ _ _ hH hw) (boundIn_bind hB x w) n
      · next hs => exact absurd hs hv
      · intro h; cases h
    · cases e <;> simp [propForm] at h <;> (rw [fevalA]; intro h; cases h)

/-- The body without the lets holds, fails and gets stuck where the one with them does. -/
theorem openBody_refines (hO : O.Sound) (hTW : O.TypingWF P)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e)) {tot : Bool}
    (ht : tot = true → partialFns P = false) {f : List (Id × Ty) → List Fact → Expr → Expr}
    (hf : ∀ Γ Fs e, RefinesH O P (CtxH O P Γ) Fs e (f Γ Fs e)) {Γ : List (Id × Ty)} {Fs : List Fact} {B : List Id}
    {e e' : Expr} (h : openBody (pCs P) (pSs P) gt (progFuns P) tot f Γ Fs B e = some e') :
    (RefinesH O P (CtxH O P Γ) Fs e e' ∧ StuckH O P (CtxH O P Γ) Fs B e e') ∧
      RefinesH O P (CtxH O P Γ) Fs (.Not e) (.Not e') ∧ StuckH O P (CtxH O P Γ) Fs B (.Not e) (.Not e') := by
  unfold openBody at h
  split at h
  swap
  · cases h
  next hc =>
  obtain ⟨hp, hr⟩ := (Bool.and_eq_true _ _).mp hc
  obtain ⟨h, hp'⟩ := Option.filter_eq_some_iff.1 h
  cases h
  refine ⟨⟨?_, fun hpt fuel env _ hH hB hs => ?_⟩, fun fuel env r _ _ h => ?_,
    fun _ fuel env _ _ _ _ => ⟨fuel, not_propForm_stuck hp' fuel env⟩⟩
  · exact refinesH_trans hO (underLets_refines hO hG hf e Γ Fs) (refinesH_trans hO
      (inlineProp_refines (H := CtxH O P) hO (bodyFacts_hold (P := P) hO hTW.toAnswered)
        (parCtx_hold hO hTW.toAnswered) (stepLetCtx_hold hO hG) Γ Fs _) fun fuel env r _ _ h =>
          ⟨fuel, dropLetsOf_sound hO _ _ env r h⟩)
  · rcases Bool.or_eq_true _ _ ▸ hr with hr | hr
    · rw [ht hr] at hpt; cases hpt
    · exact absurd hs (letsRun_never hO hG e hr hH hB fuel)
  · rw [ftruthA_leaf _ _ _ _ _ _ rfl] at h
    cases hv : feval noGraph O P fuel env (.Not e) with
    | Ok v => exact absurd hv (letsBody_not hp)
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h

theorem openTop_refines (hO : O.Sound) (hTW : O.TypingWF P)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e))
    (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) :
    RefinesH O P (CtxH O P Γ) Fs e (openTop (pCs P) (pSs P) gt (progFuns P) Γ Fs e) := by
  unfold openTop
  dsimp only
  split
  · exact refinesH_of refinesT_refl
  · exact refinesH_trans hO (inlineProp_refines (H := CtxH O P) hO (bodyFacts_hold (P := P) hO hTW.toAnswered)
      (parCtx_hold hO hTW.toAnswered) (stepLetCtx_hold hO hG) Γ Fs e) fun fuel env r _ _ h =>
        ⟨fuel, dropLetsOf_sound hO _ _ env r h⟩

/-- The constraint without the lets in the bodies of quantifiers holds and fails where it does. -/
theorem openBodies_refines (hO : O.Sound) (hTW : O.TypingWF P)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e)) {tot : Bool}
    (ht : tot = true → partialFns P = false) : ∀ (n : Nat) (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr),
    RefinesH O P (CtxH O P Γ) Fs e (openBodies (pCs P) (pSs P) gt (progFuns P) tot n Γ Fs e)
  | 0, _, _, _ => refinesH_of refinesT_refl
  | n + 1, Γ, Fs, e => by
    unfold openBodies
    generalize letBodies 1000 e = ps
    induction ps generalizing e with
    | nil => exact refinesH_of refinesT_refl
    | cons p ps ih =>
      refine refinesH_trans hO ?_ (ih _)
      dsimp only
      cases h : rewriteH (bodyFacts (pCs P) (pSs P)) (parCtx (ctxTy (progFuns P) (pCs P) (pSs P)))
        (stepLetCtx (pCs P) (pSs P) gt) (fun _ _ => none)
        (fun Γ Fs p e => if p.isEmpty then some (openTop (pCs P) (pSs P) gt (progFuns P) Γ Fs e) else none)
        (fun Γ Fs B p e => if p.isEmpty then openBody (pCs P) (pSs P) gt (progFuns P) tot
          (openBodies (pCs P) (pSs P) gt (progFuns P) tot n) Γ Fs B e else none) Γ Fs p e with
      | none => exact refinesH_of refinesT_refl
      | some e' =>
        refine rewriteH_refines (H := CtxH O P) hO (bodyFacts_hold (P := P) hO hTW.toAnswered)
          (parCtx_hold hO hTW.toAnswered) (stepLetCtx_hold hO hG) (fun _ _ _ h => by cases h)
          (fun _ _ _ _ _ h => ?_) (fun _ _ _ _ _ _ h => ?_) _ _ _ _ _ h
        · split at h
          · cases h; exact openTop_refines hO hTW hG _ _ _
          · cases h
        split at h
        · exact openBody_refines hO hTW hG ht (openBodies_refines hO hTW hG ht n) h
        · cases h

/-- The constraint without the lets that quantifiers mention holds and fails where it does. -/
theorem openLetsAt_refines (hO : O.Sound) (hTW : O.TypingWF P)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e)) {tot : Bool}
    (ht : tot = true → partialFns P = false) (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) :
    RefinesH O P (CtxH O P Γ) Fs e (openLetsAt (pCs P) (pSs P) gt (progFuns P) tot Γ Fs e) := by
  exact refinesH_trans hO (openTop_refines hO hTW hG Γ Fs e) (openBodies_refines hO hTW hG ht 20 Γ Fs _)

/-- The steps between the terms without the lets in the bodies of quantifiers keep where they hold and fail. -/
theorem stepsOpenXC_refines [Follow.AsmsSim P] (hO : O.Sound) (hTW : O.TypingWF P) (hR : O.Respects)
    {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} {ft : FunctionTypes} (hP : P = .Program fns cs ss is eqm ft) {fe tot : Bool}
    (hfe : fe = false → funEq P = false) (hfe' : fe = true → funEq P = true)
    (ht : tot = true → partialFns P = false)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e))
    {ev : List (Id × Ty) → Step → Expr → Option Expr}
    (hEv : ∀ Γ s e e', ev Γ s e = some e' → ∀ Fs, RefinesH O P (CtxH O P Γ) Fs e e')
    (Γ : List (Id × Ty)) (Fs : List Fact) : ∀ (steps : List Step) (e o o1 : Expr),
      stepsOpenXC cs ss gt ev fns fe tot Γ Fs steps e o = some o1 → RefinesH O P (CtxH O P Γ) Fs o o1
  | [], _, o, o1, h => by
    simp only [stepsOpenXC, Option.some.injEq] at h; subst h; exact refinesH_of refinesT_refl
  | s0 :: steps, e, o, o1, h => by
    simp only [stepsOpenXC] at h
    obtain ⟨e', -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · exact stepsOpenXC_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs steps e' o o1 h
    · obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨o', h1, h2⟩ := Option.bind_eq_some_iff.mp h
      exact refinesH_trans hO (stepXC_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs o _ o' h1)
        (stepsOpenXC_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs steps e' o' o1 h2)

theorem stepsBodyXC_refines [Follow.AsmsSim P] (hO : O.Sound) (hTW : O.TypingWF P) (hR : O.Respects)
    {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} {ft : FunctionTypes} (hP : P = .Program fns cs ss is eqm ft) {fe tot : Bool}
    (hfe : fe = false → funEq P = false) (hfe' : fe = true → funEq P = true)
    (ht : tot = true → partialFns P = false)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e))
    {ev : List (Id × Ty) → Step → Expr → Option Expr}
    (hEv : ∀ Γ s e e', ev Γ s e = some e' → ∀ Fs, RefinesH O P (CtxH O P Γ) Fs e e')
    (Γ : List (Id × Ty)) (Fs : List Fact) (steps : List Step) (e e' : Expr)
    (h : stepsBodyXC cs ss gt ev fns fe tot Γ Fs steps e = some e') : RefinesH O P (CtxH O P Γ) Fs e e' := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · exact stepsApplyXC_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs steps e e' h
  · split at h
    · cases h
    · refine refinesH_trans hO (fun fuel env r _ hH h => ?_) (stepsOpenXC_refines hO hTW hR hP hfe hfe' ht hG hEv Γ Fs steps e _ e' h)
      subst hP
      exact openLetsAt_refines (P := .Program fns cs ss is eqm ft) hO hTW hG ht Γ [] e fuel env r (by simp) hH h

end

end Inox.Joined
