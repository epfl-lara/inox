/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.Complete
public import Inox.Truth
public import Inox.QEquiv
public import Inox.TypeSubst
public import Inox.Alpha
public import Inox.Simplified
public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The calls of propositions, as their bodies

A constraint of the input may call a function whose body is a proposition, such as the quantifier that a
function is commutative, at type arguments. `inlineCalls` puts the body in the
place of such a call, at the type arguments and at the variables that are its arguments, wherever the call
is an operand of connectives of propositions. The body holds or fails as the call does
(`inlineCalls_truth`): it matches the body of the function, in the environment of the call, up to the names
of the variables (`pair_expr`), and questions that match have the same answers.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Equivalent Inox.QEquiv

/-- `e` with the names that `σ` gives its free variables, `n` deep. A binder keeps the name of its
variables, which a name of `σ` must not be:
`bodyAt` checks what it gives. -/
def renVars : Nat → (Id → Id) → Expr → Expr
  | 0, _, e => e
  | n + 1, σ, e =>
    let r := renVars n σ
    let under (ps : List Param) : Id → Id :=
      fun z => if ps.any (fun | .Param x _ => x == z) then z else σ z
    match e with
    | .Variable x => .Variable (σ x)
    | .Let x a b => .Let x (r a) (renVars n (fun z => if z = x then z else σ z) b)
    | .Forall ps b => .Forall ps (renVars n (under ps) b)
    | .Lambda ps b => .Lambda ps (renVars n (under ps) b)
    | .Application f es => .Application (r f) (es.map r)
    | .FunctionInvocation f tps es => .FunctionInvocation f tps (es.map r)
    | .UninterpretedCall f tps es => .UninterpretedCall f tps (es.map r)
    | .ADT c tps es => .ADT c tps (es.map r)
    | .IsConstructor a c => .IsConstructor (r a) c
    | .ADTSelector a f => .ADTSelector (r a) f
    | .TupleSelect a i => .TupleSelect (r a) i
    | .FiniteSet es T => .FiniteSet (es.map r) T
    | .IfExpr a b c => .IfExpr (r a) (r b) (r c)
    | .PropIf a b c => .PropIf (r a) (r b) (r c)
    | .MapUpdated a b c => .MapUpdated (r a) (r b) (r c)
    | .Not a => .Not (r a)
    | .UMinus a => .UMinus (r a)
    | .PropNot a => .PropNot (r a)
    | .Assume a b => .Assume (r a) (r b)
    | .Implies a b => .Implies (r a) (r b)
    | .Plus a b => .Plus (r a) (r b)
    | .Minus a b => .Minus (r a) (r b)
    | .Times a b => .Times (r a) (r b)
    | .Division a b => .Division (r a) (r b)
    | .Remainder a b => .Remainder (r a) (r b)
    | .Modulo a b => .Modulo (r a) (r b)
    | .LessThan a b => .LessThan (r a) (r b)
    | .GreaterThan a b => .GreaterThan (r a) (r b)
    | .LessEquals a b => .LessEquals (r a) (r b)
    | .GreaterEquals a b => .GreaterEquals (r a) (r b)
    | .Equals a b => .Equals (r a) (r b)
    | .SetAdd a b => .SetAdd (r a) (r b)
    | .ElementOfSet a b => .ElementOfSet (r a) (r b)
    | .SubsetOf a b => .SubsetOf (r a) (r b)
    | .SetIntersection a b => .SetIntersection (r a) (r b)
    | .SetUnion a b => .SetUnion (r a) (r b)
    | .SetDifference a b => .SetDifference (r a) (r b)
    | .MapApply a b => .MapApply (r a) (r b)
    | .PropImplies a b => .PropImplies (r a) (r b)
    | .PropAssume a b => .PropAssume (r a) (r b)
    | .PropEquals a b => .PropEquals (r a) (r b)
    | .ExtEquals a b => .ExtEquals (r a) (r b)
    | .ExtElementOfSet a b => .ExtElementOfSet (r a) (r b)
    | .ExtSubsetOf a b => .ExtSubsetOf (r a) (r b)
    | .And es => .And (es.map r)
    | .Or es => .Or (es.map r)
    | .Tuple es => .Tuple (es.map r)
    | .PropAnd es => .PropAnd (es.map r)
    | .PropOr es => .PropOr (es.map r)
    | .StringConcat a b => .StringConcat (r a) (r b)
    | .SubString a b c => .SubString (r a) (r b) (r c)
    | .StringLength a => .StringLength (r a)
    | .BVNot a => .BVNot (r a)
    | .BVAnd a b => .BVAnd (r a) (r b)
    | .BVOr a b => .BVOr (r a) (r b)
    | .BVXor a b => .BVXor (r a) (r b)
    | .BVShiftLeft a b => .BVShiftLeft (r a) (r b)
    | .BVAShiftRight a b => .BVAShiftRight (r a) (r b)
    | .BVLShiftRight a b => .BVLShiftRight (r a) (r b)
    | .BVNarrowingCast a b => .BVNarrowingCast (r a) b
    | .BVWideningCast a b => .BVWideningCast (r a) b
    | .BVUnsignedToSigned a => .BVUnsignedToSigned (r a)
    | .BVSignedToUnsigned a => .BVSignedToUnsigned (r a)
    | .BVToInt a => .BVToInt (r a)
    | .IntToBV a b c => .IntToBV a b (r c)
    | .FPEquals a b => .FPEquals (r a) (r b)
    | .FPAdd a b c => .FPAdd (r a) (r b) (r c)
    | .FPSub a b c => .FPSub (r a) (r b) (r c)
    | .FPUMinus a => .FPUMinus (r a)
    | .FPFMA a b c d => .FPFMA (r a) (r b) (r c) (r d)
    | .FPMul a b c => .FPMul (r a) (r b) (r c)
    | .FPDiv a b c => .FPDiv (r a) (r b) (r c)
    | .FPAbs a => .FPAbs (r a)
    | .FPMax a b => .FPMax (r a) (r b)
    | .FPMin a b => .FPMin (r a) (r b)
    | .FPRound a b => .FPRound (r a) (r b)
    | .Sqrt a b => .Sqrt (r a) (r b)
    | .FPCast a b c d => .FPCast a b (r c) (r d)
    | .FPFromBinary a b c => .FPFromBinary a b (r c)
    | .FPToBV a b c d => .FPToBV a b (r c) (r d)
    | .FPToReal a => .FPToReal (r a)
    | .FPLessThan a b => .FPLessThan (r a) (r b)
    | .FPGreaterThan a b => .FPGreaterThan (r a) (r b)
    | .FPLessEquals a b => .FPLessEquals (r a) (r b)
    | .FPGreaterEquals a b => .FPGreaterEquals (r a) (r b)
    | .FPIsZero a => .FPIsZero (r a)
    | .FPIsInfinite a => .FPIsInfinite (r a)
    | .FPIsNaN a => .FPIsNaN (r a)
    | .FPIsNegative a => .FPIsNegative (r a)
    | .FPIsPositive a => .FPIsPositive (r a)
    | .FPIsNormal a => .FPIsNormal (r a)
    | .FPIsSubnormal a => .FPIsSubnormal (r a)
    | .FiniteBag es b => .FiniteBag (es.map fun | .ExprPair a b => .ExprPair (r a) (r b)) b
    | .BagAdd a b => .BagAdd (r a) (r b)
    | .MultiplicityInBag a b => .MultiplicityInBag (r a) (r b)
    | .BagIntersection a b => .BagIntersection (r a) (r b)
    | .BagUnion a b => .BagUnion (r a) (r b)
    | .BagDifference a b => .BagDifference (r a) (r b)
    | .FiniteMap es b c d => .FiniteMap (es.map fun | .ExprPair a b => .ExprPair (r a) (r b)) (r b) c d
    | .MapMerge a b c => .MapMerge (r a) (r b) (r c)
    | e => e

/-- The body `body` of a function with the type parameters `tparams` and the parameters `xs`, at the type
arguments `tps`, which mention no variables, and at the variables `ys`, for which `renVars` puts names that
the match with `body` reads back. -/
def bodyAt (tparams : List Id) (tps : List Ty) (xs ys : List Id) (body : Expr) : Option Expr :=
  let body' := Inox.TypeSubst.esubst (fun a => (tparams.zip tps).lookup a) body
  if tps.all fun T => match Inox.Alpha.pairT 1000 [] T T with | some [] => true | _ => false then
    (some (renVars 1000 (fun x => ((xs.zip ys).lookup x).getD x) body')).filter fun q => match Inox.Alpha.pairE 1000 [] body' q with
        | some prs => prs.all fun | .IdPair x y => (xs.zip ys).lookup x == some y
        | none => false
  else none

/-- The variables that the expressions are, if they are variables. -/
def varIds : List Expr → Option (List Id)
  | [] => some []
  | .Variable y :: es => (varIds es).map (y :: ·)
  | _ => none

/-- What a call of the function `f` at type arguments is, where its body is a proposition: its body, at the
type arguments and at the arguments. -/
def callBody (funs : List FunDef) (f : Id) (tps : List Ty) (es : List Expr) : Option Expr :=
  if tps.isEmpty then none else
  match lookup_fun funs f, varIds es with
  | .Ok (.FunDef _ tparams ps _ _ body), some ys =>
    if Inox.FMono.propForm body then bodyAt tparams tps ps ys body else none
  | _, _ => none

mutual
/-- `e` with the bodies of the calls of `callBody` in their places, at the operands of its connectives. -/
def inlineCalls (funs : List FunDef) : Expr → Expr
  | .FunctionInvocation f tps es => (callBody funs f tps es).getD (.FunctionInvocation f tps es)
  | .PropNot e => .PropNot (inlineCalls funs e)
  | .PropImplies a b => .PropImplies (inlineCalls funs a) (inlineCalls funs b)
  | .PropAnd es => .PropAnd (inlineCallsL funs es)
  | .PropOr es => .PropOr (inlineCallsL funs es)
  | e => e
/-- `inlineCalls` of each expression. -/
def inlineCallsL (funs : List FunDef) : List Expr → List Expr
  | [] => []
  | e :: es => inlineCalls funs e :: inlineCallsL funs es
end

section
variable {O : Oracle} {P : Program}

/-- Expressions that match in environments that give equivalent values to the variables that the match
pairs hold or fail alike. -/
theorem ftruth_match (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF P) {e1 e2 : Env} {p q : Expr}
    (h : EnvM (fun ta tb rho => pair_expr ta tb rho p q) e1 e2) {n : Int} {r : Bool}
    (hp : ftruth noGraph O P n e1 p = .Ok r) : ∃ m, ftruth noGraph O P m e2 q = .Ok r := by
  cases r with
  | true =>
    have hd := hTW.true_detC (.holds P e1 p) (by simp [Question.IsExt]) (Inox.Truth.ftruth_holds hO hTW hp).2
    exact Inox.Complete.ftruth_of_detC_holds hO hR hTW
      (Oracle.DetC.inv hTW.rhs_sq hd (.inr (.step (.holds h))))
  | false =>
    have hd := hTW.true_detC (.fails P e1 p) (by simp [Question.IsExt]) (Inox.Truth.ftruth_fails hO hTW hp).2
    exact Inox.Complete.ftruth_of_detC_fails hO hR hTW
      (Oracle.DetC.inv hTW.rhs_sq hd (.inr (.step (.fails h))))

theorem lookup_eq_of {bs vars : List Binding} {x y : Id} {w : Value}
    (hx : lookup_var bs x = .Ok w) (hy : lookup_var vars y = .Ok w) :
    equiv_lookup x bs y vars = true := by
  rw [lookup_eq, hx, hy]
  simp [lk, eqv_refl]

/-- The parameters of a call at the variables `es` have the values of these variables. -/
theorem varIds_bind {A : Asm} {G : Graph} {n : Int} {env : Env} :
    ∀ {es : List Expr} {xs ys : List Id} {vs : List Value} {bs : List Binding},
      varIds es = some ys → feval_listA A G O P n env es = .Ok vs → bind_all xs vs = .Ok bs →
      ∀ x y, (xs.zip ys).lookup x = some y →
        ∃ w, lookup_var bs x = .Ok w ∧ lookup_var (env_vars env) y = .Ok w
  | [], xs, ys, vs, bs, hy, hv, hb, x, y, hl => by
    simp only [varIds, Option.some.injEq] at hy; subst hy; simp at hl
  | e :: es, xs, ys, vs, bs, hy, hv, hb, x, y, hl => by
    cases e <;> simp only [varIds, reduceCtorEq] at hy
    case Variable y0 =>
    obtain ⟨ys', hy', rfl⟩ := Option.map_eq_some_iff.mp hy
    cases xs with
    | nil => simp at hl
    | cons x0 xs =>
      rw [feval_listA, fevalA] at hv
      split at hv
      · next v hv0 =>
        split at hv
        · next vs' hvs =>
          cases hv
          rw [bind_all] at hb
          split at hb
          · next bs' hbs =>
            cases hb
            simp only [List.zip_cons_cons, List.lookup_cons] at hl
            rw [lookup_var]
            by_cases hx : x = x0
            · subst hx
              simp only [BEq.rfl, Option.some.injEq] at hl
              subst hl
              exact ⟨v, by simp, hv0⟩
            · rw [show (x == x0) = false by simpa using hx] at hl
              simp only [hx, ↓reduceDIte]
              exact varIds_bind hy' hvs hbs x y hl
          · cases hb
          · cases hb
        all_goals cases hv
      all_goals cases hv

/-- The body of a function in the environment of a call holds or fails as what `bodyAt` gives for it does in
the environment around the call, where the parameters have the values of the variables. -/
theorem bodyAt_truth (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF P) {tparams : List Id}
    {tps : List Ty} {xs ys : List Id} {body q : Expr} (h : bodyAt tparams tps xs ys body = some q)
    {bs vars : List Binding} (hv : ∀ x y, (xs.zip ys).lookup x = some y →
      ∃ w, lookup_var bs x = .Ok w ∧ lookup_var vars y = .Ok w) {n : Int} {r : Bool}
    (ht : ftruth noGraph O P n (.Env (bind_types tparams tps []) bs) body = .Ok r) :
    ∃ m, ftruth noGraph O P m (.Env [] vars) q = .Ok r := by
  unfold bodyAt at h
  dsimp only at h
  split at h
  · next hc =>
    have hc' : ∀ U ∈ tps, pair_type [] [] [] U U = some [] := fun U hU => by
      have := List.all_eq_true.mp hc U hU
      split at this
      · next hp => exact (Inox.Alpha.pair_ok 1000).2 _ _ _ _ hp
      · cases this
    have hE := Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tparams tps hc'
    have hS := Inox.TypeSubst.tsub_of_erc hE
    rw [show Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []) =
      fun a => (tparams.zip tps).lookup a from
        funext (Inox.TypeSubst.bindS_bind_types_lookup tparams tps)] at hS
    obtain ⟨xs', hx, dx⟩ := Equivalent.refl_expr (Equivalent.TEq.self (bind_types tparams tps []))
      Equivalent.Diag.nil body
    have h1 : EnvM (fun ta tb rho => pair_expr ta tb rho body
        (Inox.TypeSubst.esubst (fun a => (tparams.zip tps).lookup a) body))
        (.Env (bind_types tparams tps []) bs) (.Env [] bs) := by
      refine ⟨_, _, _, _, [], rfl, rfl, xs', (Inox.TypeSubst.pair_esubst hS [] body).trans hx, ?_⟩
      intro x y qs hq hm
      rw [pair_var] at hq
      cases hq
      obtain rfl := dx x y (hm _ (List.mem_singleton.mpr rfl))
      exact Equivalent.lookup_refl _ _ fun v _ => Equivalent.eqv_refl v
    obtain ⟨m1, hm1⟩ := ftruth_match hO hR hTW h1 ht
    obtain ⟨-, hq⟩ := Option.filter_eq_some_iff.mp h
    split at hq
    · next prs hprs =>
      refine ftruth_match hO hR hTW ⟨[], [], bs, vars, [], rfl, rfl, prs,
        (Inox.Alpha.pair_ok 1000).1 _ _ _ _ hprs, ?_⟩ hm1
      intro x y qs hq' hm
      rw [pair_var] at hq'
      cases hq'
      have := List.all_eq_true.mp hq _ (hm _ (List.mem_singleton.mpr rfl))
      obtain ⟨w, hw1, hw2⟩ := hv x y (by simpa using this)
      exact lookup_eq_of hw1 hw2
    · cases hq
  · cases h

/-- A call holds or fails as the body that `callBody` gives for it, in the environment of the input. -/
theorem callBody_truth (hO : O.Sound) (hR : O.Respects) {funs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    (hTW : O.TypingWF (.Program funs cs ss is fe ft)) {f : Id} {tps : List Ty} {es : List Expr} {q : Expr}
    (h : callBody funs f tps es = some q) {n : Int} {bs : List Binding} {r : Bool}
    (ht : ftruth noGraph O (.Program funs cs ss is fe ft) n (.Env [] bs) (.FunctionInvocation f tps es) = .Ok r) :
    ∃ m, ftruth noGraph O (.Program funs cs ss is fe ft) m (.Env [] bs) q = .Ok r := by
  unfold callBody at h
  split at h
  · cases h
  split at h
  · next f0 tparams ps U fl body ys hf hy =>
    split at h
    · next hb =>
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl, fevalA] at ht
      cases hvs : feval_listA (asmC noGraph O (.Program funs cs ss is fe ft)) noGraph O
        (.Program funs cs ss is fe ft) n (.Env [] bs) es with
      | Ok vs =>
        simp only [hvs] at ht
        rw [fcallA] at ht
        by_cases hn : n ≤ 0
        · simp [hn, Inox.FMono.leafT] at ht
        simp only [hn, ↓reduceDIte, hf] at ht
        cases hbs : bind_all ps vs with
        | Ok bs' =>
          simp only [hbs, Inox.FMono.feval_propForm hb, Inox.FMono.leafT, ↓reduceIte, hb,
            env_types] at ht
          rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at ht
          exact bodyAt_truth hO hR hTW h (varIds_bind hy hvs hbs) ht
        | Stuck => simp [hbs, Inox.FMono.leafT] at ht
        | OutOfFuel => simp [hbs, Inox.FMono.leafT] at ht
      | Stuck => simp [hvs, Inox.FMono.leafT] at ht
      | OutOfFuel => simp [hvs, Inox.FMono.leafT] at ht
    · cases h
  · cases h

section
variable {funs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {fe : FunctionEquality} {ft : FunctionTypes}

theorem truth_more (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {e : Expr} {r : Bool}
    (h : ftruth noGraph O P n env e = .Ok r) : ftruth noGraph O P m env e = .Ok r :=
  (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) hnm e env).ok h

mutual
/-- An expression holds or fails as it does with the bodies of the calls of propositions in their places. -/
theorem inlineCalls_truth (hO : O.Sound) (hR : O.Respects)
    (hTW : O.TypingWF (.Program funs cs ss is fe ft)) {bs : List Binding} : ∀ (e : Expr) {n : Int} {r : Bool},
      ftruth noGraph O (.Program funs cs ss is fe ft) n (.Env [] bs) e = .Ok r →
      ∃ m, ftruth noGraph O (.Program funs cs ss is fe ft) m (.Env [] bs) (inlineCalls funs e) = .Ok r := by
  intro e n r ht
  unfold inlineCalls
  split
  · next f tps es =>
    cases h : callBody funs f tps es with
    | none => exact ⟨n, ht⟩
    | some q => exact callBody_truth hO hR hTW h ht
  · next e =>
    rw [ftruthA] at ht
    split at ht
    · next b hb =>
      cases ht
      obtain ⟨m, hm⟩ := inlineCalls_truth hO hR hTW e hb
      exact ⟨m, by rw [ftruthA, hm]⟩
    all_goals cases ht
  · next a b =>
    rw [ftruthA] at ht
    split at ht
    · next c hc =>
      obtain ⟨m, hm⟩ := inlineCalls_truth hO hR hTW a hc
      by_cases hct : c = true
      · subst hct
        simp only [↓reduceDIte] at ht
        obtain ⟨m', hm'⟩ := inlineCalls_truth hO hR hTW b ht
        refine ⟨((m.toNat + m'.toNat : Nat) : Int), ?_⟩
        rw [ftruthA, truth_more hO (by omega) hm]
        simp only [↓reduceDIte]
        exact truth_more hO (by omega) hm'
      · simp only [hct, Bool.false_eq_true, ↓reduceDIte] at ht
        cases ht
        exact ⟨m, by rw [ftruthA, hm]; simp [hct]⟩
    all_goals cases ht
  · next es =>
    rw [ftruthA] at ht
    obtain ⟨m, hm⟩ := inlineCallsL_all hO hR hTW es ht
    exact ⟨m, by rw [ftruthA]; exact hm⟩
  · next es =>
    rw [ftruthA] at ht
    obtain ⟨m, hm⟩ := inlineCallsL_any hO hR hTW es ht
    exact ⟨m, by rw [ftruthA]; exact hm⟩
  · exact ⟨n, ht⟩

theorem inlineCallsL_all (hO : O.Sound) (hR : O.Respects)
    (hTW : O.TypingWF (.Program funs cs ss is fe ft)) {bs : List Binding} : ∀ (es : List Expr) {n : Int}
      {r : Bool}, ftruth_allA (asmC noGraph O (.Program funs cs ss is fe ft)) noGraph O
        (.Program funs cs ss is fe ft) n (.Env [] bs) es = .Ok r →
      ∃ m, ftruth_allA (asmC noGraph O (.Program funs cs ss is fe ft)) noGraph O
        (.Program funs cs ss is fe ft) m (.Env [] bs) (inlineCallsL funs es) = .Ok r := by
  intro es n r ht
  unfold inlineCallsL
  split
  · exact ⟨n, ht⟩
  · next e es =>
    rw [ftruth_allA] at ht
    split at ht
    · next c hc =>
      obtain ⟨m, hm⟩ := inlineCalls_truth hO hR hTW e hc
      by_cases hct : c = true
      · subst hct
        simp only [↓reduceDIte] at ht
        obtain ⟨m', hm'⟩ := inlineCallsL_all hO hR hTW es ht
        refine ⟨((m.toNat + m'.toNat : Nat) : Int), ?_⟩
        rw [ftruth_allA, truth_more hO (by omega) hm]
        simp only [↓reduceDIte]
        have := truth_more hO (n := m') (m := ((m.toNat + m'.toNat : Nat) : Int)) (by omega)
          (e := .PropAnd (inlineCallsL funs es)) (by rw [ftruthA]; exact hm')
        rwa [ftruthA] at this
      · simp only [hct, Bool.false_eq_true, ↓reduceDIte] at ht
        cases ht
        exact ⟨m, by rw [ftruth_allA, hm]; simp [hct]⟩
    all_goals cases ht

theorem inlineCallsL_any (hO : O.Sound) (hR : O.Respects)
    (hTW : O.TypingWF (.Program funs cs ss is fe ft)) {bs : List Binding} : ∀ (es : List Expr) {n : Int}
      {r : Bool}, ftruth_anyA (asmC noGraph O (.Program funs cs ss is fe ft)) noGraph O
        (.Program funs cs ss is fe ft) n (.Env [] bs) es = .Ok r →
      ∃ m, ftruth_anyA (asmC noGraph O (.Program funs cs ss is fe ft)) noGraph O
        (.Program funs cs ss is fe ft) m (.Env [] bs) (inlineCallsL funs es) = .Ok r := by
  intro es n r ht
  unfold inlineCallsL
  split
  · exact ⟨n, ht⟩
  · next e es =>
    rw [ftruth_anyA] at ht
    split at ht
    · next c hc =>
      obtain ⟨m, hm⟩ := inlineCalls_truth hO hR hTW e hc
      by_cases hct : c = true
      · simp only [hct, ↓reduceDIte] at ht
        cases ht
        exact ⟨m, by rw [ftruth_anyA, hm]; simp [hct]⟩
      · simp only [hct, Bool.false_eq_true, ↓reduceDIte] at ht
        obtain ⟨m', hm'⟩ := inlineCallsL_any hO hR hTW es ht
        refine ⟨((m.toNat + m'.toNat : Nat) : Int), ?_⟩
        rw [ftruth_anyA, truth_more hO (by omega) hm]
        simp only [hct, Bool.false_eq_true, ↓reduceDIte]
        have := truth_more hO (n := m') (m := ((m.toNat + m'.toNat : Nat) : Int)) (by omega)
          (e := .PropOr (inlineCallsL funs es)) (by rw [ftruthA]; exact hm')
        rwa [ftruthA] at this
    all_goals cases ht
end

end

end

end Inox.Joined
