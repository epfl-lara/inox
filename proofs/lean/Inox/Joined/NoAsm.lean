/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
public import Inox.Joined.BoolRes
public import Lean.Elab.Tactic
import all Inox.Semantics

@[expose] public section

/-!
# Expressions and values without assumptions of propositions

Evaluation reads answers only at `PropAssume`, where guarded evaluation asks whether the assumed
proposition holds. `noAsm S e` says that `e` has no `PropAssume` that its evaluation may come to,
given that the functions and interpretations of the names of `S` have none: no `PropAssume` outside
of propositions, which evaluation captures without evaluating them, the bodies of its lambdas
included, and calls only to names of `S`. `noAsmV S v` says the same of the bodies of the closures
that `v` holds, outside of propositions. `SafeIn S P` says that the bodies of the functions and of
the interpretations of `P` of names of `S` are of `noAsm S`, and `safeFns P` is the greatest such
`S`, computed (`safeIn_safeFns`). Evaluation in such a program, of such an expression, in an
environment of such values, reads no answers and gives such values.

The functions of the program may have assumptions: only those that the closures may call can't.
-/

namespace Inox.Semantics

/-- Sets of safe names: of functions, of interpretations, each with the number of its type arguments, and of
constructors, which are apart. -/
structure Safe where
  fn : Id → Bool
  it : Id × Nat → Bool
  ct : Id → Bool

/-- `S'` has the names of `S`. -/
structure Safe.Le (S S' : Safe) : Prop where
  fn : ∀ x, S.fn x = true → S'.fn x = true
  it : ∀ x, S.it x = true → S'.it x = true
  ct : ∀ x, S.ct x = true → S'.ct x = true

mutual
/-- `e` has no `PropAssume` that its evaluation may come to. -/
def noAsm (S : Safe) : Expr → Bool
  | .Assume x0 x1 => noAsm S x0 && noAsm S x1
  | .Variable _ => true
  | .Let _ x1 x2 => noAsm S x1 && noAsm S x2
  | .Application x0 x1 => noAsm S x0 && noAsmL S x1
  | .Lambda _ x1 => noAsm S x1
  | .Forall _ _ => true
  | .UninterpretedCall f tps x2 => S.it (f, tps.length) && noAsmL S x2
  | .Error => true
  | .FunctionInvocation f _ x2 => S.fn f && noAsmL S x2
  | .IfExpr x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .CharLiteral _ => true
  | .BVLiteral _ _ _ => true
  | .IntegerLiteral _ => true
  | .FractionLiteral _ _ => true
  | .FPLiteral _ _ _ => true
  | .BooleanLiteral _ => true
  | .StringLiteral _ => true
  | .UnitLiteral => true
  | .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway => true
  | .RoundTowardPositive => true
  | .RoundTowardNegative => true
  | .RoundTowardZero => true
  | .ADT c _ x2 => S.ct c && noAsmL S x2
  | .IsConstructor x0 _ => noAsm S x0
  | .ADTSelector x0 _ => noAsm S x0
  | .Equals x0 x1 => noAsm S x0 && noAsm S x1
  | .And x0 => noAsmL S x0
  | .Or x0 => noAsmL S x0
  | .Implies x0 x1 => noAsm S x0 && noAsm S x1
  | .Not x0 => noAsm S x0
  | .StringConcat x0 x1 => noAsm S x0 && noAsm S x1
  | .SubString x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .StringLength x0 => noAsm S x0
  | .Plus x0 x1 => noAsm S x0 && noAsm S x1
  | .Minus x0 x1 => noAsm S x0 && noAsm S x1
  | .UMinus x0 => noAsm S x0
  | .Times x0 x1 => noAsm S x0 && noAsm S x1
  | .Division x0 x1 => noAsm S x0 && noAsm S x1
  | .Remainder x0 x1 => noAsm S x0 && noAsm S x1
  | .Modulo x0 x1 => noAsm S x0 && noAsm S x1
  | .LessThan x0 x1 => noAsm S x0 && noAsm S x1
  | .GreaterThan x0 x1 => noAsm S x0 && noAsm S x1
  | .LessEquals x0 x1 => noAsm S x0 && noAsm S x1
  | .GreaterEquals x0 x1 => noAsm S x0 && noAsm S x1
  | .BVNot x0 => noAsm S x0
  | .BVAnd x0 x1 => noAsm S x0 && noAsm S x1
  | .BVOr x0 x1 => noAsm S x0 && noAsm S x1
  | .BVXor x0 x1 => noAsm S x0 && noAsm S x1
  | .BVShiftLeft x0 x1 => noAsm S x0 && noAsm S x1
  | .BVAShiftRight x0 x1 => noAsm S x0 && noAsm S x1
  | .BVLShiftRight x0 x1 => noAsm S x0 && noAsm S x1
  | .BVNarrowingCast x0 _ => noAsm S x0
  | .BVWideningCast x0 _ => noAsm S x0
  | .BVUnsignedToSigned x0 => noAsm S x0
  | .BVSignedToUnsigned x0 => noAsm S x0
  | .BVToInt x0 => noAsm S x0
  | .IntToBV _ _ x2 => noAsm S x2
  | .FPEquals x0 x1 => noAsm S x0 && noAsm S x1
  | .FPAdd x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .FPSub x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .FPUMinus x0 => noAsm S x0
  | .FPFMA x0 x1 x2 x3 => noAsm S x0 && noAsm S x1 && noAsm S x2 && noAsm S x3
  | .FPMul x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .FPDiv x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .FPAbs x0 => noAsm S x0
  | .FPMax x0 x1 => noAsm S x0 && noAsm S x1
  | .FPMin x0 x1 => noAsm S x0 && noAsm S x1
  | .FPRound x0 x1 => noAsm S x0 && noAsm S x1
  | .Sqrt x0 x1 => noAsm S x0 && noAsm S x1
  | .FPCast _ _ x2 x3 => noAsm S x2 && noAsm S x3
  | .FPFromBinary _ _ x2 => noAsm S x2
  | .FPToBV _ _ x2 x3 => noAsm S x2 && noAsm S x3
  | .FPToReal x0 => noAsm S x0
  | .FPLessThan x0 x1 => noAsm S x0 && noAsm S x1
  | .FPGreaterThan x0 x1 => noAsm S x0 && noAsm S x1
  | .FPLessEquals x0 x1 => noAsm S x0 && noAsm S x1
  | .FPGreaterEquals x0 x1 => noAsm S x0 && noAsm S x1
  | .FPIsZero x0 => noAsm S x0
  | .FPIsInfinite x0 => noAsm S x0
  | .FPIsNaN x0 => noAsm S x0
  | .FPIsNegative x0 => noAsm S x0
  | .FPIsPositive x0 => noAsm S x0
  | .FPIsNormal x0 => noAsm S x0
  | .FPIsSubnormal x0 => noAsm S x0
  | .Tuple x0 => noAsmL S x0
  | .TupleSelect x0 _ => noAsm S x0
  | .FiniteSet x0 _ => noAsmL S x0
  | .SetAdd x0 x1 => noAsm S x0 && noAsm S x1
  | .ElementOfSet x0 x1 => noAsm S x0 && noAsm S x1
  | .SubsetOf x0 x1 => noAsm S x0 && noAsm S x1
  | .SetIntersection x0 x1 => noAsm S x0 && noAsm S x1
  | .SetUnion x0 x1 => noAsm S x0 && noAsm S x1
  | .SetDifference x0 x1 => noAsm S x0 && noAsm S x1
  | .FiniteBag x0 _ => noAsmE S x0
  | .BagAdd x0 x1 => noAsm S x0 && noAsm S x1
  | .MultiplicityInBag x0 x1 => noAsm S x0 && noAsm S x1
  | .BagIntersection x0 x1 => noAsm S x0 && noAsm S x1
  | .BagUnion x0 x1 => noAsm S x0 && noAsm S x1
  | .BagDifference x0 x1 => noAsm S x0 && noAsm S x1
  | .FiniteMap x0 x1 _ _ => noAsmE S x0 && noAsm S x1
  | .MapApply x0 x1 => noAsm S x0 && noAsm S x1
  | .MapUpdated x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .MapMerge x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .PropAnd _ => true
  | .PropOr _ => true
  | .PropImplies _ _ => true
  | .PropNot _ => true
  | .PropEquals _ _ => true
  | .PropIf _ _ _ => true
  | .PropAssume _ _ => false
  | .ExtEquals _ _ => true
  | .ExtElementOfSet _ _ => true
  | .ExtSubsetOf _ _ => true

/-- `noAsm S` of each expression. -/
def noAsmL (S : Safe) : List Expr → Bool
  | [] => true
  | e :: es => noAsm S e && noAsmL S es

/-- `noAsm S` of each key and value. -/
def noAsmE (S : Safe) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => noAsm S a && noAsm S b && noAsmE S es
end

mutual
/-- The closures that `v` holds outside of propositions have bodies of `noAsm S`, and bind the
variables that their bodies capture (`noAsmFree S`: the first binding of each variable free in the
body other than the parameters) to values of `noAsmV S`, or
have bodies that are literals or errors (`inert_expr`), which read nothing: the semantics admits
these whatever they capture. Only the captured variables count, so that equivalent closures are
alike. -/
def noAsmV (S : Safe) : Value → Bool
  | .TupleV xs => noAsmVs S xs
  | .ClosureV ps b (.Env _ bs) => inert_expr b || (noAsm S b && noAsmFree S b (param_ids ps) bs)
  | .SetV _ xs => noAsmVs S xs
  | .BagV _ xs => noAsmBag S xs
  | .MapV _ _ xs d => noAsmMap S xs && noAsmV S d
  | .ADTV _ _ xs => noAsmVs S xs
  | _ => true

/-- `noAsmV S` of each value. -/
def noAsmVs (S : Safe) : List Value → Bool
  | [] => true
  | v :: vs => noAsmV S v && noAsmVs S vs

/-- `noAsmV S` of the values of the bindings. -/
def noAsmBs (S : Safe) : List Binding → Bool
  | [] => true
  | .Binding _ v :: bs => noAsmV S v && noAsmBs S bs

/-- `noAsmV S` of the values of the bindings that `trim_vars e seen` keeps: of the variables free in
`e`, the first binding of each that isn't of `seen`. -/
def noAsmFree (S : Safe) (e : Expr) (seen : List Id) : List Binding → Bool
  | [] => true
  | .Binding y v :: bs =>
    (if occurs_free y e = true ∧ ¬mem_id y seen = true then noAsmV S v else true) &&
      noAsmFree S e (y :: seen) bs

/-- `noAsmV S` of the elements of the entries. -/
def noAsmBag (S : Safe) : List BagEntry → Bool
  | [] => true
  | .BagEntry v _ :: xs => noAsmV S v && noAsmBag S xs

/-- `noAsmV S` of the keys and values of the entries. -/
def noAsmMap (S : Safe) : List MapEntry → Bool
  | [] => true
  | .MapEntry k v :: xs => noAsmV S k && noAsmV S v && noAsmMap S xs
end

/-- The values of the variables of the environment are of `noAsmV S`. -/
def noAsmEnv (S : Safe) : Env → Bool
  | .Env _ bs => noAsmBs S bs

/-- The invariant of the sort `s`, if any, is a function of `S` whose results are Booleans
(`Inox.Joined.boolInv`), so that constructing a value asks for no assumption. -/
def invOk (S : Safe) (fs : List FunDef) (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ _ (some i) _) => S.fn i && Inox.Joined.boolInv fs i
  | _ => true

/-- The bodies of the functions and of the interpretations of `P` of names of `S` are of `noAsm S`,
and the invariants of the sorts of the constructors of names of `S` are functions of `S`. The
function and the constructor of a name are the ones that evaluation finds. -/
def safeOk (S : Safe) : Program → Bool
  | .Program fs cs ss is _ _ =>
    fs.all (fun | .FunDef f _ _ _ _ _ => !S.fn f || match lookup_fun fs f with
      | .Ok (.FunDef _ _ _ _ _ b) => noAsm S b
      | _ => true) &&
      is.all (fun | .Interpretation f tps _ _ _ b => !S.it (f, tps.length) || noAsm S b) &&
      cs.all (fun | .Constructor c _ _ => !S.ct c || match lookup_ctor cs c with
        | .Ok (.Constructor _ s _) => invOk S fs ss s
        | _ => true)

/-- The bodies of the functions and of the interpretations of `P` of names of `S` are of `noAsm S`,
and so are the invariants of the constructors of names of `S`: evaluation in `P` of an expression of
`noAsm S` comes to no `PropAssume`. -/
abbrev SafeIn (S : Safe) (P : Program) : Prop := safeOk S P = true

/-- Lists of safe names. -/
structure SafeL where
  fn : List Id
  it : List (Id × Nat)
  ct : List Id

/-- The names of the lists. -/
def SafeL.toSafe (L : SafeL) : Safe := ⟨(L.fn.contains ·), (L.it.contains ·), (L.ct.contains ·)⟩

/-- The names of the functions, of the interpretations and of the constructors of the program. -/
def progNames : Program → SafeL
  | .Program fs cs _ is _ _ =>
    ⟨fs.map (fun | .FunDef f _ _ _ _ _ => f), is.map (fun | .Interpretation f tps _ _ _ _ => (f, tps.length)),
      cs.map (fun | .Constructor c _ _ => c)⟩

/-- The names of `L` whose functions and interpretations have bodies of `noAsm` given `L`, and
whose constructors have invariants of functions of `L`. -/
def safeStep (P : Program) (L : SafeL) : SafeL :=
  match P with
  | .Program fs cs ss is _ _ =>
    ⟨L.fn.filter fun g => match lookup_fun fs g with
        | .Ok (.FunDef _ _ _ _ _ b) => noAsm L.toSafe b
        | _ => true,
      L.it.filter fun g => is.all (fun | .Interpretation f tps _ _ _ b => (f, tps.length) != g || noAsm L.toSafe b),
      L.ct.filter fun g => match lookup_ctor cs g with
        | .Ok (.Constructor _ s _) => invOk L.toSafe fs ss s
        | _ => true⟩

/-- Removes, `k` times, the names whose bodies aren't of `noAsm` given the others. -/
def safeIter (P : Program) : Nat → SafeL → SafeL
  | 0, L => L
  | k + 1, L => safeIter P k (safeStep P L)

/-- The functions, interpretations and constructors whose evaluation comes to no `PropAssume`:
those that call only such functions, the greatest such set, computed from all names, and
checked. -/
def safeFns (P : Program) : Safe :=
  let N := progNames P
  let L := safeIter P (N.fn.length + N.it.length + N.ct.length + 1) N
  if safeOk L.toSafe P then L.toSafe else ⟨fun _ => false, fun _ => false, fun _ => false⟩

theorem safeOk_nil : ∀ P : Program, safeOk ⟨fun _ => false, fun _ => false, fun _ => false⟩ P = true
  | .Program fs cs _ is _ _ => by
    simp only [safeOk, Bool.not_false, Bool.true_or, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨fun fd _ => ?_, fun i _ => ?_⟩, fun c _ => ?_⟩
    · obtain ⟨⟩ := fd; trivial
    · obtain ⟨⟩ := i; trivial
    · obtain ⟨⟩ := c; trivial

/-- `safeFns P` is safe in `P`. -/
theorem safeIn_safeFns (P : Program) : SafeIn (safeFns P) P := by
  unfold SafeIn safeFns
  simp only
  split
  · assumption
  · exact safeOk_nil P

/-- No function, interpretation or invariant of the program has a `PropAssume` that its evaluation
may come to: the simple check, where every name is safe. -/
def noAsmProg (P : Program) : Bool := safeOk ⟨fun _ => true, fun _ => true, fun _ => true⟩ P

/-- `noAsmFree S` is `noAsmBs S` of what `trim_vars` keeps. -/
theorem noAsmFree_eq (S : Safe) (e : Expr) : ∀ (seen : List Id) (bs : List Binding),
    noAsmFree S e seen bs = noAsmBs S (trim_vars e seen bs)
  | _, [] => by simp [noAsmFree, trim_vars, noAsmBs]
  | seen, .Binding y v :: bs => by
    rw [noAsmFree, trim_vars, noAsmFree_eq S e (y :: seen) bs]
    split <;> simp [noAsmBs, *]

/-! ## More safe names keep expressions and values safe -/

section Mono
variable {S S' : Safe}

theorem noAsmL_of_mono (H : ∀ e ∈ es, noAsm S e = true → noAsm S' e = true) :
    ∀ {es' : List Expr}, es' = es → noAsmL S es' = true → noAsmL S' es' = true
  | [], _, _ => by simp [noAsmL]
  | e :: es', he, h => by
    subst he
    simp only [noAsmL, Bool.and_eq_true] at h ⊢
    exact ⟨H e (by simp) h.1, noAsmL_of_mono (es := es') (fun x hx => H x (by simp [hx])) rfl h.2⟩

theorem noAsmE_of_mono (H : ∀ a b, ExprPair.ExprPair a b ∈ es →
      (noAsm S a = true → noAsm S' a = true) ∧ (noAsm S b = true → noAsm S' b = true)) :
    ∀ {es' : List ExprPair}, es' = es → noAsmE S es' = true → noAsmE S' es' = true
  | [], _, _ => by simp [noAsmE]
  | .ExprPair a b :: es', he, h => by
    subst he
    simp only [noAsmE, Bool.and_eq_true] at h ⊢
    have H1 := H a b (by simp)
    exact ⟨⟨H1.1 h.1.1, H1.2 h.1.2⟩,
      noAsmE_of_mono (es := es') (fun x y hx => H x y (by simp [hx])) rfl h.2⟩

open Lean Elab Tactic Meta in
/-- Splits the conjunctions of the hypotheses. -/
local elab "split_hyps" : tactic => do
  for _ in [0:6] do
    withMainContext do
      for ldecl in (← getLCtx) do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if ty.isAppOfArity ``And 2 then
          let fv ← Term.exprToSyntax (mkFVar ldecl.fvarId)
          try evalTactic (← `(tactic| obtain ⟨_, _⟩ := $fv)) catch _ => pure ()

set_option hygiene false in
open Lean Elab Tactic Meta in
/-- Turns each hypothesis `noAsm S x = true` (or of a list, or of entries, or `S f = true`) into
the one of `S'`, by `ih`, the size `hs` and `hS`. -/
local elab "mono_hyps" : tactic => withMainContext do
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let some (_, lhs, _) := ty.eq? | continue
    let fv ← Term.exprToSyntax (mkFVar ldecl.fvarId)
    if lhs.isAppOfArity ``Inox.Semantics.noAsm 2 then
      try evalTactic (← `(tactic| have := ih _ (by simp at hs; omega) $fv)) catch _ => pure ()
    else if lhs.isAppOfArity ``Inox.Semantics.noAsmL 2 then
      try evalTactic (← `(tactic| have := noAsmL_of_mono (fun e he h => ih e (by
        have := List.sizeOf_lt_of_mem he; simp at hs; omega) h) rfl $fv)) catch _ => pure ()
    else if lhs.isAppOfArity ``Inox.Semantics.noAsmE 2 then
      try evalTactic (← `(tactic| have := noAsmE_of_mono (fun a b he =>
        have := List.sizeOf_lt_of_mem he
        ⟨ih a (by simp at hs this; omega), ih b (by simp at hs this; omega)⟩) rfl $fv))
      catch _ => pure ()
    else
      try evalTactic (← `(tactic| have := hS.fn _ $fv)) catch _ =>
      try evalTactic (← `(tactic| have := hS.it _ $fv)) catch _ =>
      try evalTactic (← `(tactic| have := hS.ct _ $fv)) catch _ => pure ()

theorem noAsm_mono_k (hS : S.Le S') :
    ∀ n (e : Expr), sizeOf e < n → noAsm S e = true → noAsm S' e = true
  | 0, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, e, hs, h => by
    have ih := noAsm_mono_k hS n
    cases e <;> simp only [noAsm, Bool.and_eq_true] at h ⊢ <;> split_hyps <;> mono_hyps <;>
      simp_all

/-- More safe names keep an expression safe. -/
theorem noAsm_mono (hS : S.Le S') {e : Expr} (h : noAsm S e = true) :
    noAsm S' e = true :=
  noAsm_mono_k hS _ e (Nat.lt_succ_self _) h

mutual
theorem noAsmV_mono (hS : S.Le S') :
    ∀ v : Value, noAsmV S v = true → noAsmV S' v = true
  | .TupleV xs, h => by simp only [noAsmV] at h ⊢; exact noAsmVs_mono hS xs h
  | .ClosureV ps b (.Env _ bs), h => by
    simp only [noAsmV, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.imp id fun h => ⟨noAsm_mono hS h.1, noAsmFree_mono hS b _ bs h.2⟩
  | .SetV _ xs, h => by simp only [noAsmV] at h ⊢; exact noAsmVs_mono hS xs h
  | .BagV _ xs, h => by simp only [noAsmV] at h ⊢; exact noAsmBag_mono hS xs h
  | .MapV _ _ xs d, h => by
    simp only [noAsmV, Bool.and_eq_true] at h ⊢
    exact ⟨noAsmMap_mono hS xs h.1, noAsmV_mono hS d h.2⟩
  | .ADTV _ _ xs, h => by simp only [noAsmV] at h ⊢; exact noAsmVs_mono hS xs h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .GenericV _ _, _ | .PropV _ _, _ => by
    simp [noAsmV]
theorem noAsmVs_mono (hS : S.Le S') :
    ∀ xs : List Value, noAsmVs S xs = true → noAsmVs S' xs = true
  | [], _ => by simp [noAsmVs]
  | x :: xs, h => by
    simp only [noAsmVs, Bool.and_eq_true] at h ⊢
    exact ⟨noAsmV_mono hS x h.1, noAsmVs_mono hS xs h.2⟩
theorem noAsmFree_mono (hS : S.Le S') (e : Expr) :
    ∀ (seen : List Id) (bs : List Binding), noAsmFree S e seen bs = true →
      noAsmFree S' e seen bs = true
  | _, [], _ => by simp [noAsmFree]
  | seen, .Binding y v :: bs, h => by
    simp only [noAsmFree, Bool.and_eq_true] at h ⊢
    refine ⟨?_, noAsmFree_mono hS e (y :: seen) bs h.2⟩
    split
    · next hc => exact noAsmV_mono hS v (by simpa [hc] using h.1)
    · rfl
theorem noAsmBag_mono (hS : S.Le S') :
    ∀ xs : List BagEntry, noAsmBag S xs = true → noAsmBag S' xs = true
  | [], _ => by simp [noAsmBag]
  | .BagEntry v _ :: xs, h => by
    simp only [noAsmBag, Bool.and_eq_true] at h ⊢
    exact ⟨noAsmV_mono hS v h.1, noAsmBag_mono hS xs h.2⟩
theorem noAsmMap_mono (hS : S.Le S') :
    ∀ xs : List MapEntry, noAsmMap S xs = true → noAsmMap S' xs = true
  | [], _ => by simp [noAsmMap]
  | .MapEntry k v :: xs, h => by
    simp only [noAsmMap, Bool.and_eq_true] at h ⊢
    exact ⟨⟨noAsmV_mono hS k h.1.1, noAsmV_mono hS v h.1.2⟩, noAsmMap_mono hS xs h.2⟩
end

theorem invOk_mono (hS : S.Le S') {fs : List FunDef} {ss : List ADTSort} {s : Id}
    (h : invOk S fs ss s = true) : invOk S' fs ss s = true := by
  unfold invOk at h ⊢
  split at h
  · next h' =>
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨hS.fn _ h.1, h.2⟩
  · first | rfl | (split <;> simp_all)

end Mono

open Classical in
/-- The names of every set of safe names: the greatest one (`safeIn_safeAll`, `le_safeAll`). -/
noncomputable def safeAll (P : Program) : Safe :=
  ⟨fun f => decide (∃ S, SafeIn S P ∧ S.fn f = true), fun f => decide (∃ S, SafeIn S P ∧ S.it f = true),
    fun f => decide (∃ S, SafeIn S P ∧ S.ct f = true)⟩

theorem le_safeAll {S : Safe} {P : Program} (h : SafeIn S P) : S.Le (safeAll P) where
  fn f hf := by simp only [safeAll, decide_eq_true_eq]; exact ⟨S, h, hf⟩
  it f hf := by simp only [safeAll, decide_eq_true_eq]; exact ⟨S, h, hf⟩
  ct f hf := by simp only [safeAll, decide_eq_true_eq]; exact ⟨S, h, hf⟩

/-- The union of the sets of safe names is safe. -/
theorem safeIn_safeAll : ∀ P : Program, SafeIn (safeAll P) P
  | .Program fs cs ss is eqs ft => by
    simp only [SafeIn, safeOk, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨fun fd hfd => ?_, fun i hi => ?_⟩, fun c hc => ?_⟩
    · obtain ⟨f, _, _, _, _, _⟩ := fd
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      cases hf : (safeAll (.Program fs cs ss is eqs ft)).fn f
      · exact .inl rfl
      · obtain ⟨S, hS, hSf⟩ := by simpa [safeAll] using hf
        have := (List.all_eq_true.mp (by simp only [SafeIn, safeOk, Bool.and_eq_true] at hS; exact hS.1.1)) _ hfd
        simp only [hSf, Bool.not_true, Bool.false_or] at this
        refine .inr ?_
        split at this
        · exact noAsm_mono (le_safeAll hS) this
        · rfl
    · obtain ⟨f, tps, _, _, _, b⟩ := i
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      cases hf : (safeAll (.Program fs cs ss is eqs ft)).it (f, tps.length)
      · exact .inl rfl
      · obtain ⟨S, hS, hSf⟩ := by simpa [safeAll] using hf
        have := (List.all_eq_true.mp (by simp only [SafeIn, safeOk, Bool.and_eq_true] at hS; exact hS.1.2)) _ hi
        simp only [hSf, Bool.not_true, Bool.false_or] at this
        exact .inr (noAsm_mono (le_safeAll hS) this)
    · obtain ⟨c, s, _⟩ := c
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      cases hf : (safeAll (.Program fs cs ss is eqs ft)).ct c
      · exact .inl rfl
      · obtain ⟨S, hS, hSf⟩ := by simpa [safeAll] using hf
        have := (List.all_eq_true.mp (by simp only [SafeIn, safeOk, Bool.and_eq_true] at hS; exact hS.2)) _ hc
        simp only [hSf, Bool.not_true, Bool.false_or] at this
        refine .inr ?_
        split at this
        · exact invOk_mono (le_safeAll hS) this
        · rfl

end Inox.Semantics
