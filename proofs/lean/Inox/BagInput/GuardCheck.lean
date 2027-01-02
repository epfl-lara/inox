/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.Unints
public import Inox.BagInput.LamChecks
public import Inox.Joined.GtOf
public import Inox.Joined.FreeVars
public import Inox.Joined.InstComplete
public import Inox.Joined.GuardedBodies
public import Inox.EncodesCheck
public import Inox.EncodesSubst
public import Inox.Joined.RankTy
import all Inox.Semantics

@[expose] public section

/-!
# Interpretations that check the refinements of their results

Under total functions, the typing of an interpretation asks for results in the refinement of the type
of the result also at arguments that break the refinements of the types of the parameters
(`ResultsRefined`). An interpretation whose body checks the refinement of its result, and fails where it
doesn't hold (`guardWrap`), has these. The encoded input declares another refinement of the result: the
encoded interpretation checks that one (`setGuard`), where the encoder makes it of the one of the input
(`guardCheck`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- The body after `n` bindings of variables, whose guard is `p`. -/
def setGuardIn (p : Expr) : Nat → Expr → Expr
  | 0, .Let y v (.IfExpr _ t f) => .Let y v (.IfExpr p t f)
  | n + 1, .Let x v r => .Let x v (setGuardIn p n r)
  | _, e => e

/-- The body that checks the refinement `p` of its result where the body `e` checks another one, after
the bindings of the `n` variables of the refinement. -/
def setGuard (p : Expr) (n : Nat) : Expr → Expr
  | .Let y0 a r => .Let y0 a (setGuardIn p n r)
  | e => e

theorem pure_setGuardIn {ss : List ADTSort} {p : Expr} (hp : pure_expr ss p = true) :
    ∀ (n : Nat) (e : Expr), pure_expr ss e = true → pure_expr ss (setGuardIn p n e) = true := by
  intro n
  induction n with
  | zero =>
    intro e he
    unfold setGuardIn
    split <;> simp_all [pure_expr]
  | succ n ih =>
    intro e he
    unfold setGuardIn
    split <;> simp_all [pure_expr]

theorem pure_setGuard {ss : List ADTSort} {p : Expr} (hp : pure_expr ss p = true) (n : Nat) {e : Expr}
    (he : pure_expr ss e = true) : pure_expr ss (setGuard p n e) = true := by
  unfold setGuard
  split
  · simp only [pure_expr, Bool.and_eq_true] at he ⊢
    exact ⟨he.1, pure_setGuardIn hp n _ he.2⟩
  · exact he

theorem setGuardIn_letVars (p : Expr) {e : Expr} : ∀ {xs zs : List Id}, xs.length = zs.length →
    setGuardIn p xs.length (letVars xs zs e) = letVars xs zs (setGuardIn p 0 e)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [letVars, List.length_cons, setGuardIn]
    rw [setGuardIn_letVars p h]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem setGuard_guardWrap (p' : Expr) {ps qs xs : List Id} {y y0 : Id} {b p : Expr}
    (hxs : xs.length = qs.length) :
    setGuard p' xs.length (guardWrap ps qs xs y y0 b p) = guardWrap ps qs xs y y0 b p' := by
  simp only [guardWrap, setGuard]
  rw [← List.length_reverse (as := xs), setGuardIn_letVars p' (by simp [hxs])]
  rfl

/-- The instances of the functions that `p` calls and of those that their bodies call. -/
def guardInsts (R : InputRead) (p : Expr) : List Inst :=
  (tcInstIter R.funs R.ctors R.sorts (R.funs.length * 4 + 8) [] (tcCallsE R.ctors R.sorts [] p)).map fun
    | (.DefinedFun g, tps, ts, u) => .Instance g tps ts u
    | (.UninterpretedFun f, tps, ts, u) => .Interp f tps ts u
    | (.Assumption p σ Γ, _, _, _) =>
      .Assumption p (σ.map fun q => .Param q.1 q.2) (Γ.map fun q => .Param q.1 q.2)

/-- Whether `p` is a pure predicate of the program of `R` on the variable `y` of the type `U` and the
variables `xs` of the types `ts`, with instances of defined functions only. -/
def guardTyped (R : InputRead) (y : Id) (U : Ty) (xs : List Id) (ts : List Ty) (p : Expr) : Bool :=
  pure_expr R.sorts p && (guardInsts R p).all isInstance &&
    TypeCheck.instancesOkC R.program (guardInsts R p) (guardInsts R p) &&
    optTyIs (type_of R.program (guardInsts R p) [] (.Param y (erase U) :: zip_params xs ts) p) .BooleanType

/-- Whether the interpretations of an uninterpreted function of the type `T` in the input and `T'` in the
encoded input can check the refinements of their results: both types refine the results by predicates on
the same variable `y`, on which and the parameters `xs` alone they depend, the encoder makes the refinement
`p'` of `T'` of the one `p` of `T`, without quantifiers or lambdas, the bases of the results have no
refinements or invariants, aren't bags, and both predicates type check as pure predicates with instances
of defined functions. -/
def guardCheckCore (C : Coverage) (R0 Re : InputRead) (T T' : Ty) : Bool :=
  match resTyOf T, resTyOf T', pkind C [] (erase T) with
  | .RefinementType y B p, .RefinementType y' B' p', some (.fn ks k) =>
    isArrow T && isArrow T' && y == y' && refParams T' == refParams T &&
      (refParams T).length == (paramTysOf T).length &&
      argTyOk R0.ctors R0.sorts B && argTyOk Re.ctors Re.sorts B' &&
      (match erase B with
        | .BagType _ => false
        | .TupleType us => !Inox.Bags.dropTuple C.names C.sig.sig.dropTys us
        | _ => true) &&
      (fvE p).all (fun z => z == y || (refParams T).contains z) &&
      (fvE p').all (fun z => z == y || (refParams T).contains z) &&
      !anyE isQ (fun _ => false) p && !anyE Encoded.isLam (fun _ => false) p &&
      encodesCheck C.names C.sig C.elems (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) true
        ((y, k) :: (refParams T).zip ks) p p' .bool false &&
      (encTys C.names (erase_all (paramTysOf T))).all (declared_type Re.sorts) &&
      guardTyped R0 y (erase (resTyOf T)) (refParams T) (erase_all (paramTysOf T)) p &&
      guardTyped Re y (encTy C.names (erase (resTyOf T))) (refParams T)
        (erase_all (encTys C.names (erase_all (paramTysOf T)))) p'
  | _, _, _ => false

mutual
/-- Types whose values carry no environments: no functions and no propositions, and data values only of the
sorts `F`. -/
def plainTy (F : Id → Bool) : Ty → Bool
  | .FunctionType .. | .PiType .. | .SigmaType .. | .PropType => false
  | .TupleType Ts => plainTys F Ts
  | .ADTType s tps => F s && plainTys F tps
  | .SetType T | .BagType T | .RefinementType _ T _ => plainTy F T
  | .MapType K V => plainTy F K && plainTy F V
  | _ => true

/-- `plainTy` of each type. -/
def plainTys (F : Id → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => plainTy F T && plainTys F Ts
end

/-- No field of the constructors `cs` of the sorts `A` carries an environment, but in sorts outside `A`. -/
def plainSorts (cs : List Constructor) (A : List Id) : Bool :=
  cs.all fun | .Constructor _ s fs => !A.contains s || plainTys A.contains (param_types fs)

/-- The sorts of `R` without equalities of their own, whose constructors carry no environments: all of them
where none does, else none. -/
def fnFreeOf (R : InputRead) : List Id :=
  let A := R.sorts.filterMap fun | .Sort s _ _ eq => if eq.isNone then some s else none
  if plainSorts R.ctors A then A else []

theorem fnFreeOf_sorts (R : InputRead) : plainSorts R.ctors (fnFreeOf R) = true := by
  unfold fnFreeOf
  dsimp only
  split
  · assumption
  · simp [plainSorts]

/-- The sorts of `fnFreeOf R` are declared without equalities of their own. -/
theorem fnFreeOf_noEq {R : InputRead} {s : Id} (hs : s ∈ fnFreeOf R) :
    ∃ tps cs, ADTSort.Sort s tps cs none ∈ R.sorts := by
  unfold fnFreeOf at hs
  dsimp only at hs
  split at hs
  · obtain ⟨⟨s', tps', cs', eq'⟩, hm, he⟩ := List.mem_filterMap.1 hs
    cases eq' with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte, Option.some.injEq] at he
      subst he
      exact ⟨tps', cs', hm⟩
    | some _ => simp at he
  · cases hs

/-- The equality functions of the sorts of `R` reach no interpretation: the instances of the functions that
their bodies call, and of those that these call, are all of defined functions, as `guardTyped` asks of guards.
Evaluation without guards, which starts only at these functions, then calls no interpretation. -/
def eqPlain (R : InputRead) : Bool :=
  R.sorts.all fun
    | .Sort _ _ _ none => true
    | .Sort _ _ _ (some g) => R.funs.all fun
      | .FunDef h _ _ _ _ body => h != g || (guardInsts R body).all isInstance

/-- The sorts of `A` whose constructors carry no environments but in sorts of `A`, after `n` rounds of leaving
out the others. -/
def keepPlain (cs : List Constructor) : Nat → List Id → List Id
  | 0, A => A
  | n + 1, A => keepPlain cs n (A.filter fun s =>
      cs.all fun | .Constructor _ s' fs => s' != s || plainTys A.contains (param_types fs))

/-- The sorts of `R` that `keepPlain` keeps. -/
def plainSortsOf (R : InputRead) : List Id :=
  keepPlain R.ctors (R.sorts.length + 1) (R.sorts.map fun | .Sort s _ _ _ => s)

/-- The values that the equality functions of the sorts of `R` compare hold no closures: the sorts with
equalities of their own are among sorts whose constructors carry no environments but in these sorts. -/
def eqFieldsPlain (R : InputRead) : Bool :=
  plainSorts R.ctors (plainSortsOf R) &&
    R.sorts.all fun
      | .Sort _ _ _ none => true
      | .Sort s _ _ (some _) => (plainSortsOf R).contains s

/-- The equality functions of the sorts of `R` have instances that type check without interpretations: the sorts
with equalities of their own have no type parameters, and the instances of the functions that a call of the
equality function makes, whose bodies type check (`gtOf`), have one of the equality function. As `gtOf` adds
instances of defined functions only, the table holds no interpretations, and it is one of any program of the
functions, constructors and sorts of `R` (`gtOf_ok`). -/
def eqTables (R : InputRead) : Bool :=
  R.sorts.all fun
    | .Sort _ _ _ none => true
    | .Sort _ tps _ (some f) => tps.isEmpty &&
      (findInst (gtOf R.funs R.ctors R.sorts (.FunctionInvocation f [] [])) f []).isSome

theorem eqTables_spec {R : InputRead} (h : eqTables R = true) {s : Id} {tps : List Id} {inv : Option Id} {f : Id}
    (hs : ADTSort.Sort s tps inv (some f) ∈ R.sorts) :
    tps = [] ∧ ∃ Ts B, findInst (gtOf R.funs R.ctors R.sorts (.FunctionInvocation f [] [])) f [] = some (Ts, B) := by
  have h1 := List.all_eq_true.1 h _ hs
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h1
  obtain ⟨⟨Ts, B⟩, hf⟩ := Option.isSome_iff_exists.1 h1.2
  exact ⟨h1.1, Ts, B, hf⟩

theorem eqFieldsPlain_spec {R : InputRead} (h : eqFieldsPlain R = true) :
    plainSorts R.ctors (plainSortsOf R) = true ∧ ∀ s tps inv g, ADTSort.Sort s tps inv (some g) ∈ R.sorts →
      s ∈ plainSortsOf R := by
  simp only [eqFieldsPlain, Bool.and_eq_true] at h
  refine ⟨h.1, fun s tps inv g hs => ?_⟩
  have := List.all_eq_true.1 h.2 _ hs
  simpa using this

theorem eqPlain_spec {R : InputRead} (h : eqPlain R = true) {s : Id} {tps : List Id} {inv : Option Id} {g : Id}
    (hs : ADTSort.Sort s tps inv (some g) ∈ R.sorts) {tps' : List Id} {ps : List Id} {pts : List Ty} {r : Ty}
    {body : Expr} (hf : FunDef.FunDef g tps' ps pts r body ∈ R.funs) : (guardInsts R body).all isInstance = true := by
  have h1 := List.all_eq_true.1 h _ hs
  have h2 := List.all_eq_true.1 h1 _ hf
  simpa using h2

/-- No sort of `R` has an equality of its own, so that the equality of values reads no function of the program and
is the same with the interpretations and with the guarded ones (`eqAlike_of_noEqs`, at `noEqs R.sorts`). -/
def sortsNoEq (R : InputRead) : Bool :=
  R.sorts.all fun | .Sort _ _ _ eq => eq.isNone

/-- The parameters and the base `B` of the result of the type `T` of the input hold no functions, so that the
guard is evaluated in an environment without closures. -/
def guardNoFn (R0 : InputRead) (T : Ty) : Bool :=
  match resTyOf T with
  | .RefinementType _ B _ => plainTys (fnFreeOf R0).contains (paramTysOf T) && plainTy (fnFreeOf R0).contains B &&
    eqPlain R0 && eqFieldsPlain R0 && eqTables R0 && sortsNoEq R0
  | _ => false

/-- `guardCheckCore` of the types of an uninterpreted function, whose guard is evaluated in an environment
without closures (`guardNoFn`). -/
def guardCheckAt (C : Coverage) (R0 Re : InputRead) (T T' : Ty) : Bool :=
  guardCheckCore C R0 Re T T' && guardNoFn R0 T

/-- The parameters of the type of functions `T` are of types without refinements whose values are those of
type-checked closures, as Inox types them (`totalTy`): where they are, an interpretation of `T` has results of
the type of its result at all arguments that the semantics admits, without assuming that functions are total. -/
def guardParamsOk (R0 : InputRead) (T : Ty) : Bool :=
  (paramTysOf T).all fun A => Inox.tyBeq (erase A) A && totalTy R0.ctors R0.sorts A

/-- Whether the uninterpreted function `f` without type parameters has interpretations that check the
refinements of their results: under total functions, or where its parameters are of `guardParamsOk` in the
input, `Re` declares it once, and `guardCheckAt` holds of its types in the input and in `Re`. -/
def guardCheck (C : Coverage) (R0 Re : InputRead) (f : Id) : Bool :=
  C.sig.funsAt.isEmpty && (Re.unintTys.filter (·.1 == f)).length == 1 &&
    match unintTyOf R0 f, unintTyOf Re f with
  | some T, some T' => (Re.total || guardParamsOk R0 T) && guardCheckAt C R0 Re T T'
  | _, _ => false

/-- Whether the uninterpreted function `f` with type parameters has interpretations at the type arguments
`tps` that check the refinements of their results: under total functions, `Re` declares it once, and
`guardCheckAt` holds of its types at `tps` in the input and at their encodings in `Re`. -/
def guardCheckG (C : Coverage) (R0 Re : InputRead) (f : Id) (tps : List Ty) : Bool :=
  Re.total && C.sig.funsAt.isEmpty && (Re.unintTys.filter (·.1 == f)).length == 1 &&
    match unintTyAt R0 f, unintTyAt Re f with
  | some (xs, T), some (xs', T') => xs.length == tps.length && xs'.length == tps.length &&
    guardCheckAt C R0 Re (tyAt (xs.zip tps) T) (tyAt (xs'.zip (encTys C.names tps)) T')
  | _, _ => false

/-- The body `c`, of the parameters `qs`, checks the refinement `p` of its result `y`, on the variables `xs`
that bind the parameters, after evaluating its body `b` on the parameters `ps` bound to them, to `y0`
(`guardWrap`). -/
def GuardShape (qs xs : List Id) (y : Id) (c : Expr) (ps : List Id) (y0 : Id) (b p : Expr) : Prop :=
  c = guardWrap ps qs xs y y0 b p ∧ qs.Nodup ∧ ps.length = qs.length ∧ xs.length = qs.length ∧
    (∀ x ∈ ps, x ∉ qs) ∧ (∀ x ∈ xs, x ∉ qs) ∧ y0 ∉ qs ∧ y0 ∉ xs

/-- The refinement of the result of the type `T`. -/
def resGuardOf (T : Ty) : Expr :=
  match resTyOf T with
  | .RefinementType _ _ p => p
  | _ => .BooleanLiteral true

theorem resGuardOf_eq {T : Ty} {y : Id} {B : Ty} {p : Expr} (hr : resTyOf T = .RefinementType y B p) :
    resGuardOf T = p := by
  simp only [resGuardOf, hr]

/-- The refinement of the result of the type of the function `f` of the input `R`. -/
def resGuard (R : InputRead) (f : Id) : Expr :=
  match unintTyOf R f with
  | some T => resGuardOf T
  | none => .BooleanLiteral true

theorem resGuard_eq {R : InputRead} {f : Id} {T : Ty} (hT : unintTyOf R f = some T) {y : Id} {B : Ty} {p : Expr}
    (hr : resTyOf T = .RefinementType y B p) : resGuard R f = p := by
  simp only [resGuard, hT, resGuardOf, hr]

open Classical in
/-- The body of an encoded interpretation of the parameters `qs`, of the type `T'` in the encoded input,
where the input interprets it by the body `c`, whose guard is `p`, and the encoder makes `b'` of it: where
`ok` holds and `c` checks `p` on its result (`GuardShape`), `b'` with the refinement of the result of `T'`
as its guard. -/
noncomputable def guardedBodyAt (ok : Bool) (p : Expr) (T' : Ty) (qs : List Id) (c b' : Expr) : Expr :=
  match resTyOf T' with
  | .RefinementType y _ p' =>
    if ok ∧ ∃ ps y0 b, GuardShape qs (refParams T') y c ps y0 b p then
      setGuard p' (refParams T').length b'
    else b'
  | _ => b'

theorem guardedBodyAt_cases (ok : Bool) (p : Expr) (T' : Ty) (qs : List Id) (c b' : Expr) :
    guardedBodyAt ok p T' qs c b' = b' ∨ ∃ y B' p' ps y0 b, ok = true ∧
      resTyOf T' = .RefinementType y B' p' ∧ GuardShape qs (refParams T') y c ps y0 b p ∧
      guardedBodyAt ok p T' qs c b' = setGuard p' (refParams T').length b' := by
  unfold guardedBodyAt
  split
  · next y B' p' hr =>
    split
    · next h =>
      obtain ⟨hc, ps, y0, b, hs⟩ := h
      exact .inr ⟨y, B', p', ps, y0, b, hc, hr, hs, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

theorem guardedBodyAt_of_not {ok : Bool} (h : ok = false) (p : Expr) (T' : Ty) (qs : List Id) (c b' : Expr) :
    guardedBodyAt ok p T' qs c b' = b' := by
  unfold guardedBodyAt
  split
  · simp [h]
  · rfl

theorem guardedBodyAt_of_shape {ok : Bool} (h : ok = true) {p : Expr} {T' : Ty} {y : Id} {B' : Ty} {p' : Expr}
    (hr : resTyOf T' = .RefinementType y B' p') {qs : List Id} {c : Expr} {ps : List Id} {y0 : Id} {b : Expr}
    (hs : GuardShape qs (refParams T') y c ps y0 b p) (b' : Expr) :
    guardedBodyAt ok p T' qs c b' = setGuard p' (refParams T').length b' := by
  unfold guardedBodyAt
  simp only [hr]
  split
  · rfl
  · next hn => exact absurd ⟨h, ps, y0, b, hs⟩ hn

/-- The body of the encoded interpretation of `f`, of the parameters `qs`, where the input interprets it
by the body `c` and the encoder makes `b'` of it: where `guardCheck` holds and `c` checks a refinement of
its result (`GuardShape`), `b'` with the refinement of the result of the type of `f` in the encoded input
as its guard. -/
noncomputable def guardedBody (C : Coverage) (R0 Re : InputRead) (f : Id) (qs : List Id) (c b' : Expr) : Expr :=
  match unintTyOf Re f with
  | some T' => guardedBodyAt (guardCheck C R0 Re f) (resGuard R0 f) T' qs c b'
  | none => b'

/-- The body of the encoded interpretation of `f` with type parameters at the type arguments `tps`, as
`guardedBody`, at the types of `f` at `tps`. -/
noncomputable def guardedBodyG (C : Coverage) (R0 Re : InputRead) (f : Id) (tps : List Ty) (qs : List Id)
    (c b' : Expr) : Expr :=
  match unintTyAt R0 f, unintTyAt Re f with
  | some (xs, T), some (xs', T') => guardedBodyAt (guardCheckG C R0 Re f tps) (resGuardOf (tyAt (xs.zip tps) T))
    (tyAt (xs'.zip (encTys C.names tps)) T') qs c b'
  | _, _ => b'

/-- The body of an encoded interpretation is the encoding of the body of the input, or the encoding of a
guarded body with the refinement of the encoded input as its guard. -/
theorem guardedBody_cases (C : Coverage) (R0 Re : InputRead) (f : Id) (qs : List Id) (c b' : Expr) :
    guardedBody C R0 Re f qs c b' = b' ∨ ∃ T' y B' p' ps y0 b, guardCheck C R0 Re f = true ∧
      unintTyOf Re f = some T' ∧ resTyOf T' = .RefinementType y B' p' ∧
      GuardShape qs (refParams T') y c ps y0 b (resGuard R0 f) ∧
      guardedBody C R0 Re f qs c b' = setGuard p' (refParams T').length b' := by
  unfold guardedBody
  split
  · next T' hT' =>
    rcases guardedBodyAt_cases (guardCheck C R0 Re f) (resGuard R0 f) T' qs c b' with e | ⟨y, B', p', ps, y0, b, hc, hr, hs, e⟩
    · exact .inl e
    · exact .inr ⟨T', y, B', p', ps, y0, b, hc, hT', hr, hs, e⟩
  · exact .inl rfl

theorem guardedBody_of_not {C : Coverage} {R0 Re : InputRead} {f : Id} (h : guardCheck C R0 Re f = false)
    (qs : List Id) (c b' : Expr) : guardedBody C R0 Re f qs c b' = b' := by
  unfold guardedBody
  split
  · exact guardedBodyAt_of_not h _ _ _ _ _
  · rfl

theorem guardedBody_of_shape {C : Coverage} {R0 Re : InputRead} {f : Id} (h : guardCheck C R0 Re f = true)
    {T' : Ty} (hT' : unintTyOf Re f = some T') {y : Id} {B' : Ty} {p' : Expr}
    (hr : resTyOf T' = .RefinementType y B' p') {qs : List Id} {c : Expr} {ps : List Id} {y0 : Id} {b : Expr}
    (hs : GuardShape qs (refParams T') y c ps y0 b (resGuard R0 f)) (b' : Expr) :
    guardedBody C R0 Re f qs c b' = setGuard p' (refParams T').length b' := by
  unfold guardedBody
  rw [hT']
  exact guardedBodyAt_of_shape h hr hs b'

/-- The interpretations of the input whose functions `guardCheck` accepts check the refinements of their
results (`GuardShape`). -/
def GuardsOk (C : Coverage) (R0 Re : InputRead) : Prop :=
  ∀ f, guardCheck C R0 Re f = true → ∀ T' y B' p', unintTyOf Re f = some T' →
    resTyOf T' = .RefinementType y B' p' → ∀ qs pts r c,
      lookup_interpretation R0.interps f [] = .Ok (.Interpretation f [] qs pts r c) →
      ∃ ps y0 b, GuardShape qs (refParams T') y c ps y0 b (resGuard R0 f)

theorem pkind_fn {C : Coverage} {ts : List Ty} {t : Ty} {ks : List Kind} {k : Kind}
    (h : pkind C [] (.FunctionType ts t) = some (.fn ks k)) :
    pkinds C [] ts = some ks ∧ pkind C [] t = some k := by
  simp only [pkind, pkinds, pkindIn] at h ⊢
  split at h
  · next a b ha hb => cases h; exact ⟨ha, hb⟩
  · cases h

/-- Where the guard check holds, the function has the declared type of `unintTyOf`. -/
theorem unintTyOf_of_one {R : InputRead} {f : Id} {T : Ty} (h1 : (R.unintTys.filter (·.1 == f)).length = 1)
    (hm : (f, [], T) ∈ R.unintTys) : unintTyOf R f = some T := by
  unfold unintTyOf
  have hf : (f, [], T) ∈ R.unintTys.filter (·.1 == f) := List.mem_filter.2 ⟨hm, by simp⟩
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h1
  rw [ha, List.mem_singleton] at hf
  subst hf
  have hfind : R.unintTys.find? (fun u => u.1 == f && u.2.1.isEmpty) = some (f, [], T) := by
    rw [List.find?_eq_some_iff_append]
    obtain ⟨l1, l2, e⟩ := List.append_of_mem hm
    refine ⟨by simp, l1, l2, e, fun x hx => ?_⟩
    have hx' : x ∈ R.unintTys.filter (·.1 == f) → False := fun hx' => by
      rw [ha, List.mem_singleton] at hx'
      subst hx'
      have hc : (R.unintTys.filter (·.1 == f)).length ≥ 2 := by
        rw [e, List.filter_append, List.length_append, List.filter_cons]
        have : 0 < (l1.filter (·.1 == f)).length := List.length_pos_of_mem (List.mem_filter.2 ⟨hx, by simp⟩)
        simp; omega
      omega
    by_cases e1 : x.1 = f
    · exact absurd (List.mem_filter.2 ⟨e ▸ List.mem_append_left _ hx, by simp [e1]⟩) hx'
    · simp [e1]
  rw [hfind]; rfl

theorem guardTyped_spec {R : InputRead} {y : Id} {U : Ty} {xs : List Id} {ts : List Ty} {p : Expr}
    (h : guardTyped R y U xs ts p = true) :
    pure_expr R.sorts p = true ∧ (guardInsts R p).all isInstance = true ∧
      instances_ok R.program (guardInsts R p) (guardInsts R p) = true ∧
      type_of R.program (guardInsts R p) [] (.Param y (erase U) :: zip_params xs ts) p = some .BooleanType := by
  simp only [guardTyped, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, TypeCheck.instancesOkC_eq _ _ (noAsm_of_isInstance h.1.1.2) ▸ h.1.2, optTyIs_eq h.2⟩

/-- What `guardCheckAt` says of the types of an uninterpreted function. -/
theorem guardCheckAt_spec {C : Coverage} {R0 Re : InputRead} {T T' : Ty} (h : guardCheckAt C R0 Re T T' = true) :
    ∃ y B B' p p' ks k,
      resTyOf T = .RefinementType y B p ∧ resTyOf T' = .RefinementType y B' p' ∧
      pkind C [] (erase T) = some (.fn ks k) ∧ isArrow T = true ∧ isArrow T' = true ∧
      refParams T' = refParams T ∧ (refParams T).length = (paramTysOf T).length ∧
      argTyOk R0.ctors R0.sorts B = true ∧ argTyOk Re.ctors Re.sorts B' = true ∧
      (∀ t, erase B ≠ .BagType t) ∧ (∀ us, erase B = .TupleType us → Inox.Bags.dropTuple C.names C.sig.sig.dropTys us = false) ∧
      (∀ z ∈ fvE p, z = y ∨ z ∈ refParams T) ∧ (∀ z ∈ fvE p', z = y ∨ z ∈ refParams T) ∧
      anyE isQ (fun _ => false) p = false ∧ anyE Encoded.isLam (fun _ => false) p = false ∧
      encodesCheck C.names C.sig C.elems (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) true
        ((y, k) :: (refParams T).zip ks) p p' .bool false = true ∧
      (∀ t ∈ encTys C.names (erase_all (paramTysOf T)), declared_type Re.sorts t = true) ∧
      guardTyped R0 y (erase (resTyOf T)) (refParams T) (erase_all (paramTysOf T)) p = true ∧
      guardTyped Re y (encTy C.names (erase (resTyOf T))) (refParams T)
        (erase_all (encTys C.names (erase_all (paramTysOf T)))) p' = true := by
  unfold guardCheckAt at h
  replace h := (Bool.and_eq_true_iff.1 h).1
  unfold guardCheckCore at h
  split at h
  on_goal 2 => cases h
  next y B p y' B' p' ks k hr hr' hk =>
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, and_assoc] at h
  obtain ⟨hA, hA', rfl, hxs, hl, hB, hB', hnb, hf, hf', hq, hla, he, hd, h0, h1⟩ := h
  refine ⟨y, B, B', p, p', ks, k, hr, hr', hk, hA, hA', hxs, hl, hB, hB', fun t e => ?_, fun us e => ?_,
    fun z hz => ?_, fun z hz => ?_, hq, hla, he, hd, h0, h1⟩
  · rw [e] at hnb; cases hnb
  · rw [e] at hnb; simpa using hnb
  · rcases hf z hz with e | e
    · exact .inl e
    · exact .inr e
  · rcases hf' z hz with e | e
    · exact .inl e
    · exact .inr e

/-- The fact of `guardCheckAt_spec` that the base of the result isn't a tuple that the encoder rebuilds, as the
encoder of lambda bodies asks it (`encLamBody_guardWrap`). -/
theorem guard_noTuple {C : Coverage} {B : Ty}
    (hnt : ∀ us, erase B = .TupleType us → dropTuple C.names C.sig.sig.dropTys us = false) :
    ∀ us, erase B = .TupleType us → dropTuple C.names (K_of C).dropTys (us.map (K_of C).elemTy) = false := by
  intro us h
  have he : us.map erase = us := by
    have := erase_erase B
    rw [h] at this
    simp only [erase, Ty.TupleType.injEq] at this
    rw [← erase_all_eq_map_erase, this]
  exact (congrArg (dropTuple C.names C.sig.sig.dropTys) he).trans (hnt us h)

/-- Where `guardCheckAt` holds, the parameters and the base of the result of the type of the input hold no
functions. -/
theorem guardCheckAt_noFn {C : Coverage} {R0 Re : InputRead} {T T' : Ty} (h : guardCheckAt C R0 Re T T' = true) :
    ∃ y B p, resTyOf T = .RefinementType y B p ∧ plainTys (fnFreeOf R0).contains (paramTysOf T) = true ∧
      plainTy (fnFreeOf R0).contains B = true ∧ eqPlain R0 = true ∧ eqFieldsPlain R0 = true ∧
      eqTables R0 = true ∧ sortsNoEq R0 = true := by
  unfold guardCheckAt guardNoFn at h
  replace h := (Bool.and_eq_true_iff.1 h).2
  split at h
  · next y B p hr =>
    simp only [Bool.and_eq_true] at h
    exact ⟨y, B, p, hr, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · cases h

/-- Where `guardCheck` holds of `f`, the parameters and the base of the result of its type in the input hold
no functions. -/
theorem guardCheck_noFn {C : Coverage} {R0 Re : InputRead} {f : Id} (h : guardCheck C R0 Re f = true) :
    ∃ T y B p, unintTyOf R0 f = some T ∧ resTyOf T = .RefinementType y B p ∧
      plainTys (fnFreeOf R0).contains (paramTysOf T) = true ∧ plainTy (fnFreeOf R0).contains B = true ∧
      eqPlain R0 = true ∧ eqFieldsPlain R0 = true ∧ eqTables R0 = true ∧ sortsNoEq R0 = true := by
  unfold guardCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  on_goal 2 => cases h
  next T T' hT hT' =>
  simp only [Bool.and_eq_true] at h
  obtain ⟨y, B, p, h⟩ := guardCheckAt_noFn h.2
  exact ⟨T, y, B, p, hT, h⟩

/-- What `guardCheck` says of an uninterpreted function. -/
theorem guardCheck_spec {C : Coverage} {R0 Re : InputRead} {f : Id} (h : guardCheck C R0 Re f = true) :
    (Re.total = true ∨ ∃ T, unintTyOf R0 f = some T ∧ guardParamsOk R0 T = true) ∧ C.sig.funsAt = [] ∧ (Re.unintTys.filter (·.1 == f)).length = 1 ∧ ∃ T T' y B B' p p' ks k, unintTyOf R0 f = some T ∧ unintTyOf Re f = some T' ∧
      resTyOf T = .RefinementType y B p ∧ resTyOf T' = .RefinementType y B' p' ∧
      pkind C [] (erase T) = some (.fn ks k) ∧ isArrow T = true ∧ isArrow T' = true ∧
      refParams T' = refParams T ∧ (refParams T).length = (paramTysOf T).length ∧
      argTyOk R0.ctors R0.sorts B = true ∧ argTyOk Re.ctors Re.sorts B' = true ∧
      (∀ t, erase B ≠ .BagType t) ∧ (∀ us, erase B = .TupleType us → Inox.Bags.dropTuple C.names C.sig.sig.dropTys us = false) ∧
      (∀ z ∈ fvE p, z = y ∨ z ∈ refParams T) ∧ (∀ z ∈ fvE p', z = y ∨ z ∈ refParams T) ∧
      anyE isQ (fun _ => false) p = false ∧ anyE Encoded.isLam (fun _ => false) p = false ∧
      encodesCheck C.names C.sig C.elems (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) true
        ((y, k) :: (refParams T).zip ks) p p' .bool false = true ∧
      (∀ t ∈ encTys C.names (erase_all (paramTysOf T)), declared_type Re.sorts t = true) ∧
      guardTyped R0 y (erase (resTyOf T)) (refParams T) (erase_all (paramTysOf T)) p = true ∧
      guardTyped Re y (encTy C.names (erase (resTyOf T))) (refParams T)
        (erase_all (encTys C.names (erase_all (paramTysOf T)))) p' = true := by
  unfold guardCheck at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨⟨hfa, h1⟩, h⟩ := h
  split at h
  on_goal 2 => cases h
  next T T' hT hT' =>
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨ht, h⟩ := h
  refine ⟨ht.imp id fun hp => ⟨T, hT, hp⟩, hfa, h1, ?_⟩
  obtain ⟨y, B, B', p, p', ks, k, h⟩ := guardCheckAt_spec h
  exact ⟨T, T', y, B, B', p, p', ks, k, hT, hT', h⟩

/-- What `guardCheckG` says of an uninterpreted function with type parameters at type arguments. -/
theorem guardCheckG_spec {C : Coverage} {R0 Re : InputRead} {f : Id} {tps : List Ty}
    (h : guardCheckG C R0 Re f tps = true) :
    Re.total = true ∧ C.sig.funsAt = [] ∧ (Re.unintTys.filter (·.1 == f)).length = 1 ∧
      ∃ xs T xs' T', unintTyAt R0 f = some (xs, T) ∧ unintTyAt Re f = some (xs', T') ∧
        xs.length = tps.length ∧ xs'.length = tps.length ∧
        guardCheckAt C R0 Re (tyAt (xs.zip tps) T) (tyAt (xs'.zip (encTys C.names tps)) T') = true := by
  unfold guardCheckG at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨ht, hfa⟩, h1⟩, h⟩ := h
  refine ⟨ht, hfa, h1, ?_⟩
  split at h
  on_goal 2 => cases h
  next xs T xs' T' hT hT' =>
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨xs, T, xs', T', hT, hT', h.1.1, h.1.2, h.2⟩

/-- A guarded body is pure where the encoded body and the refinement of the encoded input are. -/
theorem pure_guardedBodyAt {ss : List ADTSort} {ok : Bool} {p : Expr} {T' : Ty} {qs : List Id} {c b' : Expr}
    (hp : ∀ y B' p', resTyOf T' = .RefinementType y B' p' → ok = true → pure_expr ss p' = true)
    (hb : pure_expr ss b' = true) : pure_expr ss (guardedBodyAt ok p T' qs c b') = true := by
  rcases guardedBodyAt_cases ok p T' qs c b' with e | ⟨y, B', p', ps, y0, b, hok, hr, -, e⟩
  · rw [e]; exact hb
  · rw [e]; exact pure_setGuard (hp y B' p' hr hok) _ hb

/-- A guarded body is pure where the encoded body and the refinement of the encoded input are. -/
theorem pure_guardedBody {C : Coverage} {R0 Re : InputRead} {f : Id} {qs : List Id} {c b' : Expr}
    (hb : pure_expr Re.sorts b' = true) : pure_expr Re.sorts (guardedBody C R0 Re f qs c b') = true := by
  unfold guardedBody
  split
  · next T' hT' =>
    refine pure_guardedBodyAt (fun y B' p' hr' hg => ?_) hb
    obtain ⟨-, -, -, T1, T1', y1, B1, B1', p1, p1', -, -, -, hT1', -, hr1', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hgt⟩ := guardCheck_spec hg
    rw [hT'] at hT1'; cases hT1'
    rw [hr'] at hr1'; cases hr1'
    exact (guardTyped_spec hgt).1
  · exact hb

/-- A guarded body of a function with type parameters is pure where the encoded body is. -/
theorem pure_guardedBodyG {C : Coverage} {R0 Re : InputRead} {f : Id} {tps : List Ty} {qs : List Id}
    {c b' : Expr} (hb : pure_expr Re.sorts b' = true) :
    pure_expr Re.sorts (guardedBodyG C R0 Re f tps qs c b') = true := by
  unfold guardedBodyG
  split
  · next xs T xs' T' hT hT' =>
    refine pure_guardedBodyAt (fun y B' p' hr' hg => ?_) hb
    obtain ⟨-, -, -, xs1, T1, xs1', T1', hT1, hT1', -, -, hat⟩ := guardCheckG_spec hg
    rw [hT] at hT1; cases hT1
    rw [hT'] at hT1'; cases hT1'
    obtain ⟨y1, B1, B1', p1, p1', -, -, -, hr1', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hgt⟩ :=
      guardCheckAt_spec hat
    rw [hr'] at hr1'; cases hr1'
    exact (guardTyped_spec hgt).1
  · exact hb

/-- `guardCheck` holds of no uninterpreted function of the input. -/
def guardsUnused (C : Coverage) (R0 Re : InputRead) : Bool :=
  R0.unintTys.all fun p => !guardCheck C R0 Re p.1

/-- The interpretations `is` of the uninterpreted functions that `guardCheck` accepts have results of the type of
their results, refinements included, at all arguments of the types of their parameters without refinements
(`ResultsRefined`): under total functions, the typing of the interpretations says so, and otherwise the types of
the parameters do (`guardParamsOk`). -/
def GuardsRefined (O : Oracle) (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) : Prop :=
  ∀ f T qs pts r c, (f, [], T) ∈ R0.unintTys → Interpretation.Interpretation f [] qs pts r c ∈ is →
    guardCheck C R0 Re f = true → ResultsRefined O { R0 with interps := is } T (interpClosure T qs c)

end Inox.BagInput
