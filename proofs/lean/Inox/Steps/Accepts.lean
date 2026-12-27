/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Table
public import Inox.ExprEqRefl
import all Inox.Semantics

@[expose] public section

/-!
# The checks of the steps accept what Inox's simplifier makes

The other half of `Steps.stepCheck_refines` and `Simplified.ruleCheck_refines`: for each step that
Inox's simplifier records (`transformers/SimplifierWithPC.scala`, `FormulaSimplifier.scala` and
`ast/SymbolOps.scala`), the check of its rule accepts it, for terms of every type. The list of the
steps, with the site of each in the Scala code and its status, is
`/mnt/project-files/simplification-steps/inventory.md`; the names of its rows (`D1`, ...) are those
of the sections here.

A step is checked at its position, with the facts that the checker knows there (`rewriteAt`).
The statements here are about the check of the subterm that the step rewrites (`rootCheck`), with
the facts that the simplifier's path had when it made the step as hypotheses. That the checker
has these facts at the position is a separate question, of `rewriteAt` and `bodyFacts`.
-/

namespace Inox.Steps.Accepts

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- The check of a step of the rule `rule` that rewrites `t` into `t'` under the facts `Fs`, as
`Closures.stepV` and `Closures.ruleV0` take it first: the checks of `Simplified.ruleCheck` and those
of the table. -/
def rootCheck (cs : List Constructor) (ss : List ADTSort) (rule : String) (Fs : List Fact)
    (t t' : Expr) : Bool :=
  ruleCheck cs ss rule Fs t t' || stepCheck rule Fs t t'

theorem rootCheck_refines {As : Asm} {O : Oracle} {P : Program} {cs : List Constructor}
    {ss : List ADTSort} (hO : O.Sound) (hA : Inox.FLocal.ALocal As)
    (hP : ∃ fs is eqm ft, P = .Program fs cs ss is eqm ft) {rule : String} {Fs : List Fact}
    {t t' : Expr} (h : rootCheck cs ss rule Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  unfold rootCheck at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact ruleCheck_refines hO hP h
  · exact stepCheck_refines hO hA h

theorem exprEq_self (e : Expr) : exprEq 1000 e e = true := Inox.exprBeq_refl e

theorem rootCheck_of_ruleCheck {cs : List Constructor} {ss : List ADTSort} {rule : String}
    {Fs : List Fact} {t t' : Expr} (h : ruleCheck cs ss rule Fs t t' = true) :
    rootCheck cs ss rule Fs t t' = true := by
  simp [rootCheck, h]

theorem ruleCheck_select (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t t' : Expr) :
    ruleCheck cs ss "select" Fs t t' = selectCheck cs t t' := by simp [ruleCheck]

theorem ruleCheck_tuple (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t t' : Expr) :
    ruleCheck cs ss "tuple" Fs t t' = tupleEtaCheck Fs t t' := by simp [ruleCheck]

/-- A check of the table accepts the steps that the table has it for. -/
theorem stepCheck_of {rule : String} {c : StepCheck} (hc : c ∈ (table.lookup rule).getD [])
    {Fs : List Fact} {t t' : Expr} (h : c.check Fs t t' = true) : stepCheck rule Fs t t' = true :=
  List.any_eq_true.mpr ⟨c, hc, h⟩

theorem rootCheck_of_stepCheck {cs : List Constructor} {ss : List ADTSort} {rule : String}
    {Fs : List Fact} {t t' : Expr} (h : stepCheck rule Fs t t' = true) :
    rootCheck cs ss rule Fs t t' = true := by
  simp [rootCheck, h]

/-! ## D1, D3, D9: `select`

`SimplifierWithPC.simplifyData` rewrites the selection of the field `sel` of a construction
`C(es)` into the argument of the field: `es(i)`, where `i` is the position of the field among
those of the constructor (`selectorID2Index`, the first field named `sel`). It does the same for
the component `i` of a tuple, and `recordEvaluation` for the fields of values. -/

/-- The field `sel` at the position `i` of the fields of a constructor, the first of that name,
picks the argument at the position `i`. -/
theorem pick_at : ∀ (fields : List Param) (args : List Expr) (sel : Id) (i : Nat),
    args.length = fields.length → (fields.map fieldName).idxOf sel = i →
    i < fields.length → pick fields args sel = args[i]?
  | [], _, _, _, _, _, hi => by simp at hi
  | .Param f T :: fs, [], _, _, hl, _, _ => by simp at hl
  | .Param f T :: fs, a :: as, sel, i, hl, hx, hi => by
    simp only [List.map_cons, fieldName] at hx
    unfold pick
    by_cases hf : f = sel
    · subst hf
      simp only [List.idxOf_cons_self] at hx
      subst hx
      simp
    · rw [List.idxOf_cons, ite_eq_right_iff.mpr (fun h => absurd (by simpa using h) hf)] at hx
      subst hx
      simp only [hf, ite_false, List.getElem?_cons_succ]
      exact pick_at fs as sel _ (by simpa using hl) rfl (by simpa using hi)

/-- D1, D9: `sel(C(args))` becomes the argument of the field `sel`, of any type, for any type
arguments. -/
theorem select_adt (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {c c' s : Id}
    {fields : List Param} {tps : List Ty} {args : List Expr} {sel : Id} {i : Nat}
    (hc : lookup_ctor cs c = .Ok (.Constructor c' s fields)) (hl : args.length = fields.length)
    (hx : (fields.map fieldName).idxOf sel = i) (hi : i < fields.length) :
    rootCheck cs ss "select" Fs (.ADTSelector (.ADT c tps args) sel) args[i] = true := by
  apply rootCheck_of_ruleCheck
  rw [ruleCheck_select]
  unfold selectCheck
  dsimp only
  rw [hc]
  dsimp only
  rw [pick_at fields args sel i hl hx hi, List.getElem?_eq_getElem (by omega)]
  simp [exprEq_self]

/-- The component at the position `i + 1`, from 1. -/
theorem nthE_at : ∀ (es : List Expr) (i : Nat) (hi : i < es.length), nthE es (i + 1) = some es[i]
  | [], _, hi => by simp at hi
  | e :: es, 0, _ => by simp [nthE]
  | e :: es, i + 1, hi => by
    rw [nthE, ite_eq_right (by omega)]
    have : ((i + 1 : Nat) : Int) + 1 - 1 = ((i : Nat) : Int) + 1 := by omega
    rw [this]
    exact nthE_at es i (by simpa using hi)

/-- D3: the component `i + 1` of a tuple becomes the expression at that position, of any type. -/
theorem select_tuple (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {es : List Expr} {i : Nat} (hi : i < es.length) :
    rootCheck cs ss "select" Fs (.TupleSelect (.Tuple es) (i + 1)) es[i] = true := by
  apply rootCheck_of_ruleCheck
  rw [ruleCheck_select]
  unfold selectCheck
  have := nthE_at es i hi
  simp [this, exprEq_self]

/-! ## D2, D4, D5: `bind`

Where the operands that a selection drops may fail, `recordedBinds` binds each of them to a fresh
variable around the selection, one step each, before the selection becomes its field:
`sel(C(es))` becomes `let f = e_j in sel(C(es))` for each other argument `e_j`, and likewise the
other components of a tuple, and the tested term of a constructor test that the path decides.
`Data.bindFree` takes each of these steps, whatever the operands are. -/

theorem bindFree_accepts {Fs : List Fact} {t a : Expr} {x : Id}
    (hev : Data.evaluatedS a 1000 t = true) (hx : occurs_free x t = false) :
    Data.bindFree Fs t (.Let x a t) = true := by
  simp [Data.bindFree, exprEq_self, hev, hx]

theorem bind_accepts (cs : List Constructor) (ss : List ADTSort) {Fs : List Fact} {t a : Expr}
    {x : Id} (hev : Data.evaluatedS a 1000 t = true) (hx : occurs_free x t = false) :
    rootCheck cs ss "bind" Fs t (.Let x a t) = true :=
  rootCheck_of_stepCheck (stepCheck_of (c := ⟨Data.bindFree, fun _ hA h => Data.bindFree_refines hA h⟩)
    (by simp [table, List.lookup]) (bindFree_accepts (Fs := Fs) hev hx))

theorem evaluatedS_self (a : Expr) (n : Nat) : Data.evaluatedS a (n + 1) a = true := by
  rw [Data.evaluatedS]; simp [exprEq_self]

theorem evaluatedS_kid {a k e : Expr} {n : Nat} (hk : k ∈ Data.strictArgs e)
    (h : Data.evaluatedS a n k = true) : Data.evaluatedS a (n + 1) e = true := by
  rw [Data.evaluatedS]
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨k, hk, h⟩

/-- D2: an argument of the construction whose field is selected. -/
theorem evaluatedS_select_adt {a : Expr} {c sel : Id} {tps : List Ty} {es : List Expr}
    (ha : a ∈ es) : Data.evaluatedS a 1000 (.ADTSelector (.ADT c tps es) sel) = true :=
  evaluatedS_kid (n := 998 + 1) (k := .ADT c tps es) (by simp [Data.strictArgs, strictKids])
    (evaluatedS_kid (k := a) (by simpa [Data.strictArgs, strictKids] using ha) (evaluatedS_self a 997))

/-- D4: a component of the tuple whose component is selected. -/
theorem evaluatedS_select_tuple {a : Expr} {i : Int} {es : List Expr} (ha : a ∈ es) :
    Data.evaluatedS a 1000 (.TupleSelect (.Tuple es) i) = true :=
  evaluatedS_kid (n := 998 + 1) (k := .Tuple es) (by simp [Data.strictArgs])
    (evaluatedS_kid (k := a) (by simpa [Data.strictArgs] using ha) (evaluatedS_self a 997))

/-- D5: the tested term of a constructor test. -/
theorem evaluatedS_tester (a : Expr) (c : Id) :
    Data.evaluatedS a 1000 (.IsConstructor a c) = true :=
  evaluatedS_kid (n := 999) (k := a) (by simp [Data.strictArgs, strictKids]) (evaluatedS_self a 998)

/-! ## D6, A2: `expand`

The path binds a variable to the construction, tuple or lambda of its let, and a variable that is
bound to a variable to what that one is bound to, through any number of them
(`SimplifierWithPath.Env.withBinding`). With the facts of these bindings, `expand` is accepted,
through at most 100 bindings of variables to variables. -/

theorem chainTo_of {Fs : List Fact} {x : Id} {v : Expr} (hb : .binds x v ∈ Fs) (n : Nat) :
    Data.chainTo Fs (n + 1) x v = true := by
  simp only [Data.chainTo, List.any_eq_true]
  exact ⟨_, hb, by simp [exprEq_self]⟩

theorem chainTo_cons {Fs : List Fact} {x y : Id} {v : Expr} (hb : .binds x (.Variable y) ∈ Fs)
    {n : Nat} (h : Data.chainTo Fs n y v = true) : Data.chainTo Fs (n + 1) x v = true := by
  simp only [Data.chainTo, List.any_eq_true]
  exact ⟨_, hb, by simp [h]⟩

theorem chainTo_mono {Fs : List Fact} : ∀ {n m : Nat} {x : Id} {v : Expr}, n ≤ m →
    Data.chainTo Fs n x v = true → Data.chainTo Fs m x v = true
  | 0, _, _, _, _, h => by simp [Data.chainTo] at h
  | n + 1, m + 1, x, v, hnm, h => by
    simp only [Data.chainTo, List.any_eq_true] at h ⊢
    obtain ⟨f, hf, hm⟩ := h
    refine ⟨f, hf, ?_⟩
    cases f with
    | binds y w =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hm ⊢
      refine ⟨hm.1, ?_⟩
      rcases hm.2 with h | h
      · exact Or.inl h
      · right
        split at h
        · exact chainTo_mono (by omega) h
        · cases h
    | _ => simp at hm

/-- A chain of bindings of variables to variables, from `x` to `y`, of which the last is bound to
`v`. -/
inductive Chain (Fs : List Fact) : Nat → Id → Expr → Prop
  | last {x : Id} {v : Expr} : .binds x v ∈ Fs → Chain Fs 1 x v
  | var {n : Nat} {x y : Id} {v : Expr} : .binds x (.Variable y) ∈ Fs → Chain Fs n y v →
      Chain Fs (n + 1) x v

theorem Chain.chainTo {Fs : List Fact} : ∀ {n : Nat} {x : Id} {v : Expr}, Chain Fs n x v →
    Data.chainTo Fs n x v = true
  | _, _, _, .last hb => chainTo_of hb 0
  | _, _, _, .var hb h => chainTo_cons hb h.chainTo

/-- D6, A2: a variable becomes the term that the facts bind it to, through at most 100 bindings of
variables to variables, of any type. -/
theorem expand_accepts (cs : List Constructor) (ss : List ADTSort) {Fs : List Fact} {n : Nat}
    {x : Id} {v : Expr} (hc : Chain Fs n x v) (hn : n ≤ 100) :
    rootCheck cs ss "expand" Fs (.Variable x) v = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Data.expandChain, fun _ _ h => Data.expandChain_refines h⟩)
    (by simp [table, List.lookup])
    (by simp only [Data.expandChain]; exact chainTo_mono hn hc.chainTo))

/-! ## D8: `tuple`

`(e._1, ..., e._n)` becomes `e` when `e` is of a type of tuples of `n` components. The check takes
it where `e` is a variable that the facts type. -/

/-- The selections of the components of `x` from `i` on. -/
def sels (x : Id) (i : Int) : Nat → List Expr
  | 0 => []
  | n + 1 => .TupleSelect (.Variable x) i :: sels x (i + 1) n

theorem selsFrom_sels (x : Id) : ∀ (n : Nat) (i : Int), selsFrom x i (sels x i n) = true
  | 0, _ => rfl
  | n + 1, i => by simp [sels, selsFrom, isTupSel, selsFrom_sels x n (i + 1)]

theorem sels_length (x : Id) : ∀ (n : Nat) (i : Int), (sels x i n).length = n
  | 0, _ => rfl
  | n + 1, i => by simp [sels, sels_length x n (i + 1)]

/-- D8, for a variable: the tuple of the components of a variable that the facts type as a tuple of
`n` components is the variable, whatever the types of the components. -/
theorem tuple_var (cs : List Constructor) (ss : List ADTSort) {Fs : List Fact} {x : Id}
    {Ts : List Ty} (hT : tupTyOf Fs x = some Ts) :
    rootCheck cs ss "tuple" Fs (.Tuple (sels x 1 Ts.length)) (.Variable x) = true := by
  apply rootCheck_of_ruleCheck
  rw [ruleCheck_tuple]
  simp [tupleEtaCheck, hT, sels_length, selsFrom_sels]

/-! ## A1: `lift` -/

/-- A1: an application of an assumption is the assumption of the application. -/
theorem lift_accepts (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (p f : Expr)
    (args : List Expr) :
    rootCheck cs ss "lift" Fs (.Application (.Assume p f) args) (.Assume p (.Application f args)) =
      true :=
  rootCheck_of_stepCheck (stepCheck_of (c := ⟨Lift.lift, fun _ _ h => Lift.lift_refines h⟩)
    (by simp [table, List.lookup]) (by simp [Lift.lift, exprEq_self]))

/-! ## F5: `matchers` on sets -/

/-- F5: a set of elements is their insertions, in order, into the empty set, of any type. -/
theorem matchers_set (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    (es : List Expr) (base : Ty) :
    rootCheck cs ss "matchers" Fs (.FiniteSet es base) (Matchers.setAdds (.FiniteSet [] base) es) =
      true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Matchers.matchSet, fun _ _ h => Matchers.matchSet_refines h⟩)
    (by simp [table, List.lookup]) (by simp [Matchers.matchSet, exprEq_self]))

/-! ## R1–R6: `arith` and `fold`

`recordedCons` names the steps that the constructors `equality`, `plus`, `minus`, `uminus` and
`times` make (`ast/Constructors.scala`): `arith` for a term of type `Int`, and for an equality that
becomes `true` or compares integer or Boolean literals, `fold` for the others. -/

theorem ruleCheck_arith (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t t' : Expr) :
    ruleCheck cs ss "arith" Fs t t' = (arithCheck Fs t t' || reflCheck cs ss Fs t t') := by
  simp [ruleCheck]

theorem arith_of_arithCheck {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : arithCheck Fs t t' = true) : rootCheck cs ss "arith" Fs t t' = true :=
  rootCheck_of_ruleCheck (by rw [ruleCheck_arith, h, Bool.true_or])

/-- R3: `0 + x` and `x + 0` become `x`, for integers. -/
theorem arith_plus_zero (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (x : Expr) :
    rootCheck cs ss "arith" Fs (.Plus (.IntegerLiteral 0) x) x = true ∧
      rootCheck cs ss "arith" Fs (.Plus x (.IntegerLiteral 0)) x = true :=
  ⟨arith_of_arithCheck (by simp [arithCheck, isInt, exprEq_self]),
    arith_of_arithCheck (by simp [arithCheck, isInt, exprEq_self])⟩

/-- R4: `x - 0` becomes `x`, and `0 - x` becomes `-x`, for integers. -/
theorem arith_minus_zero (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (x : Expr) :
    rootCheck cs ss "arith" Fs (.Minus x (.IntegerLiteral 0)) x = true ∧
      rootCheck cs ss "arith" Fs (.Minus (.IntegerLiteral 0) x) (.UMinus x) = true :=
  ⟨arith_of_arithCheck (by simp [arithCheck, isInt, exprEq_self]),
    rootCheck_of_stepCheck (stepCheck_of
      (c := ⟨Arith.intArith, fun hO _ h => Arith.intArith_refines hO h⟩)
      (by simp [table, List.lookup]) (by simp [Arith.intArith, exprEq_self]))⟩

/-- R6: `1 * x` and `x * 1` become `x`, and `0 * x` and `x * 0` become `0`, for integers. -/
theorem arith_times (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (x : Expr) :
    rootCheck cs ss "arith" Fs (.Times (.IntegerLiteral 1) x) x = true ∧
      rootCheck cs ss "arith" Fs (.Times x (.IntegerLiteral 1)) x = true ∧
      rootCheck cs ss "arith" Fs (.Times (.IntegerLiteral 0) x) (.IntegerLiteral 0) = true ∧
      rootCheck cs ss "arith" Fs (.Times x (.IntegerLiteral 0)) (.IntegerLiteral 0) = true :=
  ⟨arith_of_arithCheck (by simp [arithCheck, isInt, exprEq_self]),
    arith_of_arithCheck (by simp [arithCheck, isInt, exprEq_self]),
    arith_of_arithCheck (by simp [arithCheck, isInt]),
    arith_of_arithCheck (by simp [arithCheck, isInt])⟩

theorem arith_of_intFold {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : Arith.intFold Fs t t' = true) : rootCheck cs ss "arith" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Arith.intFold, fun hO _ h => Arith.intFold_refines hO h⟩)
    (by simp [table, List.lookup]) h)

/-- R5: the negation of an integer literal is the literal of its opposite (`uminus` of `0` and of
negative literals). -/
theorem arith_uminus_lit (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (i : Int) :
    rootCheck cs ss "arith" Fs (.UMinus (.IntegerLiteral i)) (.IntegerLiteral (-i)) = true :=
  arith_of_intFold (by simp [Arith.intFold, Arith.intConstEval])

/-- R2: an equality of integer literals is its value. -/
theorem arith_eq_int (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (i j : Int) :
    rootCheck cs ss "arith" Fs (.Equals (.IntegerLiteral i) (.IntegerLiteral j))
      (.BooleanLiteral (decide (i = j))) = true :=
  arith_of_intFold (by simp [Arith.intFold, Arith.intConstEval])

theorem litVal_bool (b : Bool) : Fold.litVal (.BooleanLiteral b) = some (.BoolV b) := rfl
theorem litVal_string (a : List Int) : Fold.litVal (.StringLiteral a) = some (.StringV a) := rfl
theorem litVal_char (a : Int) : Fold.litVal (.CharLiteral a) = some (.CharV a) := rfl
theorem litVal_bv (s : Bool) (w x : Int) : Fold.litVal (.BVLiteral s w x) = some (.BVV s w x) := rfl

theorem foldEq_lits {Fs : List Fact} {a b : Expr} {va vb : Value} {r : Bool}
    (ha : Fold.litVal a = some va) (hb : Fold.litVal b = some vb) (hr : Fold.primEq va vb = some r) :
    Fold.foldEq Fs (.Equals a b) (.BooleanLiteral r) = true := by
  simp [Fold.foldEq, ha, hb, hr]

/-- R2: an equality of Boolean literals is its value (`arith`). -/
theorem arith_eq_bool (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (a b : Bool) :
    rootCheck cs ss "arith" Fs (.Equals (.BooleanLiteral a) (.BooleanLiteral b))
      (.BooleanLiteral (a == b)) = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Fold.foldEq, fun hO _ h => Fold.foldEq_refines hO h⟩)
    (by simp [table, List.lookup])
    (foldEq_lits (Fs := Fs) (litVal_bool a) (litVal_bool b) (by simp [Fold.primEq])))

theorem fold_of_foldEq {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : Fold.foldEq Fs t t' = true) : rootCheck cs ss "fold" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Fold.foldEq, fun hO _ h => Fold.foldEq_refines hO h⟩)
    (by simp [table, List.lookup]) h)

/-- R2: an equality of literals of strings, characters or bit vectors is its value (`fold`). -/
theorem fold_eq_lits (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) :
    (∀ a b : List Int, rootCheck cs ss "fold" Fs (.Equals (.StringLiteral a) (.StringLiteral b))
      (.BooleanLiteral (a == b)) = true) ∧
    (∀ a b : Int, rootCheck cs ss "fold" Fs (.Equals (.CharLiteral a) (.CharLiteral b))
      (.BooleanLiteral (a == b)) = true) ∧
    (∀ (s t : Bool) (w v x y : Int), rootCheck cs ss "fold" Fs
      (.Equals (.BVLiteral s w x) (.BVLiteral t v y))
      (.BooleanLiteral (s == t && w == v && x == y)) = true) :=
  ⟨fun a b => fold_of_foldEq (foldEq_lits (litVal_string a) (litVal_string b)
      (by simp [Fold.primEq])),
    fun a b => fold_of_foldEq (foldEq_lits (litVal_char a) (litVal_char b) (by simp [Fold.primEq])),
    fun s t w v x y => fold_of_foldEq (foldEq_lits (litVal_bv s w x) (litVal_bv t v y)
      (by simp [Fold.primEq]))⟩

theorem litVal_real {n d : Int} {v : Value} (h : real n d = .Ok v) :
    Fold.litVal (.FractionLiteral n d) = some v := by
  simp [Fold.litVal, h, okOf]

/-- R2: an equality of literals of reals is whether their fractions in lowest terms are the same
(`fold`). -/
theorem fold_eq_real (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {n d n' d' a b a' b' : Int}
    (h : real n d = .Ok (.RealV a b)) (h' : real n' d' = .Ok (.RealV a' b')) :
    rootCheck cs ss "fold" Fs (.Equals (.FractionLiteral n d) (.FractionLiteral n' d'))
      (.BooleanLiteral (a == a' && b == b')) = true :=
  fold_of_foldEq (foldEq_lits (litVal_real h) (litVal_real h') (by simp [Fold.primEq]))

/-- R2: `Constructors.equality` compares literals of reals as they are written, which is their
equality for fractions in lowest terms with a positive denominator. -/
theorem fold_eq_real_lowest (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {n d n' d' : Int} (h : real n d = .Ok (.RealV n d)) (h' : real n' d' = .Ok (.RealV n' d')) :
    rootCheck cs ss "fold" Fs (.Equals (.FractionLiteral n d) (.FractionLiteral n' d'))
      (.BooleanLiteral (n == n' && d == d')) = true :=
  fold_eq_real cs ss Fs h h'

theorem fold_of_foldId {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact} {t t' : Expr}
    (h : FoldId.foldId Fs t t' = true) : rootCheck cs ss "fold" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨FoldId.foldId, fun _ _ h => FoldId.foldId_refines h⟩) (by simp [table, List.lookup]) h)

/-- R3, R6, R5: the identities of `plus`, `minus`, `times` and `uminus` on bit vectors, for an
operand whose values are in range (`FoldId.cbv`: a variable that the facts say is a bit vector,
a literal in range, arithmetic). -/
theorem fold_bv_ids (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (s : Bool) (w : Int)
    {x : Expr} (hx : FoldId.cbv Fs x = true) :
    rootCheck cs ss "fold" Fs (.Plus (.BVLiteral s w 0) x) x = true ∧
    rootCheck cs ss "fold" Fs (.Plus x (.BVLiteral s w 0)) x = true ∧
    rootCheck cs ss "fold" Fs (.Minus x (.BVLiteral s w 0)) x = true ∧
    rootCheck cs ss "fold" Fs (.Times (.BVLiteral s w 1) x) x = true ∧
    rootCheck cs ss "fold" Fs (.Times x (.BVLiteral s w 1)) x = true ∧
    rootCheck cs ss "fold" Fs (.Times (.BVLiteral s w 0) x) (.BVLiteral s w 0) = true ∧
    rootCheck cs ss "fold" Fs (.Times x (.BVLiteral s w 0)) (.BVLiteral s w 0) = true ∧
    rootCheck cs ss "fold" Fs (.UMinus (.BVLiteral s w 0)) (.BVLiteral s w 0) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply fold_of_foldId <;>
    simp [FoldId.foldId, FoldId.foldIdCore, FoldId.isBV, exprEq_self, hx]

/-- R3: `0 + x` and `x + 0` of reals become `x`, for an operand whose values are in lowest terms
(`FoldId.cr`). -/
theorem fold_real_plus_zero (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {x : Expr}
    (hx : FoldId.cr Fs x = true) :
    rootCheck cs ss "fold" Fs (.Plus (.FractionLiteral 0 1) x) x = true ∧
    rootCheck cs ss "fold" Fs (.Plus x (.FractionLiteral 0 1)) x = true := by
  refine ⟨?_, ?_⟩ <;> apply fold_of_foldId <;>
    simp [FoldId.foldId, FoldId.foldIdCore, FoldId.isRealZero, exprEq_self, hx]

/-- R4, R5: `x - x = 0`, `x / 1 = x`, and `-(-x) = x` for integers (`arith`). -/
theorem arith_of_intArith {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : Arith.intArith Fs t t' = true) : rootCheck cs ss "arith" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Arith.intArith, fun hO _ h => Arith.intArith_refines hO h⟩)
    (by simp [table, List.lookup]) h)

theorem arith_minus_self (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {x : Expr}
    (hx : Arith.intShaped Fs x = true) :
    rootCheck cs ss "arith" Fs (.Minus x x) (.IntegerLiteral 0) = true :=
  arith_of_intArith (by simp [Arith.intArith, hx, exprEq_self])

theorem arith_div_one (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (x : Expr) :
    rootCheck cs ss "arith" Fs (.Division x (.IntegerLiteral 1)) x = true :=
  arith_of_intArith (by simp [Arith.intArith, exprEq_self])

theorem arith_uminus_uminus (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {x : Expr}
    (hx : Arith.intShaped Fs x = true) :
    rootCheck cs ss "arith" Fs (.UMinus (.UMinus x)) x = true :=
  arith_of_intArith (by simp [Arith.intArith, hx, exprEq_self])

/-- R3–R6: `x - 0 = x`, `0 - x = -x`, `x / 1 = x` for integers (`fold`). -/
theorem fold_int_ids (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (x : Expr) :
    rootCheck cs ss "fold" Fs (.Minus x (.IntegerLiteral 0)) x = true ∧
    rootCheck cs ss "fold" Fs (.Minus (.IntegerLiteral 0) x) (.UMinus x) = true ∧
    rootCheck cs ss "fold" Fs (.Division x (.IntegerLiteral 1)) x = true := by
  refine ⟨?_, ?_, ?_⟩ <;> apply fold_of_foldId <;>
    simp [FoldId.foldId, FoldId.foldIdMore, FoldId.isIntVal, exprEq_self]

/-- R4: `x - x = 0` for integer-shaped expressions (`fold`). -/
theorem fold_int_minus_self (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {x : Expr}
    (hx : Arith.intShaped Fs x = true) :
    rootCheck cs ss "fold" Fs (.Minus x x) (.IntegerLiteral 0) = true :=
  fold_of_foldId (by simp [FoldId.foldId, FoldId.foldIdMore, hx, exprEq_self])

/-- R4, R5: `0 - x = -x`, `-(-x) = x`, and `x / 1 = x` (unsigned or width ≥ 2) for bit vectors
(`fold`). -/
theorem fold_bv_more_ids (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    (s : Bool) (w : Int) {x : Expr} (hx : FoldId.cbv Fs x = true) :
    rootCheck cs ss "fold" Fs (.Minus (.BVLiteral s w 0) x) (.UMinus x) = true ∧
    rootCheck cs ss "fold" Fs (.UMinus (.UMinus x)) x = true ∧
    ((!s || decide (2 ≤ w)) = true →
      rootCheck cs ss "fold" Fs (.Division x (.BVLiteral s w 1)) x = true) :=
  ⟨fold_of_foldId (by simp [FoldId.foldId, FoldId.foldIdExt, FoldId.isBV, exprEq_self]),
   fold_of_foldId (by simp [FoldId.foldId, FoldId.foldIdExt, hx, exprEq_self]),
   fun hsw => fold_of_foldId
     (by simp [FoldId.foldId, FoldId.foldIdMore, FoldId.isBVDivOne, hsw, hx, exprEq_self])⟩

/-- R4: `x - x = 0` for bit-vector expressions of signedness `s` and width `w` (`fold`). -/
theorem fold_bv_minus_self (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    (s : Bool) (w : Int) {x : Expr} (hx : FoldId.bvOf Fs s w x = true) :
    rootCheck cs ss "fold" Fs (.Minus x x) (.BVLiteral s w 0) = true :=
  fold_of_foldId (by simp [FoldId.foldId, FoldId.foldIdMore, hx, exprEq_self])

/-- R3–R6: the identities of `minus`, `times`, `division`, and `uminus` on reals (`fold`). -/
theorem fold_real_ids (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {x : Expr}
    (hx : FoldId.cr Fs x = true) :
    rootCheck cs ss "fold" Fs (.Minus x (.FractionLiteral 0 1)) x = true ∧
    rootCheck cs ss "fold" Fs (.Minus (.FractionLiteral 0 1) x) (.UMinus x) = true ∧
    rootCheck cs ss "fold" Fs (.Times x (.FractionLiteral 1 1)) x = true ∧
    rootCheck cs ss "fold" Fs (.Times (.FractionLiteral 1 1) x) x = true ∧
    rootCheck cs ss "fold" Fs (.Times x (.FractionLiteral 0 1)) (.FractionLiteral 0 1) = true ∧
    rootCheck cs ss "fold" Fs (.Times (.FractionLiteral 0 1) x) (.FractionLiteral 0 1) = true ∧
    rootCheck cs ss "fold" Fs (.Division x (.FractionLiteral 1 1)) x = true ∧
    rootCheck cs ss "fold" Fs (.UMinus (.FractionLiteral 0 1)) (.FractionLiteral 0 1) = true ∧
    rootCheck cs ss "fold" Fs (.UMinus (.UMinus x)) x = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply fold_of_foldId <;>
    simp [FoldId.foldId, FoldId.foldIdExt, FoldId.isRealZero, FoldId.isRealOne, exprEq_self, hx]

/-- R4: `x - x = 0/1` for real-shaped expressions (`fold`). -/
theorem fold_real_minus_self (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {x : Expr}
    (hx : FoldId.realShaped Fs x = true) :
    rootCheck cs ss "fold" Fs (.Minus x x) (.FractionLiteral 0 1) = true :=
  fold_of_foldId (by simp [FoldId.foldId, FoldId.foldIdMore, hx, exprEq_self])

/-- R1: `a == a` becomes `true` for a literal, and for a variable that the facts say has a value of
a primitive type. -/
theorem arith_refl (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {a : Expr}
    (ha : primShaped Fs a = true) :
    rootCheck cs ss "arith" Fs (.Equals a a) (.BooleanLiteral true) = true :=
  arith_of_arithCheck (by simp [arithCheck, Simplified.isTrue, exprEq_self, ha])

end Inox.Steps.Accepts
