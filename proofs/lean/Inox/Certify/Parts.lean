/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AppResults
public import Inox.TypedTerms.Clauses
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The parts of equal terms

A step of a certificate says that two terms, of a datatype or a set, are equal, such as the calls of two
functions, and another one what holds of the parts of one of them: that it is a construction of some
constructor, what a field of it is, or what the element is that a set is unfolded with. The propositional
entailment that covers the facts of a certificate (`Inox.Refute`) takes each equality, tester and
comparison for an atom, so `partClauses` gives it that equal terms have equal parts: for each equality of
the clauses, and each part (`PartFn`) that the clauses name of a term that equalities connect to its
sides, that the parts are equal where the sides are. The parts may be datatypes or sets again, whose own
parts are equal then.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Joined

/-- What the steps say of a term: what a tester, a selector or a function of the query, such as a typing
symbol, gives of it, of a set of elements of type `T` whether it is empty, the element that it is
unfolded with, and the set of its other elements, and of such an element that is an integer how it
compares to the number `n`. -/
inductive PartFn where
  | tester (s : native_String) (d : SmtDatatypeDecl) (i : native_Nat)
  | sel (s : native_String) (d : SmtDatatypeDecl) (i j : native_Nat)
  | call (n : native_String) (T : SmtType)
  | isEmpty (T : SmtType)
  | choose (T : SmtType)
  | rest (T : SmtType)
  | gt (n : native_Int)
  | geq (n : native_Int)
  | lt (n : native_Int)
  | leq (n : native_Int)
deriving DecidableEq

/-- Whether the parts have the same numbers and names, where these are cheap to compare. -/
def PartFn.near : PartFn → PartFn → Bool
  | .tester _ _ i, .tester _ _ i' => i == i'
  | .sel _ _ i j, .sel _ _ i' j' => i == i' && j == j'
  | .tester _ _ _, .sel _ _ _ _ | .sel _ _ _ _, .tester _ _ _ => false
  | _, _ => true

theorem PartFn.near_self (f : PartFn) : f.near f = true := by
  cases f <;> simp [PartFn.near]

/-- Compares parts by their numbers before the declarations of their datatypes. -/
def PartFn.decEqNear (f g : PartFn) : Decidable (f = g) :=
  if h : f.near g = true then instDecidableEqPartFn.decEq f g else isFalse fun e => h (e ▸ f.near_self)

@[csimp] theorem PartFn.decEq_eq_near : @instDecidableEqPartFn.decEq = @PartFn.decEqNear := by
  funext f g
  exact Subsingleton.elim _ _

/-- The part of the term `x`. -/
def PartFn.at : PartFn → SmtTerm → SmtTerm
  | .tester s d i, x => .Apply (.DtTester s d i) x
  | .sel s d i j, x => .Apply (.DtSel s d i j) x
  | .call n T, x => .Apply (.UConst n T) x
  | .isEmpty T, x => .eq x (.set_empty T)
  | .choose T, x => .map_diff x (.set_empty T)
  | .rest T, x => .set_minus x (.set_singleton (.map_diff x (.set_empty T)))
  | .gt n, x => .gt x (.Numeral n)
  | .geq n, x => .geq x (.Numeral n)
  | .lt n, x => .lt x (.Numeral n)
  | .leq n, x => .leq x (.Numeral n)

/-- Terms of equal values have parts of equal values. -/
theorem PartFn.at_congr (p : PartFn) {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M a = __smtx_model_eval M b) :
    __smtx_model_eval M (p.at a) = __smtx_model_eval M (p.at b) := by
  cases p <;> simp only [PartFn.at, __smtx_model_eval, h]

/-- The parts that the term names outside of binders, each with the term that it is a part of. -/
def partsIn : SmtTerm → List (PartFn × SmtTerm)
  | .eq a b =>
    (match b with | .set_empty T => [(.isEmpty T, a)] | _ => []) ++ (partsIn a ++ partsIn b)
  | .map_diff a b =>
    (match b with | .set_empty T => [(.choose T, a)] | _ => []) ++ (partsIn a ++ partsIn b)
  | .set_minus a b =>
    (match b with
      | .set_singleton (.map_diff a' (.set_empty T)) => if a = a' then [(.rest T, a)] else []
      | _ => []) ++ (partsIn a ++ partsIn b)
  | .gt a (.Numeral n) => (.gt n, a) :: partsIn a
  | .geq a (.Numeral n) => (.geq n, a) :: partsIn a
  | .lt a (.Numeral n) => (.lt n, a) :: partsIn a
  | .leq a (.Numeral n) => (.leq n, a) :: partsIn a
  | .or a b | .and a b | .imp a b | .lt a b | .leq a b | .gt a b | .geq a b
  | .plus a b | .neg a b | .mult a b | .set_member a b | .set_union a b | .set_inter a b =>
    partsIn a ++ partsIn b
  | .not a | .uneg a | .set_singleton a => partsIn a
  | .ite c a b => partsIn c ++ partsIn a ++ partsIn b
  | .Apply (.DtTester s d i) x => (.tester s d i, x) :: partsIn x
  | .Apply (.DtSel s d i j) x => (.sel s d i j, x) :: partsIn x
  | .Apply (.UConst n T) x => (.call n T, x) :: partsIn x
  | .Apply f x => partsIn f ++ partsIn x
  | _ => []

/-- Whether terms of the type are compared as a whole, and not by arithmetic nor as formulas. -/
def wholeTy : SmtType → Bool
  | .Bool | .Int | .Real | .BitVec _ | .RegLan | .None => false
  | _ => true

/-- Whether the term `x` is `t`, or a part of a part of it. -/
def isPartOf (t : SmtTerm) : SmtTerm → Bool
  | .Apply f x => t == .Apply f x || isPartOf t f || isPartOf t x
  | .map_diff x y => t == .map_diff x y || isPartOf t x
  | .set_minus x y => t == .set_minus x y || isPartOf t x
  | x => t == x

/-- Whether what holds of the parts of the sets isn't said by parts of others: the empty set and unions. -/
def isBuiltSet : SmtTerm → Bool
  | .set_empty _ | .set_union _ _ => true
  | _ => false

/-- Whether the term is the element that a set is unfolded with. -/
def isChosen : SmtTerm → Bool
  | .map_diff _ (.set_empty _) => true
  | _ => false

/-- The equalities in the Boolean term of terms that aren't numbers nor formulas (`wholeTy`), or are of an
element that a set is unfolded with, but those with
the sets of `isBuiltSet`, and those of a term with a part of it, such as of a set and the rest of it: parts of
one side would be parts of parts of the other without end. -/
def dataEqsIn : SmtTerm → List (SmtTerm × SmtTerm)
  | .or a b | .and a b | .imp a b => dataEqsIn a ++ dataEqsIn b
  | .not a => dataEqsIn a
  | .ite c a b => dataEqsIn c ++ dataEqsIn a ++ dataEqsIn b
  | .eq a b => match __smtx_typeof a with
    | .Bool => dataEqsIn a ++ dataEqsIn b
    | T => if (wholeTy T || isChosen a || isChosen b) && !isBuiltSet a && !isBuiltSet b && !isPartOf a b && !isPartOf b a then [(a, b)] else []
  | _ => []

/-- The parts of terms, by the terms. -/
abbrev PartTab := @Std.HashMap SmtTerm (List PartFn) smtBEq _

/-- The table with the part `f` of `x`, and whether it is a new one. -/
def addPart (T : PartTab × Bool) (f : PartFn) (x : SmtTerm) : PartTab × Bool :=
  let fs := T.1.getD x []
  if fs.contains f then T else (T.1.insert x (f :: fs), true)

/-- The equalities of terms that were found. -/
abbrev EqSet := @Std.HashSet (SmtTerm × SmtTerm) (@instBEqProd _ _ smtBEq smtBEq) _

/-- For the equalities `es`, which are the elements of `S`, and the parts `T`: the parts of a side
of an equality, with the two sides, at most `n` parts deep, and no deeper once there are 1000: where an
equality connects a value of a recursive datatype with one inside of another, the parts have no end. -/
def sharedParts : Nat → List (SmtTerm × SmtTerm) → EqSet → PartTab → List (PartFn × SmtTerm × SmtTerm)
  | 0, _, _, _ => []
  | n + 1, es, S, T =>
    let new := es.flatMap fun (a, b) =>
      let fs := T.getD a []
      (fs ++ (T.getD b []).filter (!fs.contains ·)).map fun f => (f, a, b)
    -- asked first, since the tables of many new parts take long to make
    if n = 0 ∨ 1000 ≤ new.length then new else
    let (T', more) := new.foldl (fun T (f, a, b) => addPart (addPart T f a) f b) (T, false)
    let (es', S') := new.foldl (init := ([], S)) fun (es, S) (f, a, b) =>
      if wholeTy (__smtx_typeof (f.at a)) || isChosen (f.at a) then
        let e := (f.at a, f.at b)
        if S.contains e then (es, S) else (e :: es, S.insert e)
      else (es, S)
    if !more ∧ es'.isEmpty then new else sharedParts n (es ++ es') S' T'

/-- What the equalities in the clauses `C` say of the parts of their sides that the clauses name. -/
def partClauses (C : List SmtTerm) : List SmtTerm :=
  let (es, S) := (C.flatMap dataEqsIn).foldl (init := (([], ∅) : List (SmtTerm × SmtTerm) × EqSet))
    fun (es, S) e => if S.contains e then (es, S) else (e :: es, S.insert e)
  if es.isEmpty then [] else
  let T := (C.flatMap partsIn).foldl (fun T (f, x) => addPart T f x) ((∅, false) : PartTab × Bool)
  ((sharedParts 8 es S T.1).filterMap fun (f, a, b) =>
    (notSame a b).map fun G => Inox.TypedTerms.orAll G (.eq (f.at a) (f.at b))).filter fun c =>
      decide (__smtx_typeof c = .Bool)

/-- Whether the clause of `partClauses` is of the fields of two datatypes, which linear arithmetic reads
where they are numbers. What holds of the elements that two sets are unfolded with follows from the parts
that compare these. -/
def ofField : SmtTerm → Bool
  | .or _ b => ofField b
  | .eq (.Apply (.DtSel _ _ _ _) _) _ => true
  | _ => false

/-- The clauses of `partClauses` hold in every model. -/
theorem partClauses_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (C : List SmtTerm) :
    ∀ c ∈ partClauses C, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold partClauses at hc
  simp only at hc
  split at hc
  · cases hc
  obtain ⟨hc, hb⟩ := List.mem_filter.mp hc
  rw [decide_eq_true_eq] at hb
  obtain ⟨⟨f, a, b⟩, -, hc⟩ := List.mem_filterMap.mp hc
  obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.mp hc
  refine Inox.TypedTerms.orAll_true hty hw hb ((notSame_ok hty hw hG).imp_right fun he => ?_)
  rw [__smtx_model_eval, f.at_congr he]
  exact Inox.Fresh.eval_eq_self _

end Inox.Certify
