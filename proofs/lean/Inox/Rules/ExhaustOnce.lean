/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.OneObject
public import Inox.Reached.Fields
public import Inox.TypeOf
public import Inox.Certify.TermSet
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The constructors of the terms that testers are applied to, by hashing

`exhaustClauses` takes each term that a tester is applied to once. The clauses of a large certificate
apply thousands of testers, and to compare two of them compares the declarations of their datatypes.
`exhaustClausesOnce` looks them up by hashes of the whole terms, which it computes from those of their parts,
and compares the pointers of their parts first (`exhaustClauses_eq_once`).
-/

namespace Inox.Bridge

open SmtEval
open Smtm
open Inox.Semantics

/-- Equality of what `testedIn` gives, which compares pointers first. -/
@[instance_reducible] def testedBEq : BEq (native_String × SmtDatatypeDecl × SmtTerm) :=
  ⟨fun a b => @BEq.beq _ smtBEq (.Apply (.DtTester a.1 a.2.1 0) a.2.2) (.Apply (.DtTester b.1 b.2.1 0) b.2.2)⟩

theorem testedBEq_lawful : @LawfulBEq _ testedBEq := by
  let := testedBEq
  have key : ∀ a b : native_String × SmtDatatypeDecl × SmtTerm, (a == b) = true ↔ a = b := by
    intro (a, a1, a2) (b, b1, b2)
    refine (smtBEq_iff _ _).trans ?_
    simp [and_assoc]
  exact { eq_of_beq := fun h => (key _ _).mp h, rfl := (key _ _).mpr rfl }

/-- A hash of the whole term `t`, below the parts that `testedIn` reads of a few levels (`smtHash`). The terms
that testers are applied to in a large certificate mostly differ below the levels that `smtHash` reads. -/
def wholeHash : SmtTerm → UInt64
  | .Apply f x => mixHash (mixHash 40 (wholeHash f)) (wholeHash x)
  | .eq x y => mixHash (mixHash 41 (wholeHash x)) (wholeHash y)
  | .and x y => mixHash (mixHash 42 (wholeHash x)) (wholeHash y)
  | .or x y => mixHash (mixHash 43 (wholeHash x)) (wholeHash y)
  | .imp x y => mixHash (mixHash 44 (wholeHash x)) (wholeHash y)
  | .not x => mixHash 45 (wholeHash x)
  | .ite c x y => mixHash (mixHash (mixHash 46 (wholeHash c)) (wholeHash x)) (wholeHash y)
  | t => smtHash t

/-- What a tester is applied to, with the hash of the term. -/
abbrev Tested := (native_String × SmtDatatypeDecl × SmtTerm) × UInt64

/-- What testers are applied to in `t`, before `acc`, and the hash of `t`: each part of `t` is hashed once. -/
def testedWith : (t : SmtTerm) → (acc : List Tested) → List Tested × UInt64
  | .Apply (.DtTester s dd i) x, acc =>
    let r := testedWith x acc
    (((s, dd, x), r.2) :: r.1, mixHash (mixHash 40 (smtHash (.DtTester s dd i))) r.2)
  | .Apply f x, acc =>
    let b := testedWith x acc; let a := testedWith f b.1
    (a.1, mixHash (mixHash 40 a.2) b.2)
  | .and x y, acc =>
    let b := testedWith y acc; let a := testedWith x b.1
    (a.1, mixHash (mixHash 42 a.2) b.2)
  | .or x y, acc =>
    let b := testedWith y acc; let a := testedWith x b.1
    (a.1, mixHash (mixHash 43 a.2) b.2)
  | .imp x y, acc =>
    let b := testedWith y acc; let a := testedWith x b.1
    (a.1, mixHash (mixHash 44 a.2) b.2)
  | .eq x y, acc =>
    let b := testedWith y acc; let a := testedWith x b.1
    (a.1, mixHash (mixHash 41 a.2) b.2)
  | .not x, acc =>
    let a := testedWith x acc
    (a.1, mixHash 45 a.2)
  | .ite c x y, acc =>
    let b := testedWith y acc; let a := testedWith x b.1; let q := testedWith c a.1
    (q.1, mixHash (mixHash (mixHash 46 q.2) a.2) b.2)
  | t, acc => (acc, smtHash t)

theorem testedWith_eq (t : SmtTerm) (acc : List Tested) : testedWith t acc =
    ((testedIn t).map (fun a => (a, wholeHash a.2.2)) ++ acc, wholeHash t) := by
  fun_induction testedWith t acc with
  | case1 s dd i x acc r ih => simp only [r, ih, testedIn, List.map_cons, List.cons_append]; rfl
  | case2 acc f x hf b a ihx ihf =>
    simp only [a, ihf, b, ihx, testedIn, wholeHash, List.map_append, List.append_assoc]
  | case3 acc x y b a ihy ihx | case4 acc x y b a ihy ihx | case5 acc x y b a ihy ihx | case6 acc x y b a ihy ihx =>
    simp only [a, ihx, b, ihy, testedIn, wholeHash, List.map_append, List.append_assoc]
  | case7 acc x a ih => simp only [a, ih, testedIn, wholeHash]
  | case8 acc c x y b a q ihy ihx ihc =>
    simp only [q, ihc, a, ihx, b, ihy, testedIn, wholeHash, List.map_append, List.append_assoc]
  | case9 t acc h1 h2 h3 h4 h5 h6 h7 h8 =>
    have e1 : testedIn t = [] := by
      unfold testedIn
      split <;> first | rfl | exact (h1 _ _ _ _ rfl).elim | (exfalso; simp_all)
    have e2 : wholeHash t = smtHash t := by
      unfold wholeHash
      split <;> first | rfl | (exfalso; simp_all)
    rw [e1, e2]
    rfl

/-- What testers are applied to in the terms `ts`. -/
def testedAll (ts : List SmtTerm) : List Tested := ts.foldr (fun t acc => (testedWith t acc).1) []

theorem testedAll_eq : ∀ ts : List SmtTerm,
    testedAll ts = (ts.flatMap testedIn).map fun a => (a, wholeHash a.2.2)
  | [] => rfl
  | t :: ts => by
    rw [testedAll, List.foldr_cons, ← testedAll, testedWith_eq, testedAll_eq ts, List.flatMap_cons, List.map_append]

/-- The elements of `as`, each once, by their hashes: `Certify.distinctBy`, where the hashes are known. -/
def distinctTested : List Tested → Std.HashMap UInt64 (List (native_String × SmtDatatypeDecl × SmtTerm)) →
    List (native_String × SmtDatatypeDecl × SmtTerm) → List (native_String × SmtDatatypeDecl × SmtTerm)
  | [], _, out => out.reverse
  | (a, k) :: as, m, out =>
    let b := m.getD k []
    if @List.contains _ testedBEq b a then distinctTested as m out
    else distinctTested as (m.insert k (a :: b)) (a :: out)

theorem distinctTested_eq (h : native_String × SmtDatatypeDecl × SmtTerm → UInt64) : ∀ as m out,
    distinctTested (as.map fun a => (a, h a)) m out = @Certify.distinctBy _ testedBEq h as m out
  | [], _, _ => rfl
  | a :: as, m, out => by
    simp only [distinctTested, List.map_cons, Certify.distinctBy, distinctTested_eq h as]

/-- `exhaustClauses`, by hashes of the whole terms that testers are applied to, so that only terms that are
mostly equal are compared. The equal parts of the terms are made the same in memory first, where comparing
them takes no time. -/
def exhaustClausesOnce (D : List Data) (ts : List SmtTerm) : List SmtTerm :=
  let p := oneObject (D, ts)
  let D := p.1; let ts := p.2
  (distinctTested (testedAll ts) ∅ []).filterMap fun (s, dd, x) =>
    match D.find? fun d => decide (nm d.name = s ∧ d.decl = dd) with
    | some d =>
      if __smtx_typeof x = .Datatype s dd then some (exhaustOr s dd x (List.range d.ctors.length))
      else none
    | none => none

@[csimp] theorem exhaustClauses_eq_once : @exhaustClauses = @exhaustClausesOnce := by
  funext D ts
  have e : (fun a b => @BEq.beq (native_String × SmtDatatypeDecl × SmtTerm) testedBEq a b) = fun a b => a == b := by
    funext a b
    rw [Bool.eq_iff_iff, @beq_iff_eq _ testedBEq testedBEq_lawful, beq_iff_eq]
  have h := @Certify.distinctBy_eq _ testedBEq testedBEq_lawful (fun a => wholeHash a.2.2) (ts.flatMap testedIn) ∅ []
    fun a => by simp
  rw [e] at h
  simp only [exhaustClausesOnce, oneObject_eq]
  rw [testedAll_eq, distinctTested_eq, h]
  rfl

end Inox.Bridge
