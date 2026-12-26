/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Cpc.SmtSyntax
public import Cpc.SmtEval
public import Cpc.LogosTerm

@[expose] public section

/-!
# Equality of terms, by their pointers first

The derived equality of terms compares two terms node by node, with the names and the declarations
of the datatypes that they mention. The terms that a check compares are mostly the same objects, or
differ in a part and share the others: `termEq` compares the pointers of the parts first, at every
node. It replaces the derived one in the code compiled after it (`decEq_eq_termEq`).
-/

namespace Inox.FastTerms

open Smtm

/-- The equality of two terms, by their pointers first. -/
@[inline] def ptrTerm (a b : SmtTerm) (k : Unit → Decidable (a = b)) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b k

/-- The equality of `t` and `u`, whose parts are `a` and `c`, and `b` and `d`. -/
@[inline] def eqBoth {α β γ : Type} {a b : α} {c d : β} {t u : γ} (h : t = u ↔ a = b ∧ c = d)
    (p : Decidable (a = b)) (q : Unit → Decidable (c = d)) : Decidable (t = u) :=
  match p with
  | isFalse hp => isFalse fun e => hp (h.mp e).1
  | isTrue hp => match q () with
    | isFalse hq => isFalse fun e => hq (h.mp e).2
    | isTrue hq => isTrue (h.mpr ⟨hp, hq⟩)

/-- The equality of names, character by character. -/
def nameEq : (s t : SmtEval.native_String) → Decidable (s = t)
  | [], [] => isTrue rfl
  | a :: s, b :: t => eqBoth (by simp) (Nat.decEq a b) fun _ => nameEq s t
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)

/-- The equality of two names, by their pointers first. -/
@[inline] def ptrName (a b : SmtEval.native_String) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => nameEq a b

mutual
/-- The equality of types, which compares the pointers of their parts first. -/
def tyEq : (T U : SmtType) → Decidable (T = U)
  | .None, .None | .Bool, .Bool | .Int, .Int | .Real, .Real | .RegLan, .RegLan | .Char, .Char => isTrue rfl
  | .Map A B, .Map A' B' => eqBoth (by simp)
      (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) A A' fun _ => tyEq A A')
      fun _ => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) B B' fun _ => tyEq B B'
  | .FunType A B, .FunType A' B' => eqBoth (by simp)
      (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) A A' fun _ => tyEq A A')
      fun _ => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) B B' fun _ => tyEq B B'
  | .Set A, .Set B =>
    match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) A B fun _ => tyEq A B with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse fun e => h (by simpa using e)
  | .Datatype s d, .Datatype s' d' => eqBoth (by simp) (ptrName s s')
      fun _ => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) d d' fun _ => declEq d d'
  | .TypeRef s, .TypeRef s' =>
    match ptrName s s' with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse fun e => h (by simpa using e)
  | T, U => if h : T.ctorIdx = U.ctorIdx then instDecidableEqSmtType T U else isFalse fun e => h (by rw [e])

/-- The equality of the fields of constructors, which compares the pointers of their parts first. -/
def consEq : (c d : SmtDatatypeCons) → Decidable (c = d)
  | .unit, .unit => isTrue rfl
  | .cons T c, .cons U d => eqBoth (by simp)
      (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) T U fun _ => tyEq T U) fun _ => consEq c d
  | .unit, .cons _ _ => isFalse (by simp)
  | .cons _ _, .unit => isFalse (by simp)

/-- The equality of datatypes, which compares the pointers of their parts first. -/
def dtEq : (c d : SmtDatatype) → Decidable (c = d)
  | .null, .null => isTrue rfl
  | .sum c d, .sum c' d' => eqBoth (by simp) (consEq c c') fun _ => dtEq d d'
  | .null, .sum _ _ => isFalse (by simp)
  | .sum _ _, .null => isFalse (by simp)

/-- The equality of declarations, which compares the pointers of their parts first. -/
def declEq : (c d : SmtDatatypeDecl) → Decidable (c = d)
  | .nil, .nil => isTrue rfl
  | .cons s c d, .cons s' c' d' => eqBoth (by simp) (ptrName s s')
      fun _ => eqBoth (t := (c, d)) (u := (c', d')) (by simp) (dtEq c c')
      fun _ => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) d d' fun _ => declEq d d'
  | .nil, .cons _ _ _ => isFalse (by simp)
  | .cons _ _ _, .nil => isFalse (by simp)
end

@[csimp] theorem decEq_eq_tyEq : @instDecidableEqSmtType = @tyEq := by
  funext T U
  exact Subsingleton.elim _ _

@[csimp] theorem decEq_eq_declEq : @instDecidableEqSmtDatatypeDecl = @declEq := by
  funext c d
  exact Subsingleton.elim _ _

/-- The equality of two types, by their pointers first. -/
@[inline] def ptrType (a b : SmtType) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

/-- The equality of two declarations, by their pointers first. -/
@[inline] def ptrDecl (a b : SmtDatatypeDecl) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

/-- The equality of terms, which compares the pointers of their parts first. -/
def termEq : (t u : SmtTerm) → Decidable (t = u)
  | .Apply f x, .Apply g y => eqBoth (by simp) (ptrTerm f g fun _ => termEq f g)
      fun _ => ptrTerm x y fun _ => termEq x y
  | .UConst s T, .UConst s' T' => eqBoth (by simp) (ptrName s s')
      fun _ => ptrType T T'
  | .Var s T, .Var s' T' => eqBoth (by simp) (ptrName s s')
      fun _ => ptrType T T'
  | .DtCons s d i, .DtCons s' d' i' => eqBoth (a := i) (b := i') (by simp [and_comm, and_assoc]) inferInstance
      fun _ => eqBoth (t := (s, d)) (u := (s', d')) (by simp) (ptrName s s')
      fun _ => ptrDecl d d'
  | .DtTester s d i, .DtTester s' d' i' => eqBoth (a := i) (b := i') (by simp [and_comm, and_assoc]) inferInstance
      fun _ => eqBoth (t := (s, d)) (u := (s', d')) (by simp) (ptrName s s')
      fun _ => ptrDecl d d'
  | .DtSel s d i j, .DtSel s' d' i' j' => eqBoth (a := (i, j)) (b := (i', j')) (by simp [and_comm, and_assoc])
      inferInstance
      fun _ => eqBoth (t := (s, d)) (u := (s', d')) (by simp) (ptrName s s')
      fun _ => ptrDecl d d'
  | .ite c a b, .ite c' a' b' => eqBoth (by simp) (ptrTerm c c' fun _ => termEq c c')
      fun _ => eqBoth (t := (a, b)) (u := (a', b')) (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .not x, .not y => match ptrTerm x y fun _ => termEq x y with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse fun e => h (by simpa using e)
  | .or a b, .or a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .and a b, .and a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .imp a b, .imp a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .eq a b, .eq a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .plus a b, .plus a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .neg a b, .neg a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .mult a b, .mult a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .lt a b, .lt a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .leq a b, .leq a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .gt a b, .gt a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .geq a b, .geq a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .set_union a b, .set_union a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .set_inter a b, .set_inter a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .set_minus a b, .set_minus a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .set_member a b, .set_member a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .set_subset a b, .set_subset a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .select a b, .select a' b' => eqBoth (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | .set_singleton x, .set_singleton y => match ptrTerm x y fun _ => termEq x y with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse fun e => h (by simpa using e)
  | .uneg x, .uneg y => match ptrTerm x y fun _ => termEq x y with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse fun e => h (by simpa using e)
  | .store c a b, .store c' a' b' => eqBoth (by simp) (ptrTerm c c' fun _ => termEq c c')
      fun _ => eqBoth (t := (a, b)) (u := (a', b')) (by simp) (ptrTerm a a' fun _ => termEq a a')
      fun _ => ptrTerm b b' fun _ => termEq b b'
  | t, u => instDecidableEqSmtTerm t u

@[csimp] theorem decEq_eq_termEq : @instDecidableEqSmtTerm = @termEq := by
  funext t u
  exact Subsingleton.elim _ _

/-! ## The terms of Logos -/

/-- The equality of two terms of Logos, by their pointers first. -/
@[inline] def ptrEo (a b : Eo.Term) (k : Unit → Decidable (a = b)) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b k

/-- `termEq`, of the terms of Logos. -/
def eoEq : (t u : Eo.Term) → Decidable (t = u)
  | .Apply f x, .Apply g y => eqBoth (by simp) (ptrEo f g fun _ => eoEq f g)
      fun _ => ptrEo x y fun _ => eoEq x y
  | .UConst n T, .UConst n' T' => eqBoth (by simp) (inferInstance : Decidable (n = n'))
      fun _ => ptrEo T T' fun _ => eoEq T T'
  | t, u => Eo.instDecidableEqTerm t u

@[csimp] theorem eo_decEq_eq : @Eo.instDecidableEqTerm = @eoEq := by
  funext t u
  exact Subsingleton.elim _ _

/-- A hash of a term of Logos, of its top `n` levels. -/
def eoHashD : Nat → Eo.Term → UInt64
  | n + 1, .Apply f a => mixHash (mixHash 4 (eoHashD n f)) (eoHashD n a)
  | _ + 1, .UConst n _ => mixHash 5 (hash n)
  | _ + 1, .Numeral n => mixHash 2 (hash n)
  | _ + 1, .UOp o => mixHash 3 (hash o.ctorIdx)
  | _, t => hash t.ctorIdx

/-- The way to compare the terms of Logos of a table: by their pointers first. -/
@[instance_reducible] def eoBEq : BEq Eo.Term := ⟨fun a b => @decide (a = b) (ptrEo a b fun _ => eoEq a b)⟩

theorem eoBEq_iff (a b : Eo.Term) : (@BEq.beq _ eoBEq a b) = true ↔ a = b :=
  @decide_eq_true_iff (a = b) (ptrEo a b fun _ => eoEq a b)

/-- The hash of the terms of Logos of a table. -/
@[instance_reducible] def eoHashable : Hashable Eo.Term := ⟨eoHashD 8⟩

end Inox.FastTerms
