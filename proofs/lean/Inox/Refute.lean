/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Instances
public import Inox.LinArith
public import Inox.TypeTab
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
# Entailment by refutation, on numbered subterms

A fact follows from clauses when no model of the clauses makes it false. `Inox/Entailed.lean`
uses it. The subterms of the clauses are numbered once
(`Build`), each node holding its term, its connective and the numbers of its operands, and the
values that the clauses give are propagated over the numbers (`propagate`): a node whose value or
whose operand's value becomes known is read once, by the rule of its connective (`implied`). A fact
is proved by giving it the value `false` and reaching a node with both values, maybe after
splitting on the values of some nodes (`STree`, `closes`).

The table of nodes is built by functions about which nothing is proved. It is checked instead
(`nodeOk`): the term of a node is its connective applied to the terms of its operands, which are
nodes before it, and a node that is marked Boolean has the sort `Bool`. The search for the splits
is not proved either: `closes` replays the tree that it finds.

An atom is a node that no connective gives a value. Three rules give some of them one: an atom
that is decided on its own is a literal (`decided`); the tester of a constructor that is true
makes those of the other constructors of the same term false, and a comparison has the other
value than its negation (`linkVal`); and an atom with an `ite` whose condition is Boolean is a
node of its two cases, the atoms that it reduces to where the condition is true and where it is
false (`NKind.case`).
-/

namespace Inox.Refute

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend

/-- The connective of a node, with the numbers of its operands. An `atom` is any other term. -/
inductive NKind where
  | lit (b : Bool)
  | not (a : Nat)
  | and (a b : Nat)
  | or (a b : Nat)
  | imp (a b : Nat)
  | iff (a b : Nat)
  | ite (c a b : Nat)
  /-- an atom that is the atom `a` where `c` is true and the atom `b` where it is false -/
  | case (c a b : Nat)
  | atom
deriving Inhabited, BEq, Hashable

/-- A numbered subterm: its term, its connective, and whether its sort is known to be `Bool`. -/
structure Node where
  term : SmtTerm
  kind : NKind
  bool : Bool
deriving Inhabited

/-- The table of the nodes. -/
abbrev Nodes := Array Node

/-- The term of the node `i`. -/
def termAt (T : Nodes) (i : Nat) : SmtTerm :=
  match T[i]? with
  | some nd => nd.term
  | none => .None

/-- The node `i` is marked Boolean. -/
def boolAt (T : Nodes) (i : Nat) : Bool :=
  match T[i]? with
  | some nd => nd.bool
  | none => false

/-- The value of a term that needs no other to be known: a literal, an equality of a term with
itself, of two different integers or of the empty set and a set of one element, the tester of a constructor applied to a constructor, and a
comparison of two integers, or of two terms that differ by a number that is known
(`LinArith.cmpL`). -/
def decided (t : SmtTerm) : Option Bool :=
  match t with
  | .Boolean b => some b
  | .eq x y =>
    if smtBEq.beq x y then some true
    else match x, y with
      | .Numeral _, .Numeral _ => some false
      | .set_empty _, .set_singleton _ | .set_singleton _, .set_empty _ => some false
      | _, _ => LinArith.cmpL (.eq x y)
  | .Apply (.DtTester s d i) x => match testerR s d i x with
    | .Boolean b => some b
    | _ => none
  | t => match cmpR t with
    | .Boolean b => some b
    | _ => LinArith.cmpL t

theorem decided_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {t : SmtTerm}
    {b : Bool} (h : decided t = some b) : __smtx_model_eval M t = SmtValue.Boolean b := by
  unfold decided at h
  split at h
  · cases h; rfl
  · next x y =>
    split at h
    · next hxy =>
      cases h
      rw [(smtBEq_iff _ _).mp hxy]
      simp only [__smtx_model_eval, eval_eq_self]
    · next hne =>
      split at h
      · next i j =>
        cases h
        have hij : i ≠ j := fun e => hne ((smtBEq_iff _ _).mpr (by rw [e]))
        simp only [__smtx_model_eval, __smtx_model_eval_eq, native_veq]
        simp [hij]
      · cases h
        simp [__smtx_model_eval, __smtx_model_eval_set_singleton, __smtx_model_eval_eq, native_veq]
      · cases h
        simp [__smtx_model_eval, __smtx_model_eval_set_singleton, __smtx_model_eval_eq, native_veq]
      · exact LinArith.cmpL_sound hty hwf h
  · next s d i x =>
    split at h
    · next b' hb =>
      cases h
      rw [← eval_testerR hty hwf s d i x, hb]; rfl
    · cases h
  · split at h
    · next b' hb =>
      cases h
      rw [← eval_cmpR hty hwf, hb]; rfl
    · exact LinArith.cmpL_sound hty hwf h

/-- The node `nd` at the position `n` is what it says, given the terms `tm` and the marks `bl` of
the nodes before it: its term is its connective applied to the terms of its operands, which come
before it; an equality or an `ite` that is a node of that connective has Boolean operands; and if
it is marked Boolean, so are its operands, or it is an atom of the sort `Bool`. An atom with the
cases `a` and `b` of `c` reduces as `a` does where `c` is true, and as `b` does where it is false. -/
def nodeOk (tm : Nat → SmtTerm) (bl : Nat → Bool) (n : Nat) (nd : Node) : Bool :=
  match nd.term, nd.kind with
  | t, .lit b => decided t == some b && (!nd.bool || decide (__smtx_typeof t = SmtType.Bool))
  | .not x, .not a => decide (a < n) && (smtBEq.beq x (tm a) && (!nd.bool || bl a))
  | .and x y, .and a b => decide (a < n) && decide (b < n) &&
      (smtBEq.beq x (tm a) && smtBEq.beq y (tm b) && (!nd.bool || (bl a && bl b)))
  | .or x y, .or a b => decide (a < n) && decide (b < n) &&
      (smtBEq.beq x (tm a) && smtBEq.beq y (tm b) && (!nd.bool || (bl a && bl b)))
  | .imp x y, .imp a b => decide (a < n) && decide (b < n) &&
      (smtBEq.beq x (tm a) && smtBEq.beq y (tm b) && (!nd.bool || (bl a && bl b)))
  | .eq x y, .iff a b => decide (a < n) && decide (b < n) &&
      (smtBEq.beq x (tm a) && smtBEq.beq y (tm b) && (bl a && bl b))
  | .ite c x y, .ite ci a b => decide (ci < n) && decide (a < n) && decide (b < n) &&
      (smtBEq.beq c (tm ci) && smtBEq.beq x (tm a) && smtBEq.beq y (tm b) &&
        (bl ci && bl a && bl b))
  | t, .case ci a b => decide (ci < n) && decide (a < n) && decide (b < n) &&
      (bl ci && bl a && bl b) && decide (__smtx_typeof t = SmtType.Bool) &&
      (smtBEq.beq (red [(tm ci, true)] t) (red [(tm ci, true)] (tm a)) &&
        smtBEq.beq (red [(tm ci, false)] t) (red [(tm ci, false)] (tm b)))
  | t, .atom => !nd.bool || decide (__smtx_typeof t = SmtType.Bool)
  | _, _ => false

/-- Every node of the table is what it says. -/
def Wf (T : Nodes) : Prop :=
  ∀ n nd, T[n]? = some nd → nodeOk (termAt T) (boolAt T) n nd = true

/-- The nodes of `T` from the position `k` on are what they say. -/
def okFrom (T : Nodes) (k : Nat) : Bool :=
  (List.range' k (T.size - k)).all fun n => match T[n]? with
    | some nd => nodeOk (termAt T) (boolAt T) n nd
    | none => true

/-- `nodeOk`, where `isB` says which terms are Booleans. -/
def nodeOkW (isB : SmtTerm → Bool) (tm : Nat → SmtTerm) (bl : Nat → Bool) (n : Nat) (nd : Node) : Bool :=
  match nd.term, nd.kind with
  | t, .lit b => decided t == some b && (!nd.bool || isB t)
  | .not x, .not a => decide (a < n) && (smtBEq.beq x (tm a) && (!nd.bool || bl a))
  | .and x y, .and a b => decide (a < n) && decide (b < n) &&
      (smtBEq.beq x (tm a) && smtBEq.beq y (tm b) && (!nd.bool || (bl a && bl b)))
  | .or x y, .or a b => decide (a < n) && decide (b < n) &&
      (smtBEq.beq x (tm a) && smtBEq.beq y (tm b) && (!nd.bool || (bl a && bl b)))
  | .imp x y, .imp a b => decide (a < n) && decide (b < n) &&
      (smtBEq.beq x (tm a) && smtBEq.beq y (tm b) && (!nd.bool || (bl a && bl b)))
  | .eq x y, .iff a b => decide (a < n) && decide (b < n) &&
      (smtBEq.beq x (tm a) && smtBEq.beq y (tm b) && (bl a && bl b))
  | .ite c x y, .ite ci a b => decide (ci < n) && decide (a < n) && decide (b < n) &&
      (smtBEq.beq c (tm ci) && smtBEq.beq x (tm a) && smtBEq.beq y (tm b) &&
        (bl ci && bl a && bl b))
  | t, .case ci a b => decide (ci < n) && decide (a < n) && decide (b < n) &&
      (bl ci && bl a && bl b) && isB t &&
      (smtBEq.beq (red [(tm ci, true)] t) (red [(tm ci, true)] (tm a)) &&
        smtBEq.beq (red [(tm ci, false)] t) (red [(tm ci, false)] (tm b)))
  | t, .atom => !nd.bool || isB t
  | _, _ => false

/-- `okFrom`, with the types that `m` has. -/
def okWith (m : FastTerms.TyTab) (T : Nodes) (k : Nat) : Bool :=
  (List.range' k (T.size - k)).all fun n => match T[n]? with
    | some nd => nodeOkW (fun t => decide (m.typ t = SmtType.Bool)) (termAt T) (boolAt T) n nd
    | none => true

theorem okWith_eq (m : FastTerms.TyTab) (T : Nodes) (k : Nat) : okWith m T k = okFrom T k := by
  have h : (fun t => decide (m.typ t = SmtType.Bool)) = fun t => decide (__smtx_typeof t = SmtType.Bool) :=
    funext fun t => by rw [m.typ_smt]
  unfold okWith okFrom
  rw [h]
  rfl

theorem nodeOk_congr {tm tm' : Nat → SmtTerm} {bl bl' : Nat → Bool} {n : Nat}
    (htm : ∀ a, a < n → tm a = tm' a) (hbl : ∀ a, a < n → bl a = bl' a) (nd : Node) :
    nodeOk tm bl n nd = nodeOk tm' bl' n nd := by
  cases nd with | mk t k bo =>
  simp only [nodeOk]
  split <;> try rfl
  · next x a =>
    by_cases h : a < n
    · simp only [htm a h, hbl a h]
    · simp [h]
  iterate 4
    · next x y a b =>
      by_cases h : a < n
      · by_cases h' : b < n
        · simp only [htm a h, hbl a h, htm b h', hbl b h']
        · simp [h']
      · simp [h]
  all_goals
    rename_i ci a b
    by_cases h0 : ci < n
    · by_cases h : a < n
      · by_cases h' : b < n
        · simp only [htm a h, hbl a h, htm b h', hbl b h', htm ci h0, hbl ci h0]
        · simp [h']
      · simp [h]
    · simp [h0]

theorem termAt_append {T X : Nodes} {a : Nat} (h : a < T.size) :
    termAt (T ++ X) a = termAt T a := by
  simp only [termAt, Array.getElem?_append_left h]

theorem boolAt_append {T X : Nodes} {a : Nat} (h : a < T.size) :
    boolAt (T ++ X) a = boolAt T a := by
  simp only [boolAt, Array.getElem?_append_left h]

/-- A table that is extended stays well formed if its new nodes are what they say. -/
theorem wf_append {T X : Nodes} (hT : Wf T) (hX : okFrom (T ++ X) T.size = true) :
    Wf (T ++ X) := by
  intro n nd hn
  by_cases h : n < T.size
  · rw [Array.getElem?_append_left h] at hn
    rw [← hT n nd hn]
    exact nodeOk_congr (fun a ha => termAt_append (Nat.lt_trans ha h))
      (fun a ha => boolAt_append (Nat.lt_trans ha h)) nd
  · have hlt : n < (T ++ X).size := by
      rcases Nat.lt_or_ge n (T ++ X).size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at hn; cases hn
    simp only [okFrom, List.all_eq_true, List.mem_range'_1] at hX
    have := hX n ⟨Nat.le_of_not_lt h, by omega⟩
    rw [hn] at this
    exact this

theorem wf_empty : Wf #[] := by
  intro n nd hn
  simp at hn

/-- A table all of whose nodes are what they say is well formed. -/
theorem wf_of_ok {T : Nodes} (h : okFrom T 0 = true) : Wf T := by
  have := wf_append (T := #[]) (X := T) wf_empty (by simpa using h)
  simpa using this

/-! ## The sorts of the nodes marked Boolean -/

theorem typeof_not_bool {x : SmtTerm} (h : __smtx_typeof x = SmtType.Bool) :
    __smtx_typeof (SmtTerm.not x) = SmtType.Bool := by
  simp [__smtx_typeof, native_ite, native_Teq, h]

theorem typeof_and_bool {x y : SmtTerm} (hx : __smtx_typeof x = SmtType.Bool)
    (hy : __smtx_typeof y = SmtType.Bool) : __smtx_typeof (SmtTerm.and x y) = SmtType.Bool := by
  simp [__smtx_typeof, native_ite, native_Teq, hx, hy]

theorem typeof_or_bool {x y : SmtTerm} (hx : __smtx_typeof x = SmtType.Bool)
    (hy : __smtx_typeof y = SmtType.Bool) : __smtx_typeof (SmtTerm.or x y) = SmtType.Bool := by
  simp [__smtx_typeof, native_ite, native_Teq, hx, hy]

theorem typeof_imp_bool {x y : SmtTerm} (hx : __smtx_typeof x = SmtType.Bool)
    (hy : __smtx_typeof y = SmtType.Bool) : __smtx_typeof (SmtTerm.imp x y) = SmtType.Bool := by
  simp [__smtx_typeof, native_ite, native_Teq, hx, hy]

/-- A node marked Boolean has the sort `Bool`. -/
theorem bool_typeof {T : Nodes} (hT : Wf T) : ∀ n, boolAt T n = true →
    __smtx_typeof (termAt T n) = SmtType.Bool := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hb
    unfold boolAt at hb
    split at hb
    · next nd hn =>
      have hok := hT n nd hn
      have ht : termAt T n = nd.term := by simp [termAt, hn]
      rw [ht]
      cases nd with | mk t k bo =>
      simp only at hb
      subst hb
      simp only [nodeOk] at hok ⊢
      split at hok
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_or] at hok
        exact hok.2
      · next x a =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_or] at hok
        rw [(smtBEq_iff _ _).mp hok.2.1]
        exact typeof_not_bool (ih a hok.1 hok.2.2)
      · next x y a b =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_or] at hok
        rw [(smtBEq_iff _ _).mp hok.2.1.1, (smtBEq_iff _ _).mp hok.2.1.2]
        exact typeof_and_bool (ih a hok.1.1 hok.2.2.1) (ih b hok.1.2 hok.2.2.2)
      · next x y a b =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_or] at hok
        rw [(smtBEq_iff _ _).mp hok.2.1.1, (smtBEq_iff _ _).mp hok.2.1.2]
        exact typeof_or_bool (ih a hok.1.1 hok.2.2.1) (ih b hok.1.2 hok.2.2.2)
      · next x y a b =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_or] at hok
        rw [(smtBEq_iff _ _).mp hok.2.1.1, (smtBEq_iff _ _).mp hok.2.1.2]
        exact typeof_imp_bool (ih a hok.1.1 hok.2.2.1) (ih b hok.1.2 hok.2.2.2)
      · next x y a b =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rw [(smtBEq_iff _ _).mp hok.2.1.1, (smtBEq_iff _ _).mp hok.2.1.2]
        have hx := ih a hok.1.1 hok.2.2.1
        have hy := ih b hok.1.2 hok.2.2.2
        simp [__smtx_typeof, __smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq, hx, hy]
      · next c x y ci a b =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rw [(smtBEq_iff _ _).mp hok.2.1.1.1, (smtBEq_iff _ _).mp hok.2.1.1.2,
          (smtBEq_iff _ _).mp hok.2.1.2]
        have hc := ih ci hok.1.1.1 hok.2.2.1.1
        have hx := ih a hok.1.1.2 hok.2.2.1.2
        have hy := ih b hok.1.2 hok.2.2.2
        simp [__smtx_typeof, __smtx_typeof_ite, native_ite, native_Teq, hc, hx, hy]
      · next ci a b =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        exact hok.1.2
      · next t =>
        simpa using hok
      · cases hok
    · cases hb

/-! ## The rules of the connectives, on values

Each rule takes the values that a node and its operands have, if any, and gives the values that
they must then have. It doesn't look for contradictions: a value that it gives to a node that has
the other one is found when it is assigned. -/

/-- The value `v`, if there is one, is `b`. -/
def agree (v : Option Bool) (b : Bool) : Bool :=
  match v with
  | none => true
  | some b' => b' == b

def rNot (vn vx : Option Bool) : Option Bool × Option Bool :=
  (vx.map (!·), vn.map (!·))

def rAnd (vn vx vy : Option Bool) : Option Bool × Option Bool × Option Bool :=
  (match vx, vy with
    | some false, _ => some false
    | _, some false => some false
    | some true, some true => some true
    | _, _ => none,
   match vn, vy with
    | some true, _ => some true
    | some false, some true => some false
    | _, _ => none,
   match vn, vx with
    | some true, _ => some true
    | some false, some true => some false
    | _, _ => none)

def rOr (vn vx vy : Option Bool) : Option Bool × Option Bool × Option Bool :=
  (match vx, vy with
    | some true, _ => some true
    | _, some true => some true
    | some false, some false => some false
    | _, _ => none,
   match vn, vy with
    | some false, _ => some false
    | some true, some false => some true
    | _, _ => none,
   match vn, vx with
    | some false, _ => some false
    | some true, some false => some true
    | _, _ => none)

def rImp (vn vx vy : Option Bool) : Option Bool × Option Bool × Option Bool :=
  (match vx, vy with
    | some false, _ => some true
    | _, some true => some true
    | some true, some false => some false
    | _, _ => none,
   match vn, vy with
    | some false, _ => some true
    | some true, some false => some false
    | _, _ => none,
   match vn, vx with
    | some false, _ => some false
    | some true, some true => some true
    | _, _ => none)

def rIff (vn vx vy : Option Bool) : Option Bool × Option Bool × Option Bool :=
  (match vx, vy with
    | some x, some y => some (x == y)
    | _, _ => none,
   match vn, vy with
    | some n, some y => some (n == y)
    | _, _ => none,
   match vn, vx with
    | some n, some x => some (n == x)
    | _, _ => none)

def rIte (vn vc va vb : Option Bool) :
    Option Bool × Option Bool × Option Bool × Option Bool :=
  (match vc with
    | some true => va
    | some false => vb
    | none => if va == vb then va else none,
   match vn, va, vb with
    | some n, some a, some b => if a != n then some false else if b != n then some true else none
    | some n, some a, none => if a != n then some false else none
    | some n, none, some b => if b != n then some true else none
    | _, _, _ => none,
   match vc, vn, vb with
    | some true, vn, _ => vn
    | none, some n, some b => if b != n then some n else none
    | _, _, _ => none,
   match vc, vn, va with
    | some false, vn, _ => vn
    | none, some n, some a => if a != n then some n else none
    | _, _, _ => none)

theorem rNot_sound : ∀ (vn vx : Option Bool) (bx : Bool), agree vn (!bx) = true →
    agree vx bx = true →
    agree (rNot vn vx).1 (!bx) = true ∧ agree (rNot vn vx).2 bx = true := by
  intro vn vx bx
  rcases vn with _ | _ | _ <;> rcases vx with _ | _ | _ <;> cases bx <;> decide

theorem rAnd_sound : ∀ (vn vx vy : Option Bool) (bx «by» : Bool), agree vn (bx && «by») = true →
    agree vx bx = true → agree vy «by» = true →
    agree (rAnd vn vx vy).1 (bx && «by») = true ∧ agree (rAnd vn vx vy).2.1 bx = true ∧
      agree (rAnd vn vx vy).2.2 «by» = true := by
  intro vn vx vy bx b2
  rcases vn with _ | _ | _ <;> rcases vx with _ | _ | _ <;> rcases vy with _ | _ | _ <;>
    cases bx <;> cases b2 <;> decide

theorem rOr_sound : ∀ (vn vx vy : Option Bool) (bx «by» : Bool), agree vn (bx || «by») = true →
    agree vx bx = true → agree vy «by» = true →
    agree (rOr vn vx vy).1 (bx || «by») = true ∧ agree (rOr vn vx vy).2.1 bx = true ∧
      agree (rOr vn vx vy).2.2 «by» = true := by
  intro vn vx vy bx b2
  rcases vn with _ | _ | _ <;> rcases vx with _ | _ | _ <;> rcases vy with _ | _ | _ <;>
    cases bx <;> cases b2 <;> decide

theorem rImp_sound : ∀ (vn vx vy : Option Bool) (bx «by» : Bool),
    agree vn (!bx || «by») = true → agree vx bx = true → agree vy «by» = true →
    agree (rImp vn vx vy).1 (!bx || «by») = true ∧ agree (rImp vn vx vy).2.1 bx = true ∧
      agree (rImp vn vx vy).2.2 «by» = true := by
  intro vn vx vy bx b2
  rcases vn with _ | _ | _ <;> rcases vx with _ | _ | _ <;> rcases vy with _ | _ | _ <;>
    cases bx <;> cases b2 <;> decide

theorem rIff_sound : ∀ (vn vx vy : Option Bool) (bx «by» : Bool),
    agree vn (bx == «by») = true → agree vx bx = true → agree vy «by» = true →
    agree (rIff vn vx vy).1 (bx == «by») = true ∧ agree (rIff vn vx vy).2.1 bx = true ∧
      agree (rIff vn vx vy).2.2 «by» = true := by
  intro vn vx vy bx b2
  rcases vn with _ | _ | _ <;> rcases vx with _ | _ | _ <;> rcases vy with _ | _ | _ <;>
    cases bx <;> cases b2 <;> decide

theorem rIte_sound : ∀ (vn vc va vb : Option Bool) (bc ba bb : Bool),
    agree vn (if bc then ba else bb) = true → agree vc bc = true → agree va ba = true →
    agree vb bb = true →
    agree (rIte vn vc va vb).1 (if bc then ba else bb) = true ∧
      agree (rIte vn vc va vb).2.1 bc = true ∧ agree (rIte vn vc va vb).2.2.1 ba = true ∧
      agree (rIte vn vc va vb).2.2.2 bb = true := by
  intro vn vc va vb bc ba bb
  rcases vn with _ | _ | _ <;> rcases vc with _ | _ | _ <;> rcases va with _ | _ | _ <;>
    rcases vb with _ | _ | _ <;> cases bc <;> cases ba <;> cases bb <;> decide

/-! ## The rules, on nodes -/

/-- The values of the nodes: `none` where a node has none yet. -/
abbrev Vals := Array (Option Bool)

/-- The value of the node `i`, if it has one. -/
def valAt (V : Vals) (i : Nat) : Option Bool :=
  match V[i]? with
  | some v => v
  | none => none

/-- The values among `l`. -/
def outs (l : List (Nat × Option Bool)) : List (Nat × Bool) :=
  l.filterMap fun p => p.2.map fun b => (p.1, b)

/-- The values that the rule of the node `n` gives it and its operands, from those that they have:
none unless its operands are marked Boolean. -/
def implied (T : Nodes) (V : Vals) (n : Nat) : List (Nat × Bool) :=
  match T[n]? with
  | none => []
  | some nd => match nd.kind with
    | .lit b => [(n, b)]
    | .not a =>
      if boolAt T a then
        let r := rNot (valAt V n) (valAt V a)
        outs [(n, r.1), (a, r.2)]
      else []
    | .and a b =>
      if boolAt T a && boolAt T b then
        let r := rAnd (valAt V n) (valAt V a) (valAt V b)
        outs [(n, r.1), (a, r.2.1), (b, r.2.2)]
      else []
    | .or a b =>
      if boolAt T a && boolAt T b then
        let r := rOr (valAt V n) (valAt V a) (valAt V b)
        outs [(n, r.1), (a, r.2.1), (b, r.2.2)]
      else []
    | .imp a b =>
      if boolAt T a && boolAt T b then
        let r := rImp (valAt V n) (valAt V a) (valAt V b)
        outs [(n, r.1), (a, r.2.1), (b, r.2.2)]
      else []
    | .iff a b =>
      let r := rIff (valAt V n) (valAt V a) (valAt V b)
      outs [(n, r.1), (a, r.2.1), (b, r.2.2)]
    | .ite c a b =>
      let r := rIte (valAt V n) (valAt V c) (valAt V a) (valAt V b)
      outs [(n, r.1), (c, r.2.1), (a, r.2.2.1), (b, r.2.2.2)]
    | .case c a b =>
      let r := rIte (valAt V n) (valAt V c) (valAt V a) (valAt V b)
      outs [(n, r.1), (c, r.2.1), (a, r.2.2.1), (b, r.2.2.2)]
    | .atom => []

/-- The nodes that have a value have it in the model `M`. -/
def SoundV (M : SmtModel) (T : Nodes) (V : Vals) : Prop :=
  ∀ i b, valAt V i = some b → __smtx_model_eval M (termAt T i) = SmtValue.Boolean b

theorem agree_of {M : SmtModel} {T : Nodes} {V : Vals} (hV : SoundV M T V) {i : Nat} {b : Bool}
    (h : __smtx_model_eval M (termAt T i) = SmtValue.Boolean b) : agree (valAt V i) b = true := by
  unfold agree
  split
  · rfl
  · next b' hb' =>
    have := hV i b' hb'
    rw [h] at this
    cases this
    simp

theorem outs_sound {M : SmtModel} {T : Nodes} {l : List (Nat × Option Bool)}
    (h : ∀ q ∈ l, ∃ b, __smtx_model_eval M (termAt T q.1) = SmtValue.Boolean b ∧
      agree q.2 b = true) :
    ∀ p ∈ outs l, __smtx_model_eval M (termAt T p.1) = SmtValue.Boolean p.2 := by
  intro p hp
  simp only [outs, List.mem_filterMap, Option.map_eq_some_iff] at hp
  obtain ⟨q, hq, b', hb', rfl⟩ := hp
  obtain ⟨b, hb, hag⟩ := h q hq
  rw [hb', agree] at hag
  simp only [beq_iff_eq] at hag
  subst hag
  exact hb

/-- The values that a rule gives hold in the models where the values it reads do. -/
theorem implied_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Nodes}
    (hT : Wf T) {V : Vals} (hV : SoundV M T V) (n : Nat) :
    ∀ p ∈ implied T V n, __smtx_model_eval M (termAt T p.1) = SmtValue.Boolean p.2 := by
  unfold implied
  split
  · intro p hp; cases hp
  · next nd hn =>
    have hok := hT n nd hn
    have ht : termAt T n = nd.term := by simp [termAt, hn]
    have evb : ∀ a, boolAt T a = true →
        ∃ b, __smtx_model_eval M (termAt T a) = SmtValue.Boolean b :=
      fun a ha => eval_bool hty hwf (bool_typeof hT a ha)
    cases nd with | mk t k bo =>
    simp only at ht ⊢
    cases k with
    | lit b =>
      dsimp only
      simp only [nodeOk, Bool.and_eq_true, beq_iff_eq] at hok
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      rw [ht]; exact decided_sound hty hwf hok.1
    | not a =>
      dsimp only
      cases t <;> simp only [nodeOk, Bool.false_eq_true] at hok
      rename_i x
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hx := (smtBEq_iff _ _).mp hok.2.1
      split
      · next ha =>
        obtain ⟨bx, hbx⟩ := evb a ha
        have hn' : __smtx_model_eval M (termAt T n) = SmtValue.Boolean (!bx) := by
          rw [ht, hx]; simp only [__smtx_model_eval, hbx]; cases bx <;> rfl
        have r := rNot_sound (valAt V n) (valAt V a) bx (agree_of hV hn') (agree_of hV hbx)
        apply outs_sound
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨_, hn', r.1⟩
        · exact ⟨_, hbx, r.2⟩
      · intro p hp; cases hp
    | and a b =>
      dsimp only
      cases t <;> simp only [nodeOk, Bool.false_eq_true] at hok
      rename_i x y
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hx := (smtBEq_iff _ _).mp hok.2.1.1
      have hy := (smtBEq_iff _ _).mp hok.2.1.2
      split
      · next hab =>
        simp only [Bool.and_eq_true] at hab
        obtain ⟨bx, hbx⟩ := evb a hab.1
        obtain ⟨b2, hb2⟩ := evb b hab.2
        have hn' : __smtx_model_eval M (termAt T n) = SmtValue.Boolean (bx && b2) := by
          rw [ht, hx, hy]; simp only [__smtx_model_eval, hbx, hb2]; cases bx <;> cases b2 <;> rfl
        have r := rAnd_sound (valAt V n) (valAt V a) (valAt V b) bx b2 (agree_of hV hn')
          (agree_of hV hbx) (agree_of hV hb2)
        apply outs_sound
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨_, hn', r.1⟩
        · exact ⟨_, hbx, r.2.1⟩
        · exact ⟨_, hb2, r.2.2⟩
      · intro p hp; cases hp
    | or a b =>
      dsimp only
      cases t <;> simp only [nodeOk, Bool.false_eq_true] at hok
      rename_i x y
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hx := (smtBEq_iff _ _).mp hok.2.1.1
      have hy := (smtBEq_iff _ _).mp hok.2.1.2
      split
      · next hab =>
        simp only [Bool.and_eq_true] at hab
        obtain ⟨bx, hbx⟩ := evb a hab.1
        obtain ⟨b2, hb2⟩ := evb b hab.2
        have hn' : __smtx_model_eval M (termAt T n) = SmtValue.Boolean (bx || b2) := by
          rw [ht, hx, hy]; simp only [__smtx_model_eval, hbx, hb2]; cases bx <;> cases b2 <;> rfl
        have r := rOr_sound (valAt V n) (valAt V a) (valAt V b) bx b2 (agree_of hV hn')
          (agree_of hV hbx) (agree_of hV hb2)
        apply outs_sound
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨_, hn', r.1⟩
        · exact ⟨_, hbx, r.2.1⟩
        · exact ⟨_, hb2, r.2.2⟩
      · intro p hp; cases hp
    | imp a b =>
      dsimp only
      cases t <;> simp only [nodeOk, Bool.false_eq_true] at hok
      rename_i x y
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hx := (smtBEq_iff _ _).mp hok.2.1.1
      have hy := (smtBEq_iff _ _).mp hok.2.1.2
      split
      · next hab =>
        simp only [Bool.and_eq_true] at hab
        obtain ⟨bx, hbx⟩ := evb a hab.1
        obtain ⟨b2, hb2⟩ := evb b hab.2
        have hn' : __smtx_model_eval M (termAt T n) = SmtValue.Boolean (!bx || b2) := by
          rw [ht, hx, hy]; simp only [__smtx_model_eval, hbx, hb2]; cases bx <;> cases b2 <;> rfl
        have r := rImp_sound (valAt V n) (valAt V a) (valAt V b) bx b2 (agree_of hV hn')
          (agree_of hV hbx) (agree_of hV hb2)
        apply outs_sound
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨_, hn', r.1⟩
        · exact ⟨_, hbx, r.2.1⟩
        · exact ⟨_, hb2, r.2.2⟩
      · intro p hp; cases hp
    | iff a b =>
      dsimp only
      cases t <;> simp only [nodeOk, Bool.false_eq_true] at hok
      rename_i x y
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hx := (smtBEq_iff _ _).mp hok.2.1.1
      have hy := (smtBEq_iff _ _).mp hok.2.1.2
      obtain ⟨bx, hbx⟩ := evb a hok.2.2.1
      obtain ⟨b2, hb2⟩ := evb b hok.2.2.2
      have hn' : __smtx_model_eval M (termAt T n) = SmtValue.Boolean (bx == b2) := by
        rw [ht, hx, hy]; simp only [__smtx_model_eval, hbx, hb2]
        cases bx <;> cases b2 <;> simp [__smtx_model_eval_eq, native_veq]
      have r := rIff_sound (valAt V n) (valAt V a) (valAt V b) bx b2 (agree_of hV hn')
        (agree_of hV hbx) (agree_of hV hb2)
      apply outs_sound
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨_, hn', r.1⟩
      · exact ⟨_, hbx, r.2.1⟩
      · exact ⟨_, hb2, r.2.2⟩
    | ite c a b =>
      dsimp only
      cases t <;> simp only [nodeOk, Bool.false_eq_true] at hok
      rename_i c' x y
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hc := (smtBEq_iff _ _).mp hok.2.1.1.1
      have hx := (smtBEq_iff _ _).mp hok.2.1.1.2
      have hy := (smtBEq_iff _ _).mp hok.2.1.2
      obtain ⟨bc, hbc⟩ := evb c hok.2.2.1.1
      obtain ⟨bx, hbx⟩ := evb a hok.2.2.1.2
      obtain ⟨b2, hb2⟩ := evb b hok.2.2.2
      have hn' : __smtx_model_eval M (termAt T n) =
          SmtValue.Boolean (if bc then bx else b2) := by
        rw [ht, hc, hx, hy]; simp only [__smtx_model_eval, hbc, hbx, hb2]
        cases bc <;> rfl
      have r := rIte_sound (valAt V n) (valAt V c) (valAt V a) (valAt V b) bc bx b2
        (agree_of hV hn') (agree_of hV hbc) (agree_of hV hbx) (agree_of hV hb2)
      apply outs_sound
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨_, hn', r.1⟩
      · exact ⟨_, hbc, r.2.1⟩
      · exact ⟨_, hbx, r.2.2.1⟩
      · exact ⟨_, hb2, r.2.2.2⟩
    | case c a b =>
      dsimp only
      simp only [nodeOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨_, hbl⟩, _⟩, hra, hrb⟩ := hok
      obtain ⟨bc, hbc⟩ := evb c hbl.1.1
      obtain ⟨bx, hbx⟩ := evb a hbl.1.2
      obtain ⟨b2, hb2⟩ := evb b hbl.2
      have hn' : __smtx_model_eval M (termAt T n) =
          SmtValue.Boolean (if bc then bx else b2) := by
        rw [ht]
        have hK : KSound M [(termAt T c, bc)] := fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact hbc
        cases bc
        · rw [← eval_red hty hwf hK t, (smtBEq_iff _ _).mp hrb, eval_red hty hwf hK, hb2]; rfl
        · rw [← eval_red hty hwf hK t, (smtBEq_iff _ _).mp hra, eval_red hty hwf hK, hbx]; rfl
      have r := rIte_sound (valAt V n) (valAt V c) (valAt V a) (valAt V b) bc bx b2
        (agree_of hV hn') (agree_of hV hbc) (agree_of hV hbx) (agree_of hV hb2)
      apply outs_sound
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨_, hn', r.1⟩
      · exact ⟨_, hbc, r.2.1⟩
      · exact ⟨_, hbx, r.2.2.1⟩
      · exact ⟨_, hb2, r.2.2.2⟩
    | atom => dsimp only; intro p hp; cases hp

/-! ## Propagation -/

/-- The values of the nodes, the nodes that got one and whose rules are still to be read, and
whether a node got both values. -/
structure PState where
  V : Vals
  q : List Nat
  bad : Bool

/-- `s` where the node `i` has the value `b`: contradictory if it had the other one. -/
def PState.assign (s : PState) (i : Nat) (b : Bool) : PState :=
  -- the fields are taken out first, so that the array is updated in place
  match s with
  | ⟨V, q, bad⟩ => match V[i]? with
    | some none => ⟨V.setIfInBounds i (some b), i :: q, bad⟩
    | some (some b') => if b' == b then ⟨V, q, bad⟩ else ⟨V, q, true⟩
    | none => ⟨V, q, bad⟩

/-- The values of `s` hold in `M`, and no node got both. -/
def SoundS (M : SmtModel) (T : Nodes) (s : PState) : Prop :=
  SoundV M T s.V ∧ s.bad = false

theorem valAt_set {V : Vals} {i j : Nat} {b b' : Bool}
    (h : valAt (V.setIfInBounds i (some b)) j = some b') : (j = i ∧ b' = b) ∨ valAt V j = some b' := by
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < V.size
    · simp [valAt, hi] at h
      exact .inl ⟨rfl, h.symm⟩
    · rw [valAt, Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)] at h
      cases h
  · right
    simpa [valAt, Array.getElem?_setIfInBounds_ne hij] using h

theorem assign_sound {M : SmtModel} {T : Nodes} {s : PState} (hs : SoundS M T s) {i : Nat}
    {b : Bool} (h : __smtx_model_eval M (termAt T i) = SmtValue.Boolean b) :
    SoundS M T (s.assign i b) := by
  obtain ⟨V, q, bad⟩ := s
  simp only [PState.assign]
  split
  · refine ⟨fun j b' hj => ?_, hs.2⟩
    rcases valAt_set hj with ⟨rfl, rfl⟩ | hj'
    · exact h
    · exact hs.1 j b' hj'
  · next b' hb' =>
    split
    · exact hs
    · next hne =>
      have := hs.1 i b' (by simp [valAt, hb'])
      rw [h] at this
      cases this
      simp at hne
  · exact hs

/-- `s` with each of the values `l`. -/
def PState.assignAll (s : PState) (l : List (Nat × Bool)) : PState :=
  l.foldl (fun s p => s.assign p.1 p.2) s

theorem assignAll_sound {M : SmtModel} {T : Nodes} : ∀ (l : List (Nat × Bool)) {s : PState},
    SoundS M T s → (∀ p ∈ l, __smtx_model_eval M (termAt T p.1) = SmtValue.Boolean p.2) →
    SoundS M T (s.assignAll l)
  | [], _, hs, _ => hs
  | p :: l, _, hs, hl =>
    assignAll_sound l (assign_sound hs (hl p (List.mem_cons_self ..)))
      (fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-- `s` with the values that the rule of the node `m` gives. -/
def PState.visit (T : Nodes) (s : PState) (m : Nat) : PState :=
  s.assignAll (implied T s.V m)

/-- `s` with the value `b` of the node `i` where `o` is `some b`, and `s` otherwise. -/
@[inline] def PState.assignO (s : PState) (i : Nat) : Option Bool → PState
  | some b => s.assign i b
  | none => s

/-- `PState.visit`, assigning the values that the rule gives as it reads them, without making
their list (`visitF_eq`). -/
def PState.visitF (T : Nodes) (s : PState) (n : Nat) : PState :=
  match T[n]? with
  | none => s
  | some nd => match nd.kind with
    | .lit b => s.assign n b
    | .not a =>
      if boolAt T a then
        let r := rNot (valAt s.V n) (valAt s.V a)
        (s.assignO n r.1).assignO a r.2
      else s
    | .and a b =>
      if boolAt T a && boolAt T b then
        let r := rAnd (valAt s.V n) (valAt s.V a) (valAt s.V b)
        ((s.assignO n r.1).assignO a r.2.1).assignO b r.2.2
      else s
    | .or a b =>
      if boolAt T a && boolAt T b then
        let r := rOr (valAt s.V n) (valAt s.V a) (valAt s.V b)
        ((s.assignO n r.1).assignO a r.2.1).assignO b r.2.2
      else s
    | .imp a b =>
      if boolAt T a && boolAt T b then
        let r := rImp (valAt s.V n) (valAt s.V a) (valAt s.V b)
        ((s.assignO n r.1).assignO a r.2.1).assignO b r.2.2
      else s
    | .iff a b =>
      let r := rIff (valAt s.V n) (valAt s.V a) (valAt s.V b)
      ((s.assignO n r.1).assignO a r.2.1).assignO b r.2.2
    | .ite c a b =>
      let r := rIte (valAt s.V n) (valAt s.V c) (valAt s.V a) (valAt s.V b)
      (((s.assignO n r.1).assignO c r.2.1).assignO a r.2.2.1).assignO b r.2.2.2
    | .case c a b =>
      let r := rIte (valAt s.V n) (valAt s.V c) (valAt s.V a) (valAt s.V b)
      (((s.assignO n r.1).assignO c r.2.1).assignO a r.2.2.1).assignO b r.2.2.2
    | .atom => s

theorem assignAll_outs (s : PState) :
    ∀ l : List (Nat × Option Bool), s.assignAll (outs l) = l.foldl (fun s p => s.assignO p.1 p.2) s
  | [] => rfl
  | (i, none) :: l => by
    simp only [outs, List.filterMap_cons, Option.map_none, List.foldl_cons, PState.assignO]
    exact assignAll_outs s l
  | (i, some b) :: l => by
    simp only [outs, List.filterMap_cons, Option.map_some, List.foldl_cons, PState.assignO]
    exact assignAll_outs (s.assign i b) l

theorem visitF_eq (T : Nodes) (s : PState) (n : Nat) : s.visitF T n = s.visit T n := by
  unfold PState.visitF PState.visit implied
  split
  · rfl
  · split <;> (try split) <;> (try rw [assignAll_outs]) <;>
      simp only [PState.assignAll, List.foldl_cons, List.foldl_nil]

@[csimp] theorem visit_eq_F : @PState.visit = @PState.visitF := by
  funext T s n
  exact (visitF_eq T s n).symm

theorem visit_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Nodes}
    (hT : Wf T) {s : PState} (hs : SoundS M T s) (m : Nat) : SoundS M T (s.visit T m) :=
  assignAll_sound _ hs (implied_sound hty hwf hT hs.1 m)

theorem visits_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Nodes}
    (hT : Wf T) : ∀ (l : List Nat) {s : PState}, SoundS M T s →
    SoundS M T (l.foldl (PState.visit T) s)
  | [], _, hs => hs
  | m :: l, _, hs => visits_sound hty hwf hT l (visit_sound hty hwf hT hs m)

/-- The value of `t'` where `t` has the value `b`, if `t` tells it: `false` for the tester of
another constructor of the same term than `t`, which is true, the other value for the comparison
that is the negation of `t`, and the same one for the equality `t` the other way round. -/
def linkVal (t t' : SmtTerm) (b : Bool) : Option Bool :=
  match t, t' with
  | .Apply (.DtTester s d i) x, .Apply (.DtTester s' d' j) x' =>
    if b && decide (i ≠ j) && decide (s = s') &&
      @decide (d = d') (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) d d' fun _ => inferInstance) && smtBEq.beq x x'
    then some false else none
  | .lt x y, .geq x' y' | .geq x y, .lt x' y' | .leq x y, .gt x' y' | .gt x y, .leq x' y' =>
    if smtBEq.beq x x' && smtBEq.beq y y' then some (!b) else none
  | .eq x y, .eq x' y' => if smtBEq.beq x y' && smtBEq.beq y x' then some b else none
  | _, _ => none

theorem model_eval_eq_comm (u v : SmtValue) :
    __smtx_model_eval_eq u v = __smtx_model_eval_eq v u := by
  by_cases hr : ∃ r1 r2, u = .RegLan r1 ∧ v = .RegLan r2
  · obtain ⟨r1, r2, rfl, rfl⟩ := hr
    simp only [__smtx_model_eval_eq]
    split <;> split
    · rfl
    · next h1 h2 => exact False.elim (h2 fun s hs => (h1 s hs).symm)
    · next h1 h2 => exact False.elim (h1 fun s hs => (h2 s hs).symm)
    · rfl
  · cases u <;> cases v
    all_goals first
      | exact False.elim (hr ⟨_, _, rfl, rfl⟩)
      | (unfold __smtx_model_eval_eq; simp only [native_veq, eq_comm])

theorem lt_geq {vx vy : SmtValue} {b : Bool}
    (h : __smtx_model_eval_lt vx vy = SmtValue.Boolean b) :
    __smtx_model_eval_geq vx vy = SmtValue.Boolean (!b) := by
  unfold __smtx_model_eval_geq
  cases vx <;> cases vy <;>
    simp only [__smtx_model_eval_lt, __smtx_model_eval_leq, SmtValue.Boolean.injEq,
      reduceCtorEq] at h ⊢
  all_goals
    subst h
    simp only [native_zlt, native_zleq, native_rlt, native_rleq]
    rw [← decide_not]
    exact decide_eq_decide.mpr not_lt.symm

theorem geq_lt {vx vy : SmtValue} {b : Bool}
    (h : __smtx_model_eval_geq vx vy = SmtValue.Boolean b) :
    __smtx_model_eval_lt vx vy = SmtValue.Boolean (!b) := by
  unfold __smtx_model_eval_geq at h
  cases vx <;> cases vy <;>
    simp only [__smtx_model_eval_lt, __smtx_model_eval_leq, SmtValue.Boolean.injEq,
      reduceCtorEq] at h ⊢
  all_goals
    subst h
    simp only [native_zlt, native_zleq, native_rlt, native_rleq]
    rw [← decide_not]
    exact decide_eq_decide.mpr not_le.symm

theorem linkVal_sound {M : SmtModel} {t t' : SmtTerm} {b b' : Bool}
    (h : linkVal t t' b = some b')
    (ht : __smtx_model_eval M t = SmtValue.Boolean b) :
    __smtx_model_eval M t' = SmtValue.Boolean b' := by
  unfold linkVal at h
  split at h
  · next s d i x s' d' j x' =>
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨hb, hij⟩, hs⟩, hd⟩, hx⟩ := hc
      have hx' := (smtBEq_iff _ _).mp hx
      subst hs hd hx' hb
      exact eval_otherTester (K := [(.Apply (.DtTester s d i) x, true)])
        (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact ht)
        (by simp [otherTester, hij])
    · cases h
  iterate 4
    · split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true] at hc
        have hx := (smtBEq_iff _ _).mp hc.1
        have hy := (smtBEq_iff _ _).mp hc.2
        subst hx hy
        simp only [__smtx_model_eval] at ht ⊢
        first
          | exact lt_geq ht
          | exact geq_lt ht
      · cases h
  · split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true] at hc
      have hx := (smtBEq_iff _ _).mp hc.1
      have hy := (smtBEq_iff _ _).mp hc.2
      subst hx hy
      simp only [__smtx_model_eval] at ht ⊢
      rw [model_eval_eq_comm]
      exact ht
    · cases h
  · cases h

/-- For each node, the nodes that it is an operand of (`P`), and those that its value may tell
the value of (`X`): the testers of the same term, the negation of a comparison, and the equality
the other way round. Nothing is
assumed of them: they tell propagation which rules to read. -/
structure Adj where
  P : Array (List Nat)
  X : Array (List Nat)

/-- The values that the node `n` tells of the nodes `X[n]` (`linkVal`). -/
def exclVals (T : Nodes) (X : Array (List Nat)) (V : Vals) (n : Nat) : List (Nat × Bool) :=
  match valAt V n with
  | some b => (X.getD n []).filterMap fun m =>
      (linkVal (termAt T n) (termAt T m) b).map fun b' => (m, b')
  | none => []

theorem exclVals_sound {M : SmtModel} {T : Nodes} {V : Vals} (hV : SoundV M T V)
    (X : Array (List Nat)) (n : Nat) :
    ∀ p ∈ exclVals T X V n, __smtx_model_eval M (termAt T p.1) = SmtValue.Boolean p.2 := by
  intro p hp
  unfold exclVals at hp
  split at hp
  · next b hn =>
    simp only [List.mem_filterMap] at hp
    obtain ⟨m, _, hm⟩ := hp
    cases hl : linkVal (termAt T n) (termAt T m) b with
    | none => simp [hl] at hm
    | some b' =>
      simp only [hl, Option.map_some, Option.some.injEq] at hm
      rw [← hm]
      exact linkVal_sound hl (hV n b hn)
  · cases hp

/-- `s` with the values that the rules of the node `n` and of the nodes `P[n]`, which it is an
operand of, give, and those that it tells of other nodes. -/
def PState.step (T : Nodes) (P : Adj) (s : PState) (n : Nat) : PState :=
  match P.X.getD n [] with
  | [] => (n :: P.P.getD n []).foldl (PState.visit T) s
  | _ =>
    let s := (n :: P.P.getD n []).foldl (PState.visit T) s
    s.assignAll (exclVals T P.X s.V n)

theorem step_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Nodes}
    (hT : Wf T) (P : Adj) {s : PState} (hs : SoundS M T s) (n : Nat) :
    SoundS M T (s.step T P n) := by
  unfold PState.step
  split
  · exact visits_sound hty hwf hT _ hs
  · exact assignAll_sound _ (visits_sound hty hwf hT _ hs)
      (exclVals_sound (visits_sound hty hwf hT _ hs).1 _ _)

/-- `s.assignAll (exclVals T X s.V n)`, assigning the values as it reads them. -/
def PState.exclAssign (T : Nodes) (X : Array (List Nat)) (s : PState) (n : Nat) : PState :=
  match valAt s.V n with
  | some b => (X.getD n []).foldl (fun s m => s.assignO m (linkVal (termAt T n) (termAt T m) b)) s
  | none => s

theorem exclAssign_eq (T : Nodes) (X : Array (List Nat)) (s : PState) (n : Nat) :
    s.exclAssign T X n = s.assignAll (exclVals T X s.V n) := by
  unfold PState.exclAssign exclVals
  split
  · next b _ =>
    rw [show (X.getD n []).filterMap (fun m =>
          (linkVal (termAt T n) (termAt T m) b).map fun b' => (m, b')) =
        outs ((X.getD n []).map fun m => (m, linkVal (termAt T n) (termAt T m) b)) by
      simp only [outs, List.filterMap_map]; rfl,
      assignAll_outs, List.foldl_map]
  · rfl

/-- `PState.step`, assigning the values that the rules give as it reads them (`stepF_eq`). -/
def PState.stepF (T : Nodes) (P : Adj) (s : PState) (n : Nat) : PState :=
  match P.X.getD n [] with
  | [] => (P.P.getD n []).foldl (PState.visitF T) (s.visitF T n)
  | _ =>
    let s := (P.P.getD n []).foldl (PState.visitF T) (s.visitF T n)
    s.exclAssign T P.X n

theorem stepF_eq (T : Nodes) (P : Adj) (s : PState) (n : Nat) : s.stepF T P n = s.step T P n := by
  have hv : PState.visitF T = PState.visit T := by
    funext s n; exact visitF_eq T s n
  unfold PState.stepF PState.step
  split <;> simp only [hv, exclAssign_eq, List.foldl_cons]

@[csimp] theorem step_eq_F : @PState.step = @PState.stepF := by
  funext T P s n
  exact (stepF_eq T P s n).symm

/-- The rules of the nodes that got a value are read until none is left, a node got both values,
or `fuel` nodes were read. -/
def propagate (T : Nodes) (P : Adj) : Nat → PState → PState
  | 0, s => s
  | fuel + 1, s =>
    if s.bad then s
    else match s.q with
      | [] => s
      | n :: q => propagate T P fuel (PState.step T P { s with q := q } n)

theorem propagate_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Nodes}
    (hT : Wf T) (P : Adj) : ∀ (fuel : Nat) {s : PState}, SoundS M T s →
    SoundS M T (propagate T P fuel s)
  | 0, _, hs => hs
  | fuel + 1, s, hs => by
    unfold propagate
    split
    · exact hs
    · split
      · exact hs
      · next n q _ =>
        exact propagate_sound hty hwf hT P fuel
          (step_sound hty hwf hT P (s := { s with q := q }) ⟨hs.1, hs.2⟩ n)

/-! ## Splits -/

/-- Splits on the values of nodes: at a leaf, a node has both values. -/
inductive STree where
  | leaf
  | split (a : Nat) (l r : STree)
deriving Inhabited

/-- Under each value of each node that `t` splits on, propagation gives a node both values. -/
def closes (T : Nodes) (P : Adj) (fuel : Nat) : STree → PState → Bool
  | .leaf, s => s.bad
  | .split a l r, s => s.bad || (boolAt T a &&
      closes T P fuel l (propagate T P fuel (s.assign a true)) &&
      closes T P fuel r (propagate T P fuel (s.assign a false)))

/-- No model has the values of a state that `closes` accepts. -/
theorem closes_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Nodes}
    (hT : Wf T) (P : Adj) (fuel : Nat) : ∀ (t : STree) {s : PState},
    SoundS M T s → closes T P fuel t s = true → False
  | .leaf, s, hs, h => by
    simp only [closes] at h
    rw [hs.2] at h
    cases h
  | .split a l r, s, hs, h => by
    simp only [closes, hs.2, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨b, hb⟩ := eval_bool hty hwf (bool_typeof hT a h.1.1)
    cases b
    · exact closes_sound hty hwf hT P fuel r
        (propagate_sound hty hwf hT P fuel (assign_sound hs hb)) h.2
    · exact closes_sound hty hwf hT P fuel l
        (propagate_sound hty hwf hT P fuel (assign_sound hs hb)) h.1.2

/-- The node `f` is Boolean, and `closes` accepts `t` once it has the value `false`. -/
def refutes (T : Nodes) (P : Adj) (fuel : Nat) (s : PState) (f : Nat) (t : STree) :
    Bool :=
  boolAt T f && closes T P fuel t (propagate T P fuel (s.assign f false))

/-- A node that `refutes` accepts is true in the models that have the values of the state. -/
theorem refutes_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Nodes}
    (hT : Wf T) {P : Adj} {fuel : Nat} {s : PState} (hs : SoundS M T s) {f : Nat}
    {t : STree} (h : refutes T P fuel s f t = true) :
    __smtx_model_eval M (termAt T f) = SmtValue.Boolean true := by
  simp only [refutes, Bool.and_eq_true] at h
  obtain ⟨b, hb⟩ := eval_bool hty hwf (bool_typeof hT f h.1)
  cases b
  · exact (closes_sound hty hwf hT P fuel t
      (propagate_sound hty hwf hT P fuel (assign_sound hs hb)) h.2).elim
  · exact hb

/-- `propagate`, with the nodes that it read before `tr`: with those that are left to read, they
are the nodes that got a value, when the nodes to read are those that just got one. -/
def propagateT (T : Nodes) (P : Adj) : Nat → PState → List Nat → PState × List Nat
  | 0, s, tr => (s, tr)
  | fuel + 1, s, tr =>
    if s.bad then (s, tr)
    else match s with
      | ⟨V, [], bad⟩ => (⟨V, [], bad⟩, tr)
      | ⟨V, n :: q, bad⟩ => propagateT T P fuel (PState.step T P ⟨V, q, bad⟩ n) (n :: tr)

/-- `s` without the values of the nodes `tr` and of those that are left to read: the state that
`propagateT` started from, before the split that gave the first of them its value. -/
def PState.undo (s : PState) (tr : List Nat) : PState :=
  match s with
  | ⟨V, q, _⟩ =>
    ⟨q.foldl (fun V n => V.setIfInBounds n none) (tr.foldl (fun V n => V.setIfInBounds n none) V),
      [], false⟩

/-- `search`, with the state it was given back where it finds a tree: the values that a split
gives are taken back after it, so that the values are updated in place and not copied at each
split. -/
def searchT (T : Nodes) (P : Adj) (fuel : Nat) :
    List Nat → PState → Nat → Option STree × Nat × PState
  | [], s, bud => (if s.bad then some .leaf else none, bud, s)
  | a :: dec, s, bud =>
    if s.bad then (some .leaf, bud, s)
    else if (valAt s.V a).isSome then searchT T P fuel dec s bud
    else if bud = 0 then (none, 0, s)
    else
      match propagateT T P fuel (s.assign a false) [] with
      | (s1, tr) =>
        match searchT T P fuel dec s1 (bud - 1) with
        | (none, b, s1) => (none, b, s1)
        | (some tf, b, s1) =>
          match propagateT T P fuel ((s1.undo tr).assign a true) [] with
          | (s2, tr2) =>
            match searchT T P fuel dec s2 b with
            | (none, b, s2) => (none, b, s2)
            | (some tt, b, s2) => (some (.split a tt tf), b, s2.undo tr2)

/-- A tree of splits on the nodes `dec` that `closes` accepts from `s`, if the search finds one
within `bud` splits: each node that has no value is split on, its value `false` first, until a
node has both values. The search stops where every node of `dec` has a value and none has both:
the tree doesn't exist then. Nothing is proved about it. -/
def search (T : Nodes) (P : Adj) (fuel : Nat) (dec : List Nat) (s : PState) (bud : Nat) :
    Option STree × Nat :=
  let r := searchT T P fuel dec s bud
  (r.1, r.2.1)

/-! ## Building the table -/

/-- The table, with the numbers of its nodes by connective and operands, and of its atoms by
term. -/
structure Build where
  nodes : Nodes
  keys : Std.HashMap NKind Nat
  atoms : @Std.HashMap SmtTerm Nat smtBEq _
  /-- the testers of each term, and for each node, those that its value may tell the value of:
  the other testers of the same term, the negation of a comparison, and the equality the other way
  round -/
  testers : @Std.HashMap SmtTerm (List Nat) smtBEq _
  excl : Array (List Nat)
  /-- the types of the atoms and of their subterms -/
  tys : FastTerms.TyTab := ∅
  /-- the objects for the subterms -/
  shared : FastTerms.Shared := {}
  /-- the nodes of the terms that are connectives -/
  seen : @Std.HashMap SmtTerm Nat smtBEq _ := @Std.HashMap.emptyWithCapacity _ _ smtBEq _ 8

/-- Whether `t` is a Boolean term, with the table that has its type. -/
@[inline] def Build.isBool (B : Build) (t : SmtTerm) : Build × Bool :=
  let m := B.tys
  let B := { B with tys := ∅ }
  let m := m.fill t
  let b := decide (m.typ t = SmtType.Bool)
  ({ B with tys := m }, b)

/-- The number of the node of the connective `k`, which is added if the table doesn't have it. -/
def Build.inner (B : Build) (t : SmtTerm) (k : NKind) (bo : Bool) : Build × Nat :=
  match B.keys[k]? with
  | some i => ({ B with seen := B.seen.insert t i }, i)
  | none =>
    -- the size is read first, so that nothing else has the array where a node is added
    let n := B.nodes.size
    ({ B with nodes := B.nodes.push ⟨t, k, bo⟩, keys := B.keys.insert k n, seen := B.seen.insert t n }, n)

/-- The number of the atom `t`, which is added if the table doesn't have it: as a literal if its
value is `decided`. -/
def Build.atom (B : Build) (t : SmtTerm) : Build × Nat :=
  match B.atoms[t]? with
  | some i => (B, i)
  | none =>
    let k := match decided t with
      | some b => NKind.lit b
      | none => NKind.atom
    let n := B.nodes.size
    let (B, b) := B.isBool t
    let B := { B with nodes := B.nodes.push ⟨t, k, b⟩,
                      atoms := B.atoms.insert t n }
    let link := fun (B : Build) (os : List Nat) =>
      let E := os.foldl (fun E o => E.modify o (n :: ·))
        (B.excl ++ Array.replicate (n + 1 - B.excl.size) [])
      { B with excl := E.modify n (fun _ => os) }
    let neg := fun (B : Build) (t' : SmtTerm) => match B.atoms[t']? with
      | some j => (link B [j], n)
      | none => (B, n)
    match k, t with
    | .atom, .Apply (.DtTester _ _ _) x =>
      let os := B.testers.getD x []
      (link { B with testers := B.testers.insert x (n :: os) } os, n)
    | .atom, .lt x y => neg B (.geq x y)
    | .atom, .geq x y => neg B (.lt x y)
    | .atom, .leq x y => neg B (.gt x y)
    | .atom, .gt x y => neg B (.leq x y)
    | .atom, .eq x y => neg B (.eq y x)
    | _, _ => (B, n)

/-- The condition of an `ite` in `t` that the reduction reaches. -/
def iteCond : SmtTerm → Option SmtTerm
  | .ite c _ _ => some c
  | .Apply f x => (iteCond f).orElse fun _ => iteCond x
  | .eq x y => (iteCond x).orElse fun _ => iteCond y
  | .not x => iteCond x
  | .and x y | .or x y | .imp x y => (iteCond x).orElse fun _ => iteCond y
  | _ => none

/-- The number of the atom `t`: if it has an `ite` whose condition `c` is Boolean, and `lift`
allows, it is added with its cases, the atoms that it reduces to where `c` is true and where it
is false, which `add` adds with one less of `lift`. -/
def Build.atomL (add : Nat → Build → SmtTerm → Build × Nat) (lift : Nat) (B : Build)
    (t : SmtTerm) : Build × Nat :=
  match B.atoms[t]? with
  | some i => (B, i)
  | none =>
    let (B, b) := B.isBool t
    match lift, (if (decided t).isNone && b then iteCond t else none) with
    | lift + 1, some c =>
      let ta := red [(c, true)] t
      if smtBEq.beq ta t then B.atom t else
      let rc := add (lift + 1) B c
      if !boolAt rc.1.nodes rc.2 then rc.1.atom t else
      let ra := add lift rc.1 ta
      let rb := add lift ra.1 (red [(c, false)] t)
      -- what `nodeOk` asks of the node, so that the table stays valid
      if boolAt rb.1.nodes ra.2 && boolAt rb.1.nodes rb.2 &&
          smtBEq.beq ta (red [(termAt rb.1.nodes rc.2, true)] (termAt rb.1.nodes ra.2)) &&
          smtBEq.beq (red [(termAt rb.1.nodes rc.2, false)] t)
            (red [(termAt rb.1.nodes rc.2, false)] (termAt rb.1.nodes rb.2)) then
        match rb.1.atoms[t]? with
        | some i => (rb.1, i)
        | none =>
          let n := rb.1.nodes.size
          ({ rb.1 with nodes := rb.1.nodes.push ⟨t, .case rc.2 ra.2 rb.2, true⟩,
                       atoms := rb.1.atoms.insert t n }, n)
      else rb.1.atom t
    | _, _ => B.atom t

/-- The number of the node of `t`, with the table that has it and those of its subterms, to the
depth `fuel`: a term below it is an atom. -/
def Build.addF (lift : Nat) : Nat → Build → SmtTerm → Build × Nat
  | 0, B, t => B.atom t
  | fuel + 1, B, t =>
    match B.seen[t]? with
    | some i => (B, i)
    | none =>
    match t with
    | .Boolean b => B.inner t (.lit b) true
    | .not x =>
      let r := addF lift fuel B x
      r.1.inner t (.not r.2) (boolAt r.1.nodes r.2)
    | .and x y =>
      let r := addF lift fuel B x
      let r' := addF lift fuel r.1 y
      r'.1.inner t (.and r.2 r'.2) (boolAt r'.1.nodes r.2 && boolAt r'.1.nodes r'.2)
    | .or x y =>
      let r := addF lift fuel B x
      let r' := addF lift fuel r.1 y
      r'.1.inner t (.or r.2 r'.2) (boolAt r'.1.nodes r.2 && boolAt r'.1.nodes r'.2)
    | .imp x y =>
      let r := addF lift fuel B x
      let r' := addF lift fuel r.1 y
      r'.1.inner t (.imp r.2 r'.2) (boolAt r'.1.nodes r.2 && boolAt r'.1.nodes r'.2)
    | .eq x y =>
      let r := addF lift fuel B x
      let r' := addF lift fuel r.1 y
      if boolAt r'.1.nodes r.2 && boolAt r'.1.nodes r'.2 && r.2 != r'.2 then
        r'.1.inner t (.iff r.2 r'.2) true
      else r'.1.atomL (fun l B t => addF l fuel B t) lift t
    | .ite c x y =>
      let rc := addF lift fuel B c
      let r := addF lift fuel rc.1 x
      let r' := addF lift fuel r.1 y
      if boolAt r'.1.nodes rc.2 && boolAt r'.1.nodes r.2 && boolAt r'.1.nodes r'.2 then
        r'.1.inner t (.ite rc.2 r.2 r'.2) true
      else r'.1.atomL (fun l B t => addF l fuel B t) lift t
    | _ => B.atomL (fun l B t => addF l fuel B t) lift t

/-- The number of the node of `t`, with the table that has it and those of its subterms. An
atom is added with its cases to three `ite`s deep. -/
def Build.add (B : Build) (t : SmtTerm) : Build × Nat :=
  let S := B.shared
  let B := { B with shared := {} }
  let (S, t) := S.term t
  Build.addF 3 (1 <<< 62) { B with shared := S } t

/-- The numbers of the nodes of the terms `ts`, with the table that has them. -/
def Build.addAll (B : Build) : List SmtTerm → Build × List Nat
  | [] => (B, [])
  | t :: ts =>
    let r := B.add t
    let r' := r.1.addAll ts
    (r'.1, r.2 :: r'.2)

/-- `Build.addAll`, of terms whose parts are shared. -/
def Build.addShared (B : Build) (ts : List SmtTerm) : Build × List Nat :=
  let r := ts.foldl (fun (r : Build × List Nat) t =>
    let a := Build.addF 3 (1 <<< 62) r.1 t
    (a.1, a.2 :: r.2)) (B, [])
  (r.1, r.2.reverse)

/-- The operands of a node. -/
def NKind.kids : NKind → List Nat
  | .not a => [a]
  | .and a b | .or a b | .imp a b | .iff a b => [a, b]
  | .ite c a b | .case c a b => [c, a, b]
  | _ => []

/-- `P`, with the nodes of `T` from the position `k` on among the nodes that their operands are
operands of. -/
def addParents (T : Nodes) (k : Nat) (P : Array (List Nat)) : Array (List Nat) :=
  (List.range' k (T.size - k)).foldl (fun P n => match T[n]? with
    | some nd => nd.kind.kids.foldl (fun P a => P.modify a (n :: ·)) P
    | none => P) (P ++ Array.replicate (T.size - P.size) [])

/-- The nodes that the search splits on: the atoms marked Boolean. -/
def decisions (T : Nodes) : List Nat :=
  (List.range T.size).filter fun i => match T[i]? with
    | some ⟨_, .atom, true⟩ => true
    | _ => false

/-- The nodes that propagation may read: each is read at most once per value that a node gets. -/
def fuelOf (T : Nodes) : Nat := 4 * T.size + 16

/-- `s` with the values `b` of the nodes `i` of `l` whose terms are the terms `t`. -/
def assignRoots (T : Nodes) (s : PState) (l : List (Nat × SmtTerm × Bool)) : PState :=
  l.foldl (fun s r => if smtBEq.beq (termAt T r.1) r.2.1 then s.assign r.1 r.2.2 else s) s

theorem assignRoots_sound {M : SmtModel} {T : Nodes} : ∀ (l : List (Nat × SmtTerm × Bool))
    {s : PState}, SoundS M T s → (∀ r ∈ l, __smtx_model_eval M r.2.1 = SmtValue.Boolean r.2.2) →
    SoundS M T (assignRoots T s l)
  | [], _, hs, _ => hs
  | r :: l, s, hs, hl => by
    have ih := fun (s' : PState) (hs' : SoundS M T s') =>
      assignRoots_sound l hs' (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    simp only [assignRoots, List.foldl_cons]
    split
    · next hr =>
      refine ih _ (assign_sound hs ?_)
      rw [(smtBEq_iff _ _).mp hr]
      exact hl r (List.mem_cons_self ..)
    · exact ih _ hs

/-- The table of the subterms of clauses and literals, with the values that they give its nodes. -/
structure RCache where
  B : Build
  P : Adj
  s : PState
  /-- the nodes of the table are what they say -/
  ok : Bool

/-- The cache of the table `B`, where `ids` are the numbers of the nodes of the literals `lits`. -/
def mkCache (B : Build) (ids : List Nat) (lits : List (SmtTerm × Bool)) : RCache :=
  let P : Adj := ⟨addParents B.nodes 0 #[], B.excl⟩
  { B, P
    s := propagate B.nodes P (fuelOf B.nodes)
      (assignRoots B.nodes ⟨Array.replicate B.nodes.size none, List.range B.nodes.size, false⟩
        (ids.zip lits))
    ok := okWith B.tys B.nodes 0 }

/-- The cache of the clauses `C`, which hold, and the literals `K`. -/
def refuteCache (C : List SmtTerm) (K : List (SmtTerm × Bool)) : RCache :=
  let lits := FastTerms.shareLits (C.map (fun c => (c, true)) ++ K)
  let r := Build.addShared { nodes := #[], keys := ∅, atoms := ∅, testers := ∅, excl := #[] } (lits.map (·.1))
  mkCache { r.1 with shared := .ofTypes r.1.tys } r.2 lits

/-- The values of a cache hold in the models of its clauses and literals. -/
def RCache.Sound (M : SmtModel) (c : RCache) : Prop :=
  c.ok = true → Wf c.B.nodes ∧ SoundS M c.B.nodes c.s ∧ c.s.V.size = c.B.nodes.size

theorem valAt_replicate (n i : Nat) : valAt (Array.replicate n none) i = none := by
  unfold valAt
  split
  · next v hv =>
    rw [Array.getElem?_replicate] at hv
    split at hv
    · cases hv; rfl
    · cases hv
  · rfl

theorem size_assign (s : PState) (i : Nat) (b : Bool) : (s.assign i b).V.size = s.V.size := by
  obtain ⟨V, q, bad⟩ := s
  simp only [PState.assign]
  split
  · simp
  · split <;> rfl
  · rfl

theorem size_assignAll : ∀ (l : List (Nat × Bool)) (s : PState),
    (s.assignAll l).V.size = s.V.size
  | [], _ => rfl
  | p :: l, s => by
    rw [PState.assignAll, List.foldl_cons]
    exact (size_assignAll l (s.assign p.1 p.2)).trans (size_assign s p.1 p.2)

theorem size_visits (T : Nodes) : ∀ (l : List Nat) (s : PState),
    (l.foldl (PState.visit T) s).V.size = s.V.size
  | [], _ => rfl
  | m :: l, s => by
    rw [List.foldl_cons]
    exact (size_visits T l (s.visit T m)).trans (size_assignAll _ s)

theorem size_step (T : Nodes) (P : Adj) (s : PState) (n : Nat) :
    (s.step T P n).V.size = s.V.size := by
  unfold PState.step
  split
  · exact size_visits T _ _
  · exact (size_assignAll _ _).trans (size_visits T _ _)

theorem size_propagate (T : Nodes) (P : Adj) : ∀ (fuel : Nat) (s : PState),
    (propagate T P fuel s).V.size = s.V.size
  | 0, _ => rfl
  | fuel + 1, s => by
    unfold propagate
    split
    · rfl
    · split
      · rfl
      · exact (size_propagate T P fuel _).trans (size_step T P _ _)

theorem size_assignRoots (T : Nodes) : ∀ (l : List (Nat × SmtTerm × Bool)) (s : PState),
    (assignRoots T s l).V.size = s.V.size
  | [], _ => rfl
  | r :: l, s => by
    simp only [assignRoots, List.foldl_cons]
    split
    · exact (size_assignRoots T l _).trans (size_assign s r.1 r.2.2)
    · exact size_assignRoots T l s

theorem mkCache_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) (B : Build)
    (ids : List Nat) {lits : List (SmtTerm × Bool)} (hl : KSound M lits) :
    (mkCache B ids lits).Sound M := by
  intro hok
  have hT : Wf B.nodes := wf_of_ok ((okWith_eq _ _ _).symm.trans hok)
  refine ⟨hT, propagate_sound hty hwf hT _ _ (assignRoots_sound _ ⟨fun i b h => ?_, rfl⟩
    (fun r hr => hl r.2 (List.of_mem_zip hr).2)), ?_⟩
  · rw [valAt_replicate] at h; cases h
  · simp only [mkCache]
    rw [size_propagate, size_assignRoots]
    simp

theorem refuteCache_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {C : List SmtTerm} (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) : (refuteCache C K).Sound M :=
  mkCache_sound hty hwf _ _ (by
    rw [FastTerms.shareLits_eq]
    exact kSound_append (fun p hp => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      exact hC c hc) hK)

/-- The nodes that the search splits on (`decisions`), those that the node `f` reaches through
the operands and the parents of the nodes first, nearest first, and the others after them. The
search tries them in this order before that of the table: the atoms of the clauses that `f` shares
atoms with are then split on before those of other clauses, which the search would otherwise split
on first wherever they come first in the table. Nothing is proved about it: `refutes` checks the
tree that the search finds. -/
def nearFirst (T : Nodes) (P : Adj) (f : Nat) : List Nat := Id.run do
  let mut seen := (Array.replicate T.size false).setIfInBounds f true
  let mut q : Array Nat := #[f]
  let mut i := 0
  let mut out : Array Nat := #[]
  for _ in [0:T.size] do
    if h : i < q.size then
      let n := q[i]
      i := i + 1
      if (match T[n]? with | some ⟨_, .atom, true⟩ => true | _ => false) then
        out := out.push n
      let kids := match T[n]? with
        | some nd => nd.kind.kids
        | none => []
      for m in kids ++ P.P.getD n [] do
        if !seen.getD m true then
          seen := seen.set! m true
          q := q.push m
    else break
  -- then the other nodes of `decisions T`, in their order, read in one pass
  for n in [0:T.size] do
    if !seen.getD n false && (match T[n]? with | some ⟨_, .atom, true⟩ => true | _ => false) then
      out := out.push n
  return out.toList

/-- The splits that the search may make for a fact. -/
def budgetOf (T : Nodes) : Nat := T.size + 1024

/-- The splits, at most `n`, that the search may make where each of the values that they give is read
with the terms of the nodes, which takes longer the larger the table is. -/
def leafBudgetOf (T : Nodes) (n : Nat) : Nat := min n (20000 / (T.size + 1))

/-- `s`, for a table with `k` more nodes from the position `n` on, whose rules are to be read. -/
def extState (s : PState) (n k : Nat) : PState :=
  ⟨s.V ++ Array.replicate k none, List.range' n k, s.bad⟩

theorem extState_sound {M : SmtModel} {T X : Nodes} {s : PState} (hs : SoundS M T s)
    (hsz : s.V.size = T.size) (n k : Nat) : SoundS M (T ++ X) (extState s n k) := by
  refine ⟨fun i b hi => ?_, hs.2⟩
  have hlt : i < s.V.size := by
    rcases Nat.lt_or_ge i s.V.size with h' | h'
    · exact h'
    · simp only [extState, valAt] at hi
      rw [Array.getElem?_append_right h', Array.getElem?_replicate] at hi
      by_cases hk : i - s.V.size < k <;> simp [hk] at hi
  have hi' : valAt s.V i = some b := by
    simp only [extState, valAt] at hi ⊢
    rwa [Array.getElem?_append_left hlt] at hi
  rw [termAt_append (hsz ▸ hlt)]
  exact hs.1 i b hi'

/-- The literals of the nodes that have a value in `V` and none in `V0`. -/
def litsFrom (T : Nodes) (V0 V : Vals) : List (SmtTerm × Bool) :=
  (List.range V.size).filterMap fun i => match valAt V0 i with
    | some _ => none
    | none => (valAt V i).map fun b => (termAt T i, b)

theorem litsFrom_sound {M : SmtModel} {T : Nodes} {V : Vals} (hV : SoundV M T V) (V0 : Vals) :
    KSound M (litsFrom T V0 V) := by
  intro p hp
  simp only [litsFrom, List.mem_filterMap] at hp
  obtain ⟨i, _, hi⟩ := hp
  split at hi
  · cases hi
  · cases hv : valAt V i with
    | none => simp [hv] at hi
    | some b =>
      simp only [hv, Option.map_some, Option.some.injEq] at hi
      rw [← hi]
      exact hV i b hv

/-- The literals of the atoms that have a value in `V`. -/
def atomLits (T : Nodes) (V : Vals) : List (SmtTerm × Bool) :=
  (List.range V.size).filterMap fun i => match (T[i]?).map Node.kind with
    | some NKind.atom => (valAt V i).map fun b => (termAt T i, b)
    | _ => none

theorem atomLits_sound {M : SmtModel} {T : Nodes} {V : Vals} (hV : SoundV M T V) :
    KSound M (atomLits T V) := by
  intro p hp
  simp only [atomLits, List.mem_filterMap] at hp
  obtain ⟨i, _, hi⟩ := hp
  split at hi
  · cases hv : valAt V i with
    | none => simp [hv] at hi
    | some b =>
      simp only [hv, Option.map_some, Option.some.injEq] at hi
      rw [← hi]
      exact hV i b hv
  · cases hi

/-- Under each value of the nodes `dec` that have none, propagation gives a node both values, or `lf`
accepts the values that it gives, for up to `bud` splits, with the splits that are left. `lf` costs more
than a split, and accepts more where more nodes have values, so it is not asked after each: the next time
is after `k` more splits, and then after `g`, twice as many each time, or where no split is left. Where it
accepts the first value of a split, it is asked of the values before that split, which spares the
other. -/
def splitL (T : Nodes) (P : Adj) (fuel : Nat) (lf : Vals → Bool) :
    List Nat → PState → Nat → Nat → Nat → Bool × Nat
  | [], s, bud, _, _ => (s.bad || lf s.V, bud)
  | a :: dec, s, bud, g, k =>
    if s.bad then (true, bud)
    else if (valAt s.V a).isSome || !boolAt T a then splitL T P fuel lf dec s bud g k
    else if (k = 0 || bud = 0) && lf s.V then (true, bud)
    else if bud = 0 then (false, 0)
    else match splitL T P fuel lf dec (propagate T P fuel (s.assign a false)) (bud - 1)
        (if k = 0 then 2 * g else g) (if k = 0 then g - 1 else k - 1) with
      | (false, b) => (false, b)
      | (true, b) =>
        if k ≠ 0 && lf s.V then (true, bud)
        else splitL T P fuel lf dec (propagate T P fuel (s.assign a true)) b 1 0

theorem splitL_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Nodes}
    (hT : Wf T) (P : Adj) (fuel : Nat) {lf : Vals → Bool} {p : Prop}
    (hlf : ∀ V, SoundV M T V → lf V = true → p) :
    ∀ (dec : List Nat) {s : PState} {bud g k : Nat}, SoundS M T s →
      (splitL T P fuel lf dec s bud g k).1 = true → p
  | [], s, bud, _, _, hs, h => by
    simp only [splitL, hs.2, Bool.false_or] at h
    exact hlf _ hs.1 h
  | a :: dec, s, bud, g, k, hs, h => by
    unfold splitL at h
    rw [hs.2] at h
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · exact splitL_sound hty hwf hT P fuel hlf dec hs h
    · next hb =>
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hb
      split at h
      · next hl => exact hlf _ hs.1 ((Bool.and_eq_true _ _).mp hl).2
      · split at h
        · cases h
        · obtain ⟨b, hv⟩ := eval_bool hty hwf (bool_typeof hT a hb.2)
          split at h
          · cases h
          · next hf =>
            split at h
            · next hl => exact hlf _ hs.1 ((Bool.and_eq_true _ _).mp hl).2
            cases b
            · exact splitL_sound hty hwf hT P fuel hlf dec
                (propagate_sound hty hwf hT P fuel (assign_sound hs hv)) (congrArg Prod.fst hf)
            · exact splitL_sound hty hwf hT P fuel hlf dec
                (propagate_sound hty hwf hT P fuel (assign_sound hs hv)) h

/-- The conditions of the conditionals of the table, the last first: those of the fact are its last
nodes. -/
def conditions (T : Nodes) : List Nat :=
  (T.foldr (fun nd (r : Array Bool × List Nat) => match nd.kind with
    | .ite c _ _ | .case c _ _ => if r.1[c]? == some false then (r.1.set! c true, c :: r.2) else r
    | _ => r) (Array.replicate T.size false, [])).2.reverse

/-- `lf` accepts the values of `s`, or those that propagation gives under each value of the conditions of
conditionals, or of the atoms nearest to `f` (`splitL`). -/
def atSplits (T : Nodes) (P : Adj) (fuel f : Nat) (s : PState) (lf : Vals → Bool) : Bool :=
  lf s.V || (splitL T P fuel lf (conditions T) s (leafBudgetOf T 32) 2 1).1 || (splitL T P fuel lf (nearFirst T P f) s (leafBudgetOf T 64) 2 1).1

theorem atSplits_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Nodes}
    (hT : Wf T) (P : Adj) (fuel f : Nat) {s : PState} (hs : SoundS M T s) {lf : Vals → Bool} {p : Prop}
    (hlf : ∀ V, SoundV M T V → lf V = true → p) (h : atSplits T P fuel f s lf = true) : p := by
  simp only [atSplits, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact hlf _ hs.1 h
  all_goals exact splitL_sound hty hwf hT P fuel hlf _ hs h

/-- The node `f` is true where the values of `s0` hold: once `f` has the value `false`, the search
finds splits under which propagation gives a node both values, or `lf` accepts the values that
propagation gives without splitting, or `lc` these or those after some splits (`atSplits`), or `le` so if
`ext`, which is asked last. `lb` is what
`lc` and `le` read of the values before the splits, once for all of these. -/
def entailsAt {β : Type} (T : Nodes) (P : Adj) (s0 : PState) (f : Nat) (lf : Vals → Bool)
    (lb : Vals → β) (lc le : β → Vals → Bool) (ext : Bool) : Bool :=
  let fuel := fuelOf T
  let s := propagate T P fuel s0
  let s1 := propagate T P fuel (s.assign f false)
  let b : Thunk β := Thunk.mk fun _ => lb s1.V
  boolAt T f &&
    ((match (search T P fuel (nearFirst T P f) s1 (budgetOf T)).1 with
      | some t => refutes T P fuel s f t
      | none => false) ||
     (match (search T P fuel (decisions T) s1 (budgetOf T)).1 with
      | some t => refutes T P fuel s f t
      | none => false) || lf s1.V || atSplits T P fuel f s1 (fun V => lc b.get V) ||
     ext && atSplits T P fuel f s1 (fun V => le b.get V))

theorem entailsAt_mono {β : Type} {T : Nodes} {P : Adj} {s0 : PState} {f : Nat} {lf : Vals → Bool}
    {lb : Vals → β} {lc le : β → Vals → Bool} (ext : Bool)
    (h : entailsAt T P s0 f lf lb lc le false = true) : entailsAt T P s0 f lf lb lc le ext = true := by
  simp only [entailsAt, Bool.false_and, Bool.or_false, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, (Bool.or_eq_true _ _).mpr (.inl h.2)⟩

theorem entailsAt_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Nodes}
    (hT : Wf T) {P : Adj} {s0 : PState} (hs : SoundS M T s0) {f : Nat}
    {β : Type} {lf : Vals → Bool} {lb : Vals → β} {lc le : β → Vals → Bool} {ext : Bool}
    (hlf : ∀ V, SoundV M T V → lf V = true →
      __smtx_model_eval M (termAt T f) = SmtValue.Boolean true)
    (hlc : ∀ V0 V, SoundV M T V0 → SoundV M T V → lc (lb V0) V = true → False)
    (hle : ∀ V0 V, SoundV M T V0 → SoundV M T V → le (lb V0) V = true → False)
    (h : entailsAt T P s0 f lf lb lc le ext = true) :
    __smtx_model_eval M (termAt T f) = SmtValue.Boolean true := by
  simp only [entailsAt, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hb, hm⟩ := h
  rcases hm with (((hm | hm) | hm) | hm) | hm
  · split at hm
    · exact refutes_sound hty hwf hT (propagate_sound hty hwf hT P _ hs) hm
    · cases hm
  · split at hm
    · exact refutes_sound hty hwf hT (propagate_sound hty hwf hT P _ hs) hm
    · cases hm
  · obtain ⟨b, hb'⟩ := eval_bool hty hwf (bool_typeof hT f hb)
    cases b
    · exact hlf _ (propagate_sound hty hwf hT P _
        (assign_sound (propagate_sound hty hwf hT P _ hs) hb')).1 hm
    · exact hb'
  all_goals
    obtain ⟨b, hb'⟩ := eval_bool hty hwf (bool_typeof hT f hb)
    cases b
    · have hs1 := propagate_sound hty hwf hT P (fuelOf T)
        (assign_sound (propagate_sound hty hwf hT P (fuelOf T) hs) hb')
      first
      | exact (atSplits_sound hty hwf hT P _ f hs1 (fun V => hlc _ V hs1.1) hm).elim
      | exact (atSplits_sound hty hwf hT P _ f hs1 (fun V => hle _ V hs1.1) hm.2).elim
    · exact hb'

/-- The term `φ` is true where the clauses and the literals of the cache hold: its subterms are
added to the table, and `entailsAt` accepts its node, with what `lf`, `lc` and `le` accept from the table
and the values of its nodes. -/
def RCache.entails {β : Type} (c : RCache) (lf : Nodes → Vals → Bool) (lb : Nodes → Vals → β)
    (lc le : Nodes → β → Vals → Bool) (ext : Bool) (φ : SmtTerm) : Bool :=
  let r := c.B.add φ
  let n := c.B.nodes.size
  let X := r.1.nodes.extract n r.1.nodes.size
  c.ok && okWith r.1.tys (c.B.nodes ++ X) n && smtBEq.beq (termAt (c.B.nodes ++ X) r.2) φ &&
    decide (c.s.V.size = n) &&
    entailsAt (c.B.nodes ++ X) ⟨addParents (c.B.nodes ++ X) n c.P.P, r.1.excl⟩ (extState c.s n X.size) r.2
      (lf (c.B.nodes ++ X)) (lb (c.B.nodes ++ X)) (lc (c.B.nodes ++ X))
      (le (c.B.nodes ++ X)) ext

/-- Asking `le` too accepts more terms. -/
theorem RCache.entails_mono {β : Type} {c : RCache} {lf : Nodes → Vals → Bool} {lb : Nodes → Vals → β}
    {lc le : Nodes → β → Vals → Bool} (ext : Bool) {φ : SmtTerm}
    (h : c.entails lf lb lc le false φ = true) : c.entails lf lb lc le ext φ = true := by
  simp only [RCache.entails, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, entailsAt_mono ext h.2⟩

theorem RCache.entails_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {c : RCache}
    (hc : c.Sound M) {φ : SmtTerm} {β : Type} {lf : Nodes → Vals → Bool} {lb : Nodes → Vals → β}
    {lc le : Nodes → β → Vals → Bool} {ext : Bool}
    (hlf : c.ok = true → ∀ T V, SoundV M T V → lf T V = true →
      __smtx_model_eval M φ = SmtValue.Boolean true)
    (hlc : ∀ T V0 V, Wf T → SoundV M T V0 → SoundV M T V → lc T (lb T V0) V = true → False)
    (hle : ∀ T V0 V, Wf T → SoundV M T V0 → SoundV M T V → le T (lb T V0) V = true → False)
    (h : c.entails lf lb lc le ext φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold RCache.entails at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hok, hX⟩, hφ⟩, hsz⟩, hm⟩ := h
  rw [okWith_eq] at hX
  obtain ⟨hT, hs, _⟩ := hc hok
  have hφ' := (smtBEq_iff _ _).mp hφ
  have := entailsAt_sound hty hwf (wf_append hT hX) (extState_sound hs hsz _ _)
    (fun V hV hl => by rw [hφ']; exact hlf hok _ V hV hl) (fun V0 V => hlc _ V0 V (wf_append hT hX))
    (fun V0 V => hle _ V0 V (wf_append hT hX)) hm
  rwa [hφ'] at this

end Inox.Refute
