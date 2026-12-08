/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Instances

/-!
# Facts that the clauses before them entail

A fact may follow from the base clauses and the clauses of the fresh-symbol steps alone, by
propositional reasoning that `verify` doesn't do: the value of a constant that a chain of
definitions gives, through the conclusions of implications whose premises hold. `entailed` decides
it by splitting on the values of a few Boolean constants, and, for each assignment, by making known
the literals that the clauses give (`clauseLits`), until the fact reduces to `true` or a clause to
`false`.
-/

namespace Inox

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend

/-- The literals that the equalities among the conjuncts of a term that holds make known: those
of one side when the other side reduces to a Boolean under the literals `K`. -/
def eqSides (K : List (SmtTerm × Bool)) : SmtTerm → List (SmtTerm × Bool)
  | .eq x y =>
    (match red K y with
      | .Boolean v => lits x v
      | _ => []) ++
    (match red K x with
      | .Boolean v => lits y v
      | _ => [])
  | .and x y => eqSides K x ++ eqSides K y
  | _ => []

/-- The literals that a term with the value `b` makes known, and, where it holds, those of its
equalities (`eqSides`). -/
def eqLits (K : List (SmtTerm × Bool)) (t : SmtTerm) (b : Bool) : List (SmtTerm × Bool) :=
  lits t b ++ if b then eqSides K t else []

/-- The literals that the clause `t`, which holds, makes known under the literals `K`: those of
the conclusion of an implication whose premise reduces to `true`, of the premise of one whose
conclusion reduces to `false`, or those of the clause. -/
def clauseLits (K : List (SmtTerm × Bool)) : SmtTerm → List (SmtTerm × Bool)
  | .imp a q =>
    (if red K a = .Boolean true then eqLits K q true ++ eqLits K (red K q) true else []) ++
      (if red K q = .Boolean false then lits a false else [])
  | t => eqLits K t true ++ eqLits K (red K t) true

/-- The literals `K`, with those that the clauses `C` make known, until a round makes none
known that `K` doesn't have, for at most `n` rounds. -/
def propagate (C : List SmtTerm) : Nat → List (SmtTerm × Bool) → List (SmtTerm × Bool)
  | 0, K => K
  | n + 1, K =>
    let new := ((withUnits (C.flatMap (clauseLits K) ++ K)).filter fun p => !K.contains p).eraseDups
    if new.isEmpty then K else propagate C n (new ++ K)

/-- `eqSides`, with the reduction `r`. -/
def eqSidesW (r : SmtTerm → SmtTerm) : SmtTerm → List (SmtTerm × Bool)
  | .eq x y =>
    (match r y with
      | .Boolean v => lits x v
      | _ => []) ++
    (match r x with
      | .Boolean v => lits y v
      | _ => [])
  | .and x y => eqSidesW r x ++ eqSidesW r y
  | _ => []

theorem eqSidesW_red (K : List (SmtTerm × Bool)) (t : SmtTerm) :
    eqSidesW (red K) t = eqSides K t := by
  fun_induction eqSides K t <;> simp only [eqSidesW, *] <;> rfl

/-- `clauseLits`, with the reduction `r`. -/
def clauseLitsW (r : SmtTerm → SmtTerm) : SmtTerm → List (SmtTerm × Bool)
  | .imp a q =>
    (if r a = .Boolean true then
        (lits q true ++ eqSidesW r q) ++ (lits (r q) true ++ eqSidesW r (r q)) else []) ++
      (if r q = .Boolean false then lits a false else [])
  | t => (lits t true ++ eqSidesW r t) ++ (lits (r t) true ++ eqSidesW r (r t))

theorem clauseLitsW_red (K : List (SmtTerm × Bool)) (t : SmtTerm) :
    clauseLitsW (red K) t = clauseLits K t := by
  unfold clauseLitsW clauseLits
  split <;> simp only [eqSidesW_red, eqLits, ↓reduceIte] <;> rfl

/-- `propagate`, with the literals of each round in a table. -/
def propagateFast (C : List SmtTerm) : Nat → List (SmtTerm × Bool) → List (SmtTerm × Bool)
  | 0, K => K
  | n + 1, K =>
    let m := litMap K
    let K2 := C.flatMap (clauseLitsW (redM m K)) ++ K
    let m2 := litMap K2
    let s := Std.HashSet.ofList K
    let new := ((unitLitsW (redM m2 K2) K2 ++ K2).filter fun p => !s.contains p).eraseDups
    if new.isEmpty then K else propagateFast C n (new ++ K)

@[csimp] theorem propagate_eq_fast : @propagate = @propagateFast := by
  funext C n K
  induction n generalizing K with
  | zero => rfl
  | succ n ih =>
    simp only [propagate, propagateFast, redM_fun, unitLitsW_red, withUnits,
      Std.HashSet.contains_ofList, ih]
    have : (fun t => clauseLitsW (red K) t) = clauseLits K := funext (clauseLitsW_red K)
    simp only [show clauseLitsW (red K) = clauseLits K from this]

/-- The subterms of `t` that `red` reduces, with `t` itself: the literals of the others don't
change what `red` makes of `t`. -/
def redSubterms : SmtTerm → List SmtTerm
  | .ite c a b => .ite c a b :: (redSubterms c ++ redSubterms a ++ redSubterms b)
  | .not x => .not x :: redSubterms x
  | .or x y => .or x y :: (redSubterms x ++ redSubterms y)
  | .and x y => .and x y :: (redSubterms x ++ redSubterms y)
  | .imp x y => .imp x y :: (redSubterms x ++ redSubterms y)
  | .eq x y => .eq x y :: (redSubterms x ++ redSubterms y)
  | .Apply (.DtTester s d i) x => .Apply (.DtTester s d i) x :: redSubterms x
  | .Apply (.Apply g y) x => .Apply (.Apply g y) x :: (redSubterms (.Apply g y) ++ redSubterms x)
  | .Apply f x => .Apply f x :: redSubterms x
  | t => [t]

/-- A table from hashes of terms to positions of clauses. Terms of the same hash share their
entry: a position too many only makes a round read a clause that gives nothing new. -/
abbrev ClauseIndex := Std.HashMap UInt64 (List Nat)

/-- The key of a term in a `ClauseIndex`: a hash of its top levels, which costs little to compute
and compares as a number. -/
def idxKey (t : SmtTerm) : UInt64 := smtHashD 4 t

/-- The key of the testers of `x`: the literal of a tester of `x` decides the others. -/
def testerKey (x : SmtTerm) : UInt64 := mixHash 77 (idxKey x)

/-- The keys of a subterm in a `ClauseIndex`: its own, and for a tester, that of the testers of
its argument. -/
def idxKeys : SmtTerm → List UInt64
  | .Apply (.DtTester s d i) x => [idxKey (.Apply (.DtTester s d i) x), testerKey x]
  | t => [idxKey t]

/-- For each subterm that `red` reduces, the positions of the clauses of `C` it is in. -/
def clauseIndex (C : List SmtTerm) : ClauseIndex :=
  C.zipIdx.foldl (fun m (c, i) =>
    (redSubterms c).foldl (fun m u =>
      (idxKeys u).foldl (fun m k => m.insert k (i :: m.getD k [])) m) m) ∅

/-- The numbers of `l`, each once. -/
def dedupNat (l : List Nat) : List Nat :=
  (l.foldl (fun (p : Std.HashSet Nat × List Nat) i =>
    if p.1.contains i then p else (p.1.insert i, i :: p.2)) (∅, [])).2

/-- Equality of literals, comparing the pointers of their terms first (`smtBEq`). -/
def litBEq : BEq (SmtTerm × Bool) := ⟨fun a b => smtBEq.beq a.1 b.1 && a.2 == b.2⟩

/-- A hash of a literal, of the top of its term. -/
def litHash : Hashable (SmtTerm × Bool) := ⟨fun a => mixHash (smtHash a.1) (hash a.2)⟩

/-- The literals of `l`, each once, in a hash set instead of `eraseDups`, which compares each
literal with all the others. -/
def dedupLits (l : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  (l.foldl (fun (p : @Std.HashSet _ litBEq litHash × List (SmtTerm × Bool)) a =>
    if p.1.contains a then p else (p.1.insert a, a :: p.2)) (∅, [])).2

theorem mem_dedupLits {l : List (SmtTerm × Bool)} {a : SmtTerm × Bool} (h : a ∈ dedupLits l) :
    a ∈ l := by
  suffices ∀ (l : List (SmtTerm × Bool)) (p : @Std.HashSet _ litBEq litHash × List (SmtTerm × Bool)),
      a ∈ (l.foldl (fun (p : @Std.HashSet _ litBEq litHash × List (SmtTerm × Bool)) a =>
        if p.1.contains a then p else (p.1.insert a, a :: p.2)) p).2 → a ∈ p.2 ∨ a ∈ l by
    rcases this l _ h with h | h
    · cases h
    · exact h
  intro l
  induction l with
  | nil => intro p h; exact .inl h
  | cons b l ih =>
    intro p h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h | h
    · split at h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (List.mem_cons_self ..)
        · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

/-- A set of literals, with `litBEq`. -/
abbrev LitSet := @Std.HashSet (SmtTerm × Bool) litBEq litHash

/-- `m` with the values of the literals `L`, the first of a term winning: `litMap (L ++ K)`,
from `litMap K`, hashing only the literals of `L`. -/
def insertLits (L : List (SmtTerm × Bool)) (m : LitMap) : LitMap :=
  L.foldr (fun p m => m.insert p.1 p.2) m

theorem insertLits_litMap (L K : List (SmtTerm × Bool)) :
    insertLits L (litMap K) = litMap (L ++ K) := by
  simp only [insertLits, litMap, List.foldr_append]

/-- `s` with the literals `L`. -/
def insertSet (L : List (SmtTerm × Bool)) (s : LitSet) : LitSet :=
  L.foldl (fun s p => s.insert p) s

/-- Literals of testers, by the key of the term that they test. -/
abbrev TesterMap := Std.HashMap UInt64 (List (SmtTerm × Bool))

/-- `tm`, with the literal `p` under the key of the term that it tests, if it is a tester. -/
def insT (tm : TesterMap) (p : SmtTerm × Bool) : TesterMap :=
  match p.1 with
  | .Apply (.DtTester _ _ _) x => tm.insert (idxKey x) (p :: tm.getD (idxKey x) [])
  | _ => tm

/-- `tm`, with the testers among the literals `L`. -/
def insertTesters (L : List (SmtTerm × Bool)) (tm : TesterMap) : TesterMap := L.foldl insT tm

/-- `pre`, with the shallow keys of the terms of the literals `L`. -/
def insertPre (L : List (SmtTerm × Bool)) (pre : Std.HashSet UInt64) : Std.HashSet UInt64 :=
  L.foldl (fun s p => s.insert (idxKey p.1)) pre

/-- Literals, with the table of their values, their set, their testers and the shallow keys of
their terms, which a closure extends as it makes literals known instead of building them again
in each round. -/
structure Lits where
  K : List (SmtTerm × Bool)
  m : LitMap
  s : LitSet
  tm : TesterMap
  /-- the shallow keys of the terms of the literals -/
  pre : Std.HashSet UInt64

/-- The literals `K`, with their table and set. -/
def Lits.of (K : List (SmtTerm × Bool)) : Lits :=
  ⟨K, litMap K, insertSet K ∅, insertTesters K ∅, insertPre K ∅⟩

/-- `L` with the literals `new` before its own. -/
def Lits.add (L : Lits) (new : List (SmtTerm × Bool)) : Lits :=
  ⟨new ++ L.K, insertLits new L.m, insertSet new L.s, insertTesters new L.tm, insertPre new L.pre⟩

/-- `otherTesterM`, among the literals of testers of terms of the key of `x`. -/
def otherTesterI (tm : TesterMap) (s : SmtEval.native_String) (d : SmtDatatypeDecl)
    (i : SmtEval.native_Nat) (x : SmtTerm) : Bool :=
  otherTesterM (tm.getD (idxKey x) []) s d i x

/-- The positions of the clauses that a subterm whose literal `K` has is in. -/
def todoOf (idx : ClauseIndex) (K : List (SmtTerm × Bool)) : List Nat :=
  dedupNat ((K.flatMap fun p => idxKeys p.1).flatMap fun k => idx.getD k [])

/-- `andR`, for operands that are Boolean: it needn't compute their sorts. -/
def andRT (x y : SmtTerm) : SmtTerm :=
  if x = .Boolean false then .Boolean false
  else if y = .Boolean false then .Boolean false
  else if x = .Boolean true then y
  else if y = .Boolean true then x
  else .and x y

/-- `orR`, for operands that are Boolean. -/
def orRT (x y : SmtTerm) : SmtTerm :=
  if x = .Boolean true then .Boolean true
  else if y = .Boolean true then .Boolean true
  else if x = .Boolean false then y
  else if y = .Boolean false then x
  else .or x y

/-- `impR`, for operands that are Boolean. -/
def impRT (x y : SmtTerm) : SmtTerm :=
  if x = .Boolean false then .Boolean true
  else if y = .Boolean true then .Boolean true
  else if x = .Boolean true then y
  else .imp x y

/-- `lookupOrL`, looking `t` up only where the shallow key of a literal's term is that of `t`:
the full hash of a term reads all of it. -/
@[inline] def lookupOrP (pre : Std.HashSet UInt64) (m : LitMap) (t : SmtTerm) (r : Unit → SmtTerm) :
    SmtTerm :=
  if pre.contains (idxKey t) then lookupOrL m t r else r ()

theorem lookupOrP_eq (pre : Std.HashSet UInt64) (K : List (SmtTerm × Bool)) (t : SmtTerm)
    (r : Unit → SmtTerm) :
    lookupOrP pre (litMap K) t r = if pre.contains (idxKey t) then lookupOr K t (r ()) else r () := by
  simp only [lookupOrP, lookupOrL_eq]

/-- `redM`, finding the literals of testers in the index `tm`. -/
def redMI (m : LitMap) (pre : Std.HashSet UInt64) (tm : TesterMap) : SmtTerm → SmtTerm
  | .ite c a b => lookupOrP pre m (.ite c a b) fun _ => (match redMI m pre tm c with
    | .Boolean true => redMI m pre tm a
    | .Boolean false => redMI m pre tm b
    | c' =>
      let ra := redMI m pre tm a
      let rb := redMI m pre tm b
      if ra = rb && __smtx_typeof c = .Bool then ra
      else .ite c' ra rb)
  | .not x => lookupOrP pre m (.not x) fun _ => (match redMI m pre tm x with
    | .Boolean b => .Boolean (SmtEval.native_not b)
    | x' => .not x')
  | .or x y => lookupOrP pre m (.or x y) fun _ => (orR (redMI m pre tm x) (redMI m pre tm y))
  | .and x y => lookupOrP pre m (.and x y) fun _ => (andR (redMI m pre tm x) (redMI m pre tm y))
  | .imp x y => lookupOrP pre m (.imp x y) fun _ => (impR (redMI m pre tm x) (redMI m pre tm y))
  | .eq x y =>
    lookupOrP pre m (.eq x y) fun _ =>
      (eqR (redMI m pre tm x) (redMI m pre tm y))
  | .Apply (.DtTester s d i) x => lookupOrP pre m (.Apply (.DtTester s d i) x) fun _ =>
    (if otherTesterI tm s d i x then .Boolean false else testerR s d i x)
  | .Apply (.Apply g y) x => lookupOrP pre m (.Apply (.Apply g y) x) fun _ =>
    (match redMI m pre tm (.Apply g y) with
    | .Apply g' y' => .Apply (.Apply g' y') (redMI m pre tm x)
    | _ => .Apply (.Apply g y) (redMI m pre tm x))
  | .Apply f x => lookupOrP pre m (.Apply f x) fun _ => (.Apply f (redMI m pre tm x))
  | t => lookupOrP pre m t fun _ => (cmpR t)

/-- `redM` of a term that has a sort: the operands of its connectives are Boolean, so it
simplifies them without computing their sorts, which costs a pass over the term at each of its
connectives. -/
def redMW (m : LitMap) (pre : Std.HashSet UInt64) (tm : TesterMap) : SmtTerm → SmtTerm
  | .ite c a b => lookupOrP pre m (.ite c a b) fun _ => (match redMW m pre tm c with
    | .Boolean true => redMW m pre tm a
    | .Boolean false => redMW m pre tm b
    | c' =>
      let ra := redMW m pre tm a
      let rb := redMW m pre tm b
      if smtBEq.beq ra rb then ra else .ite c' ra rb)
  | .not x => lookupOrP pre m (.not x) fun _ => (match redMW m pre tm x with
    | .Boolean b => .Boolean (SmtEval.native_not b)
    | x' => .not x')
  | .or x y => lookupOrP pre m (.or x y) fun _ => orRT (redMW m pre tm x) (redMW m pre tm y)
  | .and x y => lookupOrP pre m (.and x y) fun _ => andRT (redMW m pre tm x) (redMW m pre tm y)
  | .imp x y => lookupOrP pre m (.imp x y) fun _ => impRT (redMW m pre tm x) (redMW m pre tm y)
  | .eq x y => lookupOrP pre m (.eq x y) fun _ => eqR (redMW m pre tm x) (redMW m pre tm y)
  | .Apply (.DtTester s d i) x => lookupOrP pre m (.Apply (.DtTester s d i) x) fun _ =>
    (if otherTesterI tm s d i x then .Boolean false else testerR s d i x)
  | .Apply (.Apply g y) x => lookupOrP pre m (.Apply (.Apply g y) x) fun _ =>
    (match redMW m pre tm (.Apply g y) with
    | .Apply g' y' => .Apply (.Apply g' y') (redMW m pre tm x)
    | _ => .Apply (.Apply g y) (redMW m pre tm x))
  | .Apply f x => lookupOrP pre m (.Apply f x) fun _ => (.Apply f (redMW m pre tm x))
  | t => redMI m pre tm t

/-- `clauseLitsW` of a clause that has a sort, reducing it and its subterms with `rT` and the
terms that it reduces to with `r`. -/
def clauseLitsT (rT r : SmtTerm → SmtTerm) : SmtTerm → List (SmtTerm × Bool)
  | .imp a q =>
    (if rT a = .Boolean true then
        (lits q true ++ eqSidesW rT q) ++ (lits (rT q) true ++ eqSidesW r (rT q)) else []) ++
      (if rT q = .Boolean false then lits a false else [])
  | t => (lits t true ++ eqSidesW rT t) ++ (lits (rT t) true ++ eqSidesW r (rT t))

/-- The literals that the clauses `todo` of `C` make known under `L` and that `L` doesn't have. -/
def stepX (C : Array SmtTerm) (T : Array Bool) (todo : List Nat) (L : Lits) :
    List (SmtTerm × Bool) :=
  dedupLits ((todo.flatMap fun i => match C[i]? with
    | some c => if T[i]?.getD false then clauseLitsT (redMW L.m L.pre L.tm) (redMI L.m L.pre L.tm) c
      else clauseLitsW (redM L.m L.K) c
    | none => []).filter fun p => !L.s.contains p)

/-- The literals that the disjunctions of `L` make known and that `L` doesn't have. -/
def unitsI (L : Lits) : List (SmtTerm × Bool) :=
  dedupLits ((unitLitsW (redM L.m L.K) L.K).filter fun p => !L.s.contains p)

/-- `propagate`, where each round reads only the clauses `todo` that a subterm of which the
previous round made known is in (`idx`), and the first round reads the clauses it is given. The
clauses that it doesn't read give no literal that the literals don't have, except where a reduced
term that is not a subterm of the clause has a literal; only that it adds literals that hold
matters (`kSound_propagateI`). -/
def propagateI (C : Array SmtTerm) (T : Array Bool) (idx : ClauseIndex) :
    Nat → List Nat → Lits → Lits
  | 0, _, L => L
  | n + 1, todo, L =>
    let X := stepX C T todo L
    let L1 := L.add X
    let U := unitsI L1
    let L2 := L1.add U
    if X.isEmpty && U.isEmpty then L2 else propagateI C T idx n (todoOf idx (U ++ X)) L2

/-- The Boolean constants that are premises of implications in `t`. -/
def premises : SmtTerm → List SmtTerm
  | .imp a q => (match a with
      | .UConst s .Bool => [.UConst s .Bool]
      | _ => []) ++ premises a ++ premises q
  | .Apply f a => premises f ++ premises a
  | .and x y | .or x y | .eq x y => premises x ++ premises y
  | .not x => premises x
  | .ite c a b => premises c ++ premises a ++ premises b
  | _ => []

/-- The Boolean constants of `t`. -/
def boolConsts : SmtTerm → List SmtTerm
  | .UConst s .Bool => [.UConst s .Bool]
  | .Apply f a => boolConsts f ++ boolConsts a
  | .and x y | .or x y | .eq x y | .imp x y => boolConsts x ++ boolConsts y
  | .not x => boolConsts x
  | .ite c a b => boolConsts c ++ boolConsts a ++ boolConsts b
  | _ => []

/-- A term that the literals `K` make both true and false: no model has them all. -/
def conflict (K : List (SmtTerm × Bool)) : Bool :=
  K.any fun (t, b) => b && K.contains (t, false)

/-- `conflict`, with the literals in a hash set. -/
def conflictFast (K : List (SmtTerm × Bool)) : Bool :=
  let s := Std.HashSet.ofList K
  K.any fun (t, b) => b && s.contains (t, false)

theorem conflict_eq_fast (K : List (SmtTerm × Bool)) : conflictFast K = conflict K := by
  simp only [conflictFast, conflict, Std.HashSet.contains_ofList]

theorem not_conflict {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    (h : conflict K = true) : False := by
  simp only [conflict, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨t, b⟩, hm, rfl, hf⟩ := h
  have h1 := hK _ hm
  have h2 := hK _ hf
  simp only at h1 h2
  rw [h1] at h2
  cases h2

/-- The equalities among the conjuncts of `t` make no literal known that the reduction `r`
doesn't already give: each is of terms that are not Boolean, or of terms that both reduce to
Booleans. -/
def closedEqs (r : SmtTerm → SmtTerm) : SmtTerm → Bool
  | .eq x y => decide (__smtx_typeof x ≠ .Bool) ||
    ((match r x with | .Boolean _ => true | _ => false) &&
      (match r y with | .Boolean _ => true | _ => false))
  | .and x y => closedEqs r x && closedEqs r y
  | _ => true

/-- The clause `c` makes no literal known that the reduction `r` doesn't already give, once the
literals of all the clauses are known: an implication whose premise reduces to `false`, or whose
conclusion reduces to `true` with closed equalities, or a clause that is not an implication,
with closed equalities (`closedEqs`). -/
def closedClause (r : SmtTerm → SmtTerm) : SmtTerm → Bool
  | .imp a q => decide (r a = .Boolean false) || (decide (r q = .Boolean true) && closedEqs r q)
  | t => closedEqs r t

/-- The clauses of `C` that can still make a literal known under literals that `K` is among
(`closedClause`). -/
def openClauses (C : List SmtTerm) (K : List (SmtTerm × Bool)) : List SmtTerm :=
  C.filter fun c => !closedClause (red K) c

/-- `openClauses`, with the literals in a table. -/
def openClausesFast (C : List SmtTerm) (K : List (SmtTerm × Bool)) : List SmtTerm :=
  let m := litMap K
  C.filter fun c => !closedClause (redM m K) c

@[csimp] theorem openClauses_eq_fast : @openClauses = @openClausesFast := by
  funext C K
  simp only [openClauses, openClausesFast, redM_fun]

/-! ## Closing literals under clauses

A check of many facts against the same clauses splits on the values of the same Boolean constants
for each of them. Each split adds one literal to literals that the clauses already leave closed,
so only the clauses whose subterms that literal, and those it makes known, are in can make new
literals known. `Clauses` holds the clauses with that index, built once. -/

/-- The clauses `C`, as an array, with the positions of the clauses that each subterm is in. -/
structure Clauses where
  C : List SmtTerm
  A : Array SmtTerm
  /-- for each clause, whether it has a sort, which `redMW` reduces it under -/
  T : Array Bool
  idx : ClauseIndex
  typed : ∀ (i : Nat) (c : SmtTerm), A[i]? = some c → T[i]?.getD false = true →
    __smtx_typeof c ≠ .None

/-- `C` with its index. -/
def Clauses.of (C : List SmtTerm) : Clauses :=
  ⟨C, C.toArray, (C.map fun c => decide (__smtx_typeof c ≠ .None)).toArray, clauseIndex C,
    fun i c hc ht => by
      simp only [List.getElem?_toArray] at hc
      simpa [List.getElem?_toArray, List.getElem?_map, hc] using ht⟩

/-- A literal of `d` whose term `s` has with the other value. -/
def conflictOn (d : List (SmtTerm × Bool)) (s : LitSet) : Bool :=
  d.any fun p => s.contains (p.1, !p.2)

/-- The literals that the clauses make known from `L`, reading first the clauses `todo`, and
whether one of the clauses at the positions `chk` gives reduces to `false`, or `cf` finds a
term both true and false in them. -/
def closeI (D : Clauses) (todo : List Nat) (L : Lits) (chk : Lits → List Nat)
    (cf : Lits → Bool) : Lits × Bool :=
  let L' := propagateI D.A D.T D.idx (D.C.length + 1) todo L
  (L', (chk L').any (fun i => match D.A[i]? with
      | some c => decide ((if D.T[i]?.getD false then redMW L'.m L'.pre L'.tm c
          else redMI L'.m L'.pre L'.tm c) = .Boolean false)
      | none => false) || cf L')

/-- The literals that the clauses make known from `K`, reading all of them. -/
def closeEvery (D : Clauses) (K : List (SmtTerm × Bool)) : Lits × Bool :=
  closeI D (List.range D.C.length) (Lits.of K) (fun _ => List.range D.C.length)
    fun L' => conflictOn L'.K L'.s

/-- The literals of `L'` before those of `B`. -/
def newLits (L' B : Lits) : List (SmtTerm × Bool) := L'.K.take (L'.K.length - B.K.length)

/-- The literals that the clauses make known from `extra` and `B`, which they leave closed:
reading only the clauses that the literals `extra` and those they make known have subterms of,
and comparing only these literals with the others. -/
def closeOn (D : Clauses) (extra : List (SmtTerm × Bool)) (B : Lits) : Lits × Bool :=
  closeI D (todoOf D.idx extra) (B.add extra) (fun L' => todoOf D.idx (newLits L' B))
    fun L' => conflictOn (newLits L' B) L'.s

/-- `verify` under the literals `d ++ K`, whose table is `m`, searching only those of `d` for a
clash: those of `K` were searched once, where they were made known. -/
def verifyD (eqs : List Equation) (d K : List (SmtTerm × Bool)) (m : LitMap) : SmtTerm → Bool
  | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      verifyUnder (fun K' => verifyD eqs (K'.take (K'.length - K.length))
        (K'.drop (K'.length - K.length)) (litMap K') q) (d ++ K) p
  | φ => decide (redM m (d ++ K) φ = .Boolean true) || eqInst eqs φ ||
      mpInst eqs (d ++ K) φ || congEq (d ++ K) φ || setSplit (d ++ K) φ || clash d

/-- `φ` holds where the literals of `R.1` do, unless `R.2`: `verifyD` accepts it from them,
searching for a clash only those that are not of `B`, or they are contradictory. -/
def entailsR (eqs : List Equation) (R : Lits × Bool) (B : List (SmtTerm × Bool)) (φ : SmtTerm) :
    Bool :=
  verifyD eqs (R.1.K.take (R.1.K.length - B.length)) (R.1.K.drop (R.1.K.length - B.length))
    R.1.m φ || R.2

/-- `entailsR` under each value of the Boolean term `a`, from the literals `B`. -/
def splitR (eqs : List Equation) (D : Clauses) (B : Lits) (φ a : SmtTerm) : Bool :=
  decide (__smtx_typeof a = .Bool) &&
    entailsR eqs (closeOn D [(a, true)] B) B.K φ && entailsR eqs (closeOn D [(a, false)] B) B.K φ

/-- `entailsR` without splitting, or by splitting on one of the terms `as` that `R` gives no
value. The literals `B`, which those of `R.1` end with, were searched for a clash. -/
def searchR (eqs : List Equation) (D : Clauses) (R : Lits × Bool) (B : List (SmtTerm × Bool))
    (as : List SmtTerm) (φ : SmtTerm) : Bool :=
  entailsR eqs R B φ || as.any fun a => (R.1.m[a]?).isNone && splitR eqs D R.1 φ a

/-- `closeEvery` of `C` and `K`, contradictory also where its literals clash. -/
def baseOf (C : List SmtTerm) (K : List (SmtTerm × Bool)) : Lits × Bool :=
  let B := closeEvery (Clauses.of C) K
  (B.1, B.2 || clash B.1.K)

/-- `closeEvery` of `D` and `K`, contradictory also where its literals clash. -/
def baseOfD (D : Clauses) (K : List (SmtTerm × Bool)) : Lits × Bool :=
  let B := closeEvery D K
  (B.1, B.2 || clash B.1.K)

/-- `entailsR` under each value of the Boolean term `a`, closing all the clauses `D` from `K`
and the literal of `a` rather than from the literals that they make known from `K`. -/
def splitP (eqs : List Equation) (D : Clauses) (K : List (SmtTerm × Bool)) (φ a : SmtTerm) :
    Bool :=
  decide (__smtx_typeof a = .Bool) && entailsR eqs (baseOfD D ((a, true) :: K)) [] φ &&
    entailsR eqs (baseOfD D ((a, false) :: K)) [] φ

/-- `φ` follows by splitting on one of the constants `ps` or of `φ` (`splitP`), and for an
implication, also from the literals of its premise and `K`, without splitting or by splitting.
A split that closes the clauses from scratch can make a literal known that one which starts from
the literals the clauses make known from `K` doesn't, so `entailedBy` tries it where the other
fails. -/
def plainP (eqs : List Equation) (D : Clauses) (ps : List SmtTerm) (K : List (SmtTerm × Bool))
    (φ : SmtTerm) : Bool :=
  (ps ++ boolConsts φ).any (splitP eqs D K φ) || match φ with
    | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      (entailsR eqs (baseOfD D (lits p true ++ K)) [] q ||
        (ps ++ boolConsts q).any (splitP eqs D (lits p true ++ K) q))
    | _ => false

/-- The fact `φ` follows from the clauses `C`, in the models of the defining equations `eqs`
where the literals `K` have their values: from the literals that the clauses make known from `K`,
without splitting or by splitting on one of the Boolean constants that are premises of
implications in the clauses or constants of `φ`, with the clauses that these literals leave open;
and for an implication, also with the literals of its premise on top of them. -/
def entailedBy (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool)) (φ : SmtTerm) :
    Bool :=
  let C := C.filter noBinder
  let B := baseOf C K
  let D := Clauses.of (openClauses C B.1.K)
  let ps := (C.flatMap premises).eraseDups
  noBinder φ && ((searchR eqs D B B.1.K (ps ++ boolConsts φ) φ || match φ with
    | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      searchR eqs D (closeOn D (lits p true) B.1) B.1.K (ps ++ boolConsts q) q
    | _ => false) || plainP eqs (Clauses.of C) ps K φ)

/-! ## The entailment, computed once

`entailedBy eqs C K φ` starts from literals that the clauses make known from `K`, and from those
they make known with a value of a Boolean constant, which are the same for every `φ`.
`EntailCache` holds them, each computed when a fact first needs it, so that a check of many
facts against the same clauses propagates once. -/

/-- What `entailedBy eqs C K` computes from the clauses alone. -/
structure EntailCache where
  eqs : List Equation
  /-- the clauses without binders -/
  C : List SmtTerm
  K : List (SmtTerm × Bool)
  /-- `baseOf C K` -/
  base : Thunk (Lits × Bool)
  /-- the clauses that the literals of `base` leave open -/
  D : Thunk Clauses
  /-- the Boolean constants that are premises of implications in the clauses -/
  prem : List SmtTerm
  /-- all the clauses, for `plainP` -/
  all : Thunk Clauses
  /-- `closeOn` of `D` and the literals of `base` with each value of each constant of `prem` -/
  splits : List (SmtTerm × Thunk ((Lits × Bool) × (Lits × Bool)))

/-- The cache of `entailedBy eqs C K`, which also holds the splits on the terms `hint`: the
Boolean constants of the facts to check, which are split on as the premises are. -/
def entailCache (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (hint : List SmtTerm := []) : EntailCache :=
  let C := C.filter noBinder
  let prem := (C.flatMap premises).eraseDups
  let base : Thunk (Lits × Bool) := Thunk.mk fun _ => baseOf C K
  let D : Thunk Clauses := Thunk.mk fun _ => Clauses.of (openClauses C base.get.1.K)
  { eqs, C, K, base, D, prem, all := Thunk.mk fun _ => Clauses.of C
    splits := (prem ++ hint).map fun a =>
      (a, Thunk.mk fun _ => (closeOn D.get [(a, true)] base.get.1,
        closeOn D.get [(a, false)] base.get.1)) }

/-- `closeOn` of the open clauses and the literals with each value of `a`. -/
def EntailCache.split (c : EntailCache) (a : SmtTerm) : (Lits × Bool) × (Lits × Bool) :=
  match c.splits.lookup a with
  | some t => t.get
  | none => (closeOn c.D.get [(a, true)] c.base.get.1, closeOn c.D.get [(a, false)] c.base.get.1)

/-- `splitR` of the open clauses and the literals. -/
def EntailCache.splitR (c : EntailCache) (φ a : SmtTerm) : Bool :=
  decide (__smtx_typeof a = .Bool) && entailsR c.eqs (c.split a).1 c.base.get.1.K φ &&
    entailsR c.eqs (c.split a).2 c.base.get.1.K φ

/-- `entailedBy`, given what it computes from the clauses alone. -/
def EntailCache.entailedBy (c : EntailCache) (φ : SmtTerm) : Bool :=
  noBinder φ && (((entailsR c.eqs c.base.get c.base.get.1.K φ ||
      (c.prem ++ boolConsts φ).any fun a => (c.base.get.1.m[a]?).isNone && c.splitR φ a) ||
    match φ with
    | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      searchR c.eqs c.D.get (closeOn c.D.get (lits p true) c.base.get.1) c.base.get.1.K
        (c.prem ++ boolConsts q) q
    | _ => false) || plainP c.eqs c.all.get c.prem c.K φ)

theorem lookup_map_self {β : Type} (g : SmtTerm → β) (a : SmtTerm) : ∀ (l : List SmtTerm) {t : β},
    (l.map fun a => (a, g a)).lookup a = some t → t = g a
  | [], _, h => by simp at h
  | b :: l, t, h => by
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · next hab =>
      simp only [beq_iff_eq] at hab
      subst hab
      exact (Option.some.inj h).symm
    · exact lookup_map_self g a l h

theorem entailCache_split (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (hint : List SmtTerm) (a : SmtTerm) : (entailCache eqs C K hint).split a =
      (closeOn (Clauses.of (openClauses (C.filter noBinder) (baseOf (C.filter noBinder) K).1.K))
          [(a, true)] (baseOf (C.filter noBinder) K).1,
        closeOn (Clauses.of (openClauses (C.filter noBinder) (baseOf (C.filter noBinder) K).1.K))
          [(a, false)] (baseOf (C.filter noBinder) K).1) := by
  unfold EntailCache.split
  split
  · next t ht =>
    rw [lookup_map_self (fun a => Thunk.mk fun _ =>
      (closeOn (Clauses.of (openClauses (C.filter noBinder) (baseOf (C.filter noBinder) K).1.K))
          [(a, true)] (baseOf (C.filter noBinder) K).1,
        closeOn (Clauses.of (openClauses (C.filter noBinder) (baseOf (C.filter noBinder) K).1.K))
          [(a, false)] (baseOf (C.filter noBinder) K).1)) a _ ht]
    rfl
  · rfl

theorem entailCache_splitR (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (hint : List SmtTerm) (φ a : SmtTerm) : (entailCache eqs C K hint).splitR φ a =
      splitR eqs (Clauses.of (openClauses (C.filter noBinder) (baseOf (C.filter noBinder) K).1.K))
        (baseOf (C.filter noBinder) K).1 φ a := by
  unfold EntailCache.splitR
  rw [entailCache_split]
  rfl

/-- The cache gives what `entailedBy` computes. -/
theorem entailCache_entailedBy (eqs : List Equation) (C : List SmtTerm)
    (K : List (SmtTerm × Bool)) (hint : List SmtTerm) (φ : SmtTerm) :
    (entailCache eqs C K hint).entailedBy φ = entailedBy eqs C K φ := by
  have h : (fun a => ((entailCache eqs C K hint).base.get.1.m[a]?).isNone &&
      (entailCache eqs C K hint).splitR φ a) = fun a =>
      ((baseOf (C.filter noBinder) K).1.m[a]?).isNone &&
        splitR eqs (Clauses.of (openClauses (C.filter noBinder)
          (baseOf (C.filter noBinder) K).1.K)) (baseOf (C.filter noBinder) K).1 φ a :=
    funext fun a => by rw [entailCache_splitR]; rfl
  unfold EntailCache.entailedBy
  rw [h]
  rfl

/-! ## Soundness -/

/-- An equality that is true, with a side of the value of a Boolean, gives the other side that
value. -/
theorem eval_eq_bool {M : SmtModel} {x y : SmtTerm} {v : Bool}
    (h : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true)
    (hy : __smtx_model_eval M y = SmtValue.Boolean v) :
    __smtx_model_eval M x = SmtValue.Boolean v := by
  simp only [__smtx_model_eval, hy] at h
  unfold __smtx_model_eval_eq at h
  split at h
  · next _ _ h2 => cases h2
  · simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at h
    exact h

theorem eval_eq_symm {M : SmtModel} {x y : SmtTerm}
    (h : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true)
    (hx : ∃ v, __smtx_model_eval M x = SmtValue.Boolean v) :
    __smtx_model_eval M (.eq y x) = SmtValue.Boolean true := by
  obtain ⟨v, hv⟩ := hx
  simp only [__smtx_model_eval, hv] at h ⊢
  unfold __smtx_model_eval_eq at h ⊢
  split at h
  · next _ _ h1 _ => cases h1
  · simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at h
    split
    · next _ _ _ h2 => cases h2
    · simp [native_veq, h]

theorem kSound_eqSides (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) (t : SmtTerm)
    (h : __smtx_model_eval M t = SmtValue.Boolean true) : KSound M (eqSides K t) := by
  rw [eqSides.eq_def]
  split
  · next x y =>
    refine kSound_append ?_ ?_
    · split
      · next v hv =>
        have hy : __smtx_model_eval M y = SmtValue.Boolean v := by
          rw [← eval_red hty hwf hK y, hv]; rfl
        exact lits_sound x v (eval_eq_bool h hy)
      · intro p hp; cases hp
    · split
      · next v hv =>
        have hx : __smtx_model_eval M x = SmtValue.Boolean v := by
          rw [← eval_red hty hwf hK x, hv]; rfl
        exact lits_sound y v (eval_eq_bool (eval_eq_symm h ⟨v, hx⟩) hx)
      · intro p hp; cases hp
  · next x y =>
    simp only [__smtx_model_eval] at h
    have hb := and_eq_true' h
    exact kSound_append (kSound_eqSides hty hwf hK x hb.1) (kSound_eqSides hty hwf hK y hb.2)
  · intro p hp; cases hp

theorem kSound_eqLits (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t : SmtTerm} {b : Bool}
    (h : __smtx_model_eval M t = SmtValue.Boolean b) : KSound M (eqLits K t b) := by
  unfold eqLits
  refine kSound_append (lits_sound t b h) ?_
  cases b
  · intro p hp; cases hp
  · exact kSound_eqSides hty hwf hK t h

theorem imp_true {x y : SmtValue} (h : __smtx_model_eval_imp x y = SmtValue.Boolean true) :
    x = SmtValue.Boolean false ∨ y = SmtValue.Boolean true := by
  unfold __smtx_model_eval_imp at h
  rcases or_eq_true h with h | h
  · exact .inl (by simpa using not_eq h)
  · exact .inr h

theorem kSound_clauseLits (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t : SmtTerm}
    (h : __smtx_model_eval M t = SmtValue.Boolean true) : KSound M (clauseLits K t) := by
  cases t
  case imp a q =>
    simp only [clauseLits]
    simp only [__smtx_model_eval] at h
    have ha := eval_red hty hwf hK a
    have hq := eval_red hty hwf hK q
    refine kSound_append ?_ ?_
    · split
      · next hr =>
        rw [hr] at ha
        have hq' : __smtx_model_eval M q = SmtValue.Boolean true := by
          rcases imp_true h with h' | h'
          · rw [← ha] at h'; cases h'
          · exact h'
        exact kSound_append (kSound_eqLits hty hwf hK hq') (kSound_eqLits hty hwf hK (hq.trans hq'))
      · intro p hp; cases hp
    · split
      · next hr =>
        rw [hr] at hq
        have ha' : __smtx_model_eval M a = SmtValue.Boolean false := by
          rcases imp_true h with h' | h'
          · exact h'
          · rw [← hq] at h'; cases h'
        exact lits_sound a false ha'
      · intro p hp; cases hp
  all_goals
    simp only [clauseLits]
    exact kSound_append (kSound_eqLits hty hwf hK h)
      (kSound_eqLits hty hwf hK ((eval_red hty hwf hK _).trans h))

theorem typeofW_bin {x y : SmtTerm}
    (h : native_ite (native_Teq (__smtx_typeof x) SmtType.Bool)
      (native_ite (native_Teq (__smtx_typeof y) SmtType.Bool) SmtType.Bool SmtType.None)
      SmtType.None ≠ SmtType.None) :
    __smtx_typeof x = SmtType.Bool ∧ __smtx_typeof y = SmtType.Bool := by
  simp only [native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.Bool <;> by_cases h2 : __smtx_typeof y = SmtType.Bool <;>
    simp_all

theorem typeofW_not {x : SmtTerm} (h : __smtx_typeof (SmtTerm.not x) ≠ SmtType.None) :
    __smtx_typeof x = SmtType.Bool := by
  simp only [__smtx_typeof, native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.Bool <;> simp_all

theorem typeofW_eq {x y : SmtTerm} (h : __smtx_typeof (SmtTerm.eq x y) ≠ SmtType.None) :
    __smtx_typeof x ≠ SmtType.None ∧ __smtx_typeof y ≠ SmtType.None := by
  simp only [__smtx_typeof, __smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.None <;>
    by_cases h2 : __smtx_typeof x = __smtx_typeof y <;> simp_all

theorem typeofW_ite {c a b : SmtTerm} (h : __smtx_typeof (SmtTerm.ite c a b) ≠ SmtType.None) :
    __smtx_typeof c = SmtType.Bool ∧ __smtx_typeof a ≠ SmtType.None ∧
      __smtx_typeof b ≠ SmtType.None := by
  simp only [__smtx_typeof] at h
  unfold __smtx_typeof_ite at h
  split at h
  · next hc =>
    simp only [native_ite, native_Teq] at h
    by_cases h2 : __smtx_typeof a = __smtx_typeof b <;> simp_all
  · exact absurd rfl h

theorem typeof_apply_arg {T V : SmtType} (h : __smtx_typeof_apply T V ≠ SmtType.None) :
    T ≠ SmtType.None ∧ V ≠ SmtType.None := by
  unfold __smtx_typeof_apply at h
  split at h
  · next T' U =>
    simp only [__smtx_typeof_guard, native_ite, native_Teq] at h
    by_cases h1 : T' = SmtType.None <;> by_cases h2 : T' = V <;> simp_all
  · next T' U =>
    simp only [__smtx_typeof_guard, native_ite, native_Teq] at h
    by_cases h1 : T' = SmtType.None <;> by_cases h2 : T' = V <;> simp_all
  · exact absurd rfl h

/-- The argument of an application that has a sort has one. -/
theorem typeofW_app {f x : SmtTerm} (h : __smtx_typeof (SmtTerm.Apply f x) ≠ SmtType.None) :
    __smtx_typeof x ≠ SmtType.None := by
  cases f
  case DtSel s dd i j =>
    simp only [__smtx_typeof, __smtx_typeof_guard_wf, native_ite] at h
    exact (typeof_apply_arg (T := SmtType.FunType (SmtType.Datatype s dd)
      (__smtx_ret_typeof_sel s dd i j)) (fun h' => h (by simp [h']))).2
  case DtTester s dd i =>
    simp only [__smtx_typeof, __smtx_typeof_guard, native_ite, native_Teq] at h
    exact (typeof_apply_arg (T := SmtType.FunType (SmtType.Datatype s dd) SmtType.Bool)
      (fun h' => h (by simp [h']))).2
  all_goals
    simp only [__smtx_typeof] at h
    exact (typeof_apply_arg h).2

/-- The function of an application of an application that has a sort has one. -/
theorem typeofW_app_fun {g y x : SmtTerm}
    (h : __smtx_typeof (SmtTerm.Apply (SmtTerm.Apply g y) x) ≠ SmtType.None) :
    __smtx_typeof (SmtTerm.Apply g y) ≠ SmtType.None := by
  have h' : __smtx_typeof_apply (__smtx_typeof (SmtTerm.Apply g y)) (__smtx_typeof x) ≠
      SmtType.None := h
  exact (typeof_apply_arg h').1

theorem typed_of_bool {t : SmtTerm} (h : __smtx_typeof t = SmtType.Bool) :
    __smtx_typeof t ≠ SmtType.None := by
  rw [h]; simp

theorem eval_orRT {M : SmtModel} {x y : SmtTerm}
    (hx : ∃ b, __smtx_model_eval M x = SmtValue.Boolean b)
    (hy : ∃ b, __smtx_model_eval M y = SmtValue.Boolean b) :
    __smtx_model_eval M (orRT x y) =
      __smtx_model_eval_or (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  unfold orRT
  split_ifs <;> subst_vars <;>
    simp_all [__smtx_model_eval, __smtx_model_eval_or, native_or]

theorem eval_andRT {M : SmtModel} {x y : SmtTerm}
    (hx : ∃ b, __smtx_model_eval M x = SmtValue.Boolean b)
    (hy : ∃ b, __smtx_model_eval M y = SmtValue.Boolean b) :
    __smtx_model_eval M (andRT x y) =
      __smtx_model_eval_and (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  unfold andRT
  split_ifs <;> subst_vars <;>
    simp_all [__smtx_model_eval, __smtx_model_eval_and, native_and]

theorem eval_impRT {M : SmtModel} {x y : SmtTerm}
    (hx : ∃ b, __smtx_model_eval M x = SmtValue.Boolean b)
    (hy : ∃ b, __smtx_model_eval M y = SmtValue.Boolean b) :
    __smtx_model_eval M (impRT x y) =
      __smtx_model_eval_imp (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  unfold impRT
  split_ifs <;> subst_vars <;>
    simp_all [__smtx_model_eval, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, native_or, native_not]

/-- Reducing a term that has a sort with `redMW` keeps its value. -/
theorem otherTester_sub {L K : List (SmtTerm × Bool)} (hL : ∀ p ∈ L, p ∈ K)
    {s : SmtEval.native_String} {d : SmtDatatypeDecl} {i : SmtEval.native_Nat} {x : SmtTerm}
    (h : otherTester L s d i x = true) : otherTester K s d i x = true := by
  obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨p, hL p hp, hb⟩

theorem eval_ifLookup {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : Bool}
    {t x : SmtTerm} (h : __smtx_model_eval M x = __smtx_model_eval M t) :
    __smtx_model_eval M (if c = true then lookupOr K t x else x) = __smtx_model_eval M t := by
  split
  · exact eval_lookupOr hK h
  · exact h

theorem eval_redMI (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {pre : Std.HashSet UInt64} {tm : TesterMap}
    (htm : ∀ k p, p ∈ tm.getD k [] → p ∈ K) (t : SmtTerm) :
    __smtx_model_eval M (redMI (litMap K) pre tm t) = __smtx_model_eval M t := by
  cases t
  case ite c a b =>
    simp only [redMI, lookupOrP_eq]
    apply eval_ifLookup hK
    have hc := eval_redMI hty hwf hK (pre := pre) htm c
    split
    · next h => rw [h] at hc; simp only [__smtx_model_eval, ← hc, eval_redMI hty hwf hK (pre := pre) htm a]; rfl
    · next h => rw [h] at hc; simp only [__smtx_model_eval, ← hc, eval_redMI hty hwf hK (pre := pre) htm b]; rfl
    · split
      · next hab =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
        obtain ⟨bc, hbc⟩ := eval_bool hty hwf hab.2
        have e1 := eval_redMI hty hwf hK (pre := pre) htm a
        have e2 : __smtx_model_eval M (redMI (litMap K) pre tm a) = __smtx_model_eval M b := by
          rw [hab.1]; exact eval_redMI hty hwf hK (pre := pre) htm b
        simp only [__smtx_model_eval, hbc]
        cases bc
        · simp only [__smtx_model_eval_ite]; exact e2
        · simp only [__smtx_model_eval_ite]; exact e1
      · simp only [__smtx_model_eval, hc, eval_redMI hty hwf hK (pre := pre) htm a, eval_redMI hty hwf hK (pre := pre) htm b]
  case not x =>
    simp only [redMI, lookupOrP_eq]
    apply eval_ifLookup hK
    have hx := eval_redMI hty hwf hK (pre := pre) htm x
    split
    · next b h => rw [h] at hx; simp only [__smtx_model_eval, ← hx]; rfl
    · simp only [__smtx_model_eval, hx]
  case or x y =>
    simp only [redMI, lookupOrP_eq]
    apply eval_ifLookup hK
    rw [eval_orR hty hwf, eval_redMI hty hwf hK (pre := pre) htm x, eval_redMI hty hwf hK (pre := pre) htm y]; rfl
  case and x y =>
    simp only [redMI, lookupOrP_eq]
    apply eval_ifLookup hK
    rw [eval_andR hty hwf, eval_redMI hty hwf hK (pre := pre) htm x, eval_redMI hty hwf hK (pre := pre) htm y]; rfl
  case imp x y =>
    simp only [redMI, lookupOrP_eq]
    apply eval_ifLookup hK
    rw [eval_impR hty hwf, eval_redMI hty hwf hK (pre := pre) htm x, eval_redMI hty hwf hK (pre := pre) htm y]; rfl
  case eq x y =>
    simp only [redMI, lookupOrP_eq]
    apply eval_ifLookup hK
    have hx := eval_redMI hty hwf hK (pre := pre) htm x
    have hy := eval_redMI hty hwf hK (pre := pre) htm y
    unfold eqR
    split
    · next h =>
      rw [h] at hx
      simp only [__smtx_model_eval, ← hx, ← hy, eval_eq_self]
    · next hne =>
      split
      · next i j hi hj =>
        rw [hi] at hx hne
        rw [hj] at hy hne
        have hij : i ≠ j := fun e => hne (by rw [e])
        simp only [__smtx_model_eval, ← hx, ← hy, __smtx_model_eval_eq, native_veq]
        simp [hij]
      · simp only [__smtx_model_eval, hx, hy]
  case Apply f x =>
    cases f
    case DtTester s d i =>
      simp only [redMI, lookupOrP_eq]
      apply eval_ifLookup hK
      split
      · next h =>
        unfold otherTesterI at h
        rw [otherTesterM_eq] at h
        exact (eval_otherTester hK (otherTester_sub (htm _) h)).symm
      · exact eval_testerR hty hwf s d i x
    case Apply g y =>
      simp only [redMI, lookupOrP_eq]
      apply eval_ifLookup hK
      have hf := eval_redMI hty hwf hK (pre := pre) htm (.Apply g y)
      have hx := eval_redMI hty hwf hK (pre := pre) htm x
      split
      · next g' y' h =>
        rw [h] at hf
        rw [eval_apply_plain M (f := .Apply g' y') rfl, eval_apply_plain M (f := .Apply g y) rfl,
          hx, hf]
      · rw [eval_apply_plain M (f := .Apply g y) rfl, eval_apply_plain M (f := .Apply g y) rfl, hx]
    all_goals
      simp only [redMI, lookupOrP_eq]
      apply eval_ifLookup hK
      simp only [__smtx_model_eval, eval_redMI hty hwf hK (pre := pre) htm x]
  all_goals
    simp only [redMI, lookupOrP_eq]
    exact eval_ifLookup hK (eval_cmpR _)
termination_by structural t

theorem eval_redMW (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {pre : Std.HashSet UInt64} {tm : TesterMap}
    (htm : ∀ k p, p ∈ tm.getD k [] → p ∈ K) (t : SmtTerm)
    (ht : __smtx_typeof t ≠ SmtType.None) :
    __smtx_model_eval M (redMW (litMap K) pre tm t) = __smtx_model_eval M t := by
  cases t
  case ite c a b =>
    obtain ⟨hc, ha, hb⟩ := typeofW_ite ht
    simp only [redMW, lookupOrP_eq]
    apply eval_ifLookup hK
    have ec := eval_redMW hty hwf hK (pre := pre) htm c (typed_of_bool hc)
    split
    · next h => rw [h] at ec; simp only [__smtx_model_eval, ← ec, eval_redMW hty hwf hK (pre := pre) htm a ha]; rfl
    · next h => rw [h] at ec; simp only [__smtx_model_eval, ← ec, eval_redMW hty hwf hK (pre := pre) htm b hb]; rfl
    · split
      · next hab =>
        rw [smtBEq_iff] at hab
        obtain ⟨bc, hbc⟩ := eval_bool hty hwf hc
        have e1 := eval_redMW hty hwf hK (pre := pre) htm a ha
        have e2 : __smtx_model_eval M (redMW (litMap K) pre tm a) = __smtx_model_eval M b := by
          rw [hab]; exact eval_redMW hty hwf hK (pre := pre) htm b hb
        simp only [__smtx_model_eval, hbc]
        cases bc
        · simp only [__smtx_model_eval_ite]; exact e2
        · simp only [__smtx_model_eval_ite]; exact e1
      · simp only [__smtx_model_eval, ec, eval_redMW hty hwf hK (pre := pre) htm a ha, eval_redMW hty hwf hK (pre := pre) htm b hb]
  case not x =>
    have hx' := typeofW_not ht
    simp only [redMW, lookupOrP_eq]
    apply eval_ifLookup hK
    have hx := eval_redMW hty hwf hK (pre := pre) htm x (typed_of_bool hx')
    split
    · next b h => rw [h] at hx; simp only [__smtx_model_eval, ← hx]; rfl
    · simp only [__smtx_model_eval, hx]
  case or x y =>
    obtain ⟨hx, hy⟩ := typeofW_bin (x := x) (y := y) ht
    simp only [redMW, lookupOrP_eq]
    apply eval_ifLookup hK
    have ex := eval_redMW hty hwf hK (pre := pre) htm x (typed_of_bool hx)
    have ey := eval_redMW hty hwf hK (pre := pre) htm y (typed_of_bool hy)
    rw [eval_orRT (ex ▸ eval_bool hty hwf hx) (ey ▸ eval_bool hty hwf hy), ex, ey]; rfl
  case and x y =>
    obtain ⟨hx, hy⟩ := typeofW_bin (x := x) (y := y) ht
    simp only [redMW, lookupOrP_eq]
    apply eval_ifLookup hK
    have ex := eval_redMW hty hwf hK (pre := pre) htm x (typed_of_bool hx)
    have ey := eval_redMW hty hwf hK (pre := pre) htm y (typed_of_bool hy)
    rw [eval_andRT (ex ▸ eval_bool hty hwf hx) (ey ▸ eval_bool hty hwf hy), ex, ey]; rfl
  case imp x y =>
    obtain ⟨hx, hy⟩ := typeofW_bin (x := x) (y := y) ht
    simp only [redMW, lookupOrP_eq]
    apply eval_ifLookup hK
    have ex := eval_redMW hty hwf hK (pre := pre) htm x (typed_of_bool hx)
    have ey := eval_redMW hty hwf hK (pre := pre) htm y (typed_of_bool hy)
    rw [eval_impRT (ex ▸ eval_bool hty hwf hx) (ey ▸ eval_bool hty hwf hy), ex, ey]; rfl
  case eq x y =>
    obtain ⟨htx, hty'⟩ := typeofW_eq ht
    simp only [redMW, lookupOrP_eq]
    apply eval_ifLookup hK
    have hx := eval_redMW hty hwf hK (pre := pre) htm x htx
    have hy := eval_redMW hty hwf hK (pre := pre) htm y hty'
    unfold eqR
    split
    · next h =>
      rw [h] at hx
      simp only [__smtx_model_eval, ← hx, ← hy, eval_eq_self]
    · next hne =>
      split
      · next i j hi hj =>
        rw [hi] at hx hne
        rw [hj] at hy hne
        have hij : i ≠ j := fun e => hne (by rw [e])
        simp only [__smtx_model_eval, ← hx, ← hy, __smtx_model_eval_eq, native_veq]
        simp [hij]
      · simp only [__smtx_model_eval, hx, hy]
  case Apply f x =>
    cases f
    case DtTester s d i =>
      simp only [redMW, lookupOrP_eq]
      apply eval_ifLookup hK
      split
      · next h =>
        unfold otherTesterI at h
        rw [otherTesterM_eq] at h
        exact (eval_otherTester hK (otherTester_sub (htm _) h)).symm
      · exact eval_testerR hty hwf s d i x
    case Apply g y =>
      have hx := eval_redMW hty hwf hK (pre := pre) htm x (typeofW_app ht)
      have hf := eval_redMW hty hwf hK (pre := pre) htm (.Apply g y) (typeofW_app_fun ht)
      simp only [redMW, lookupOrP_eq]
      apply eval_ifLookup hK
      split
      · next g' y' h =>
        rw [h] at hf
        rw [eval_apply_plain M (f := .Apply g' y') rfl, eval_apply_plain M (f := .Apply g y) rfl,
          hx, hf]
      · rw [eval_apply_plain M (f := .Apply g y) rfl, eval_apply_plain M (f := .Apply g y) rfl, hx]
    all_goals
      have hx := eval_redMW hty hwf hK (pre := pre) htm x (typeofW_app ht)
      simp only [redMW, lookupOrP_eq]
      apply eval_ifLookup hK
      simp only [__smtx_model_eval, hx]
  all_goals
    simp only [redMW]
    exact eval_redMI hty hwf hK (pre := pre) htm _
termination_by structural t

/-- `eqSidesW` with a reduction that keeps the values of the terms `P` holds of, a property that
the operands of a conjunction or an equality inherit. -/
theorem kSound_eqSidesW {M : SmtModel} {r : SmtTerm → SmtTerm} (P : SmtTerm → Prop)
    (hr : ∀ t, P t → __smtx_model_eval M (r t) = __smtx_model_eval M t)
    (hand : ∀ x y, P (.and x y) → P x ∧ P y) (heq : ∀ x y, P (.eq x y) → P x ∧ P y) :
    ∀ (t : SmtTerm), P t → __smtx_model_eval M t = SmtValue.Boolean true →
      KSound M (eqSidesW r t) := by
  intro t hP h
  rw [eqSidesW.eq_def]
  split
  · next x y =>
    obtain ⟨hx, hy⟩ := heq x y hP
    refine kSound_append ?_ ?_
    · split
      · next v hv =>
        have hy' : __smtx_model_eval M y = SmtValue.Boolean v := by
          rw [← hr y hy, hv]; rfl
        exact lits_sound x v (eval_eq_bool h hy')
      · intro p hp; cases hp
    · split
      · next v hv =>
        have hx' : __smtx_model_eval M x = SmtValue.Boolean v := by
          rw [← hr x hx, hv]; rfl
        exact lits_sound y v (eval_eq_bool (eval_eq_symm h ⟨v, hx'⟩) hx')
      · intro p hp; cases hp
  · next x y =>
    obtain ⟨hx, hy⟩ := hand x y hP
    simp only [__smtx_model_eval] at h
    have hb := and_eq_true' h
    exact kSound_append (kSound_eqSidesW P hr hand heq x hx hb.1)
      (kSound_eqSidesW P hr hand heq y hy hb.2)
  · intro p hp; cases hp

/-- The literals of `clauseLitsT`, with a reduction `rT` that keeps the values of the terms that
have a sort and one `r` that keeps all values, from a clause that has a sort and holds. -/
theorem kSound_clauseLitsT {M : SmtModel} {rT r : SmtTerm → SmtTerm}
    (hrT : ∀ t, __smtx_typeof t ≠ SmtType.None → __smtx_model_eval M (rT t) = __smtx_model_eval M t)
    (hr : ∀ t, __smtx_model_eval M (r t) = __smtx_model_eval M t) {t : SmtTerm}
    (ht : __smtx_typeof t ≠ SmtType.None) (h : __smtx_model_eval M t = SmtValue.Boolean true) :
    KSound M (clauseLitsT rT r t) := by
  have hT := kSound_eqSidesW (M := M) (r := rT) (fun t => __smtx_typeof t ≠ SmtType.None) hrT
    (fun x y h => by
      obtain ⟨hx, hy⟩ := typeofW_bin (x := x) (y := y) h
      exact ⟨typed_of_bool hx, typed_of_bool hy⟩)
    (fun x y h => typeofW_eq h)
  have hR := kSound_eqSidesW (M := M) (r := r) (fun _ => True) (fun t _ => hr t)
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => ⟨trivial, trivial⟩)
  have side : ∀ q, __smtx_typeof q ≠ SmtType.None →
      __smtx_model_eval M q = SmtValue.Boolean true →
      KSound M ((lits q true ++ eqSidesW rT q) ++ (lits (rT q) true ++ eqSidesW r (rT q))) :=
    fun q hq hq' => kSound_append (kSound_append (lits_sound q true hq') (hT q hq hq'))
      (kSound_append (lits_sound _ true ((hrT q hq).trans hq'))
        (hR _ trivial ((hrT q hq).trans hq')))
  cases t
  case imp a q =>
    obtain ⟨ha, hq⟩ := typeofW_bin (x := a) (y := q) ht
    simp only [clauseLitsT]
    simp only [__smtx_model_eval] at h
    have ea := hrT a (typed_of_bool ha)
    have eq := hrT q (typed_of_bool hq)
    refine kSound_append ?_ ?_
    · split
      · next hr' =>
        rw [hr'] at ea
        have hq' : __smtx_model_eval M q = SmtValue.Boolean true := by
          rcases imp_true h with h' | h'
          · rw [← ea] at h'; cases h'
          · exact h'
        exact side q (typed_of_bool hq) hq'
      · intro p hp; cases hp
    · split
      · next hr' =>
        rw [hr'] at eq
        have ha' : __smtx_model_eval M a = SmtValue.Boolean false := by
          rcases imp_true h with h' | h'
          · exact h'
          · rw [← eq] at h'; cases h'
        exact lits_sound a false ha'
      · intro p hp; cases hp
  all_goals
    simp only [clauseLitsT]
    exact side _ ht h

theorem kSound_propagate (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ (n : Nat) {K : List (SmtTerm × Bool)}, KSound M K → KSound M (propagate C n K)
  | 0, _, hK => hK
  | n + 1, K, hK => by
    have hU := kSound_withUnits hty hwf (kSound_append (K := C.flatMap (clauseLits K))
      (fun p hp => by
        obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
        exact kSound_clauseLits hty hwf hK (hC c hc) p hp) hK)
    simp only [propagate]
    split
    · exact hK
    · refine kSound_propagate hty hwf hC n (kSound_append (fun p hp => ?_) hK)
      exact hU p (List.mem_of_mem_filter (List.mem_eraseDups.mp hp))

theorem litBEq_iff (a b : SmtTerm × Bool) : litBEq.beq a b = true ↔ a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  show (smtBEq.beq a1 b1 && a2 == b2) = true ↔ _
  rw [Bool.and_eq_true, smtBEq_iff, beq_iff_eq, Prod.mk.injEq]

theorem litBEq_lawful : @LawfulBEq _ litBEq := by
  letI := litBEq
  exact { eq_of_beq := fun h => (litBEq_iff _ _).mp h, rfl := (litBEq_iff _ _).mpr rfl }

theorem contains_insertSet : ∀ (L : List (SmtTerm × Bool)) (s : LitSet) (p : SmtTerm × Bool),
    (insertSet L s).contains p = true → p ∈ L ∨ s.contains p = true
  | [], _, _, h => .inr h
  | a :: L, s, p, h => by
    rcases contains_insertSet L (s.insert a) p h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · letI := litBEq
      letI := litHash
      haveI := litBEq_lawful
      rw [Std.HashSet.contains_insert] at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rw [(litBEq_iff _ _).mp h]
        exact .inl (List.mem_cons_self ..)
      · exact .inr h

/-- The table and the set of `L` are those of its literals. -/
def Lits.Ok (L : Lits) : Prop := L.m = litMap L.K ∧ (∀ p, L.s.contains p = true → p ∈ L.K) ∧
  ∀ k p, p ∈ L.tm.getD k [] → p ∈ L.K

theorem mem_insT {tm : TesterMap} {q p : SmtTerm × Bool} {k : UInt64}
    (h : p ∈ (insT tm q).getD k []) : p = q ∨ p ∈ tm.getD k [] := by
  unfold insT at h
  split at h
  · rw [Std.HashMap.getD_insert] at h
    split at h
    · next hk =>
      rw [beq_iff_eq] at hk
      rcases List.mem_cons.mp h with h | h
      · exact .inl h
      · exact .inr (hk ▸ h)
    · exact .inr h
  · exact .inr h

theorem mem_insertTesters : ∀ (L : List (SmtTerm × Bool)) (tm : TesterMap) (k : UInt64)
    (p : SmtTerm × Bool), p ∈ (insertTesters L tm).getD k [] → p ∈ L ∨ p ∈ tm.getD k []
  | [], _, _, _, h => .inr h
  | q :: L, tm, k, p, h => by
    rcases mem_insertTesters L (insT tm q) k p h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases mem_insT h with h | h
      · exact .inl (h ▸ List.mem_cons_self ..)
      · exact .inr h

theorem Lits.ok_of (K : List (SmtTerm × Bool)) : (Lits.of K).Ok := by
  refine ⟨rfl, fun p h => ?_, fun k p h => ?_⟩
  · rcases contains_insertSet K ∅ p h with h | h
    · exact h
    · simp [Std.HashSet.contains_empty] at h
  · rcases mem_insertTesters K ∅ k p h with h | h
    · exact h
    · simp at h

theorem Lits.ok_add {L : Lits} (h : L.Ok) (new : List (SmtTerm × Bool)) : (L.add new).Ok := by
  refine ⟨?_, fun p hp => ?_, fun k p hp => ?_⟩
  · show insertLits new L.m = litMap (new ++ L.K)
    rw [h.1, insertLits_litMap]
  · rcases contains_insertSet new L.s p hp with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (h.2.1 p h')
  · rcases mem_insertTesters new L.tm k p hp with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (h.2.2 k p h')

theorem kSound_stepX (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {C : Array SmtTerm} (hA : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true)
    {T : Array Bool}
    (hT : ∀ (i : Nat) (c : SmtTerm), C[i]? = some c → T[i]?.getD false = true →
      __smtx_typeof c ≠ .None)
    (todo : List Nat) {L : Lits} (hL : L.Ok) (hK : KSound M L.K) :
    KSound M (stepX C T todo L) := by
  intro p hp
  have hp := List.mem_of_mem_filter (mem_dedupLits hp)
  obtain ⟨i, _, hp⟩ := List.mem_flatMap.mp hp
  split at hp
  · next c hc =>
    split at hp
    · next hti =>
      rw [hL.1] at hp
      exact kSound_clauseLitsT (eval_redMW hty hwf hK hL.2.2) (eval_redMI hty hwf hK hL.2.2)
        (hT i c hc hti) (hA c (Array.mem_of_getElem? hc)) p hp
    · rw [hL.1, redM_fun, clauseLitsW_red] at hp
      exact kSound_clauseLits hty hwf hK (hA c (Array.mem_of_getElem? hc)) p hp
  · cases hp

theorem kSound_unitsI (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {L : Lits}
    (hL : L.Ok) (hK : KSound M L.K) : KSound M (unitsI L) := by
  intro p hp
  have hp := List.mem_of_mem_filter (mem_dedupLits hp)
  rw [hL.1, redM_fun, unitLitsW_red] at hp
  exact kSound_unitLits hty hwf hK p hp

theorem kSound_propagateI (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {C : Array SmtTerm} (hA : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true)
    {T : Array Bool}
    (hT : ∀ (i : Nat) (c : SmtTerm), C[i]? = some c → T[i]?.getD false = true →
      __smtx_typeof c ≠ .None)
    (idx : ClauseIndex) :
    ∀ (n : Nat) (todo : List Nat) (L : Lits), L.Ok → KSound M L.K →
      (propagateI C T idx n todo L).Ok ∧ KSound M (propagateI C T idx n todo L).K
  | 0, _, _, hL, hK => ⟨hL, hK⟩
  | n + 1, todo, L, hL, hK => by
    have hL1 := Lits.ok_add hL (stepX C T todo L)
    have hK1 : KSound M (L.add (stepX C T todo L)).K :=
      kSound_append (kSound_stepX hty hwf hA hT todo hL hK) hK
    have hL2 := Lits.ok_add hL1 (unitsI (L.add (stepX C T todo L)))
    have hK2 : KSound M ((L.add (stepX C T todo L)).add (unitsI (L.add (stepX C T todo L)))).K :=
      kSound_append (kSound_unitsI hty hwf hL1 hK1) hK1
    simp only [propagateI]
    split
    · exact ⟨hL2, hK2⟩
    · exact kSound_propagateI hty hwf hA hT idx n _ _ hL2 hK2

theorem conflictOn_false {M : SmtModel} {d K : List (SmtTerm × Bool)} {s : LitSet}
    (hd : ∀ p ∈ d, p ∈ K) (hs : ∀ p, s.contains p = true → p ∈ K) (hK : KSound M K)
    (h : conflictOn d s = true) : False := by
  simp only [conflictOn, List.any_eq_true] at h
  obtain ⟨⟨t, b⟩, hm, hc⟩ := h
  have h1 := hK _ (hd _ hm)
  have h2 := hK _ (hs _ hc)
  simp only at h1 h2
  rw [h1] at h2
  cases b <;> cases h2

theorem closeI_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {D : Clauses}
    (hA : ∀ c ∈ D.A, __smtx_model_eval M c = SmtValue.Boolean true) (todo : List Nat)
    {L : Lits} (hL : L.Ok) (hK : KSound M L.K) (chk : Lits → List Nat) {cf : Lits → Bool}
    (hcf : ∀ L', L'.Ok → KSound M L'.K → cf L' = true → False) :
    (closeI D todo L chk cf).1.Ok ∧ KSound M (closeI D todo L chk cf).1.K ∧
      ((closeI D todo L chk cf).2 = true → False) := by
  obtain ⟨h1, h2⟩ := kSound_propagateI hty hwf hA D.typed D.idx (D.C.length + 1) todo L hL hK
  refine ⟨h1, h2, fun h => ?_⟩
  simp only [closeI, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨i, _, hi⟩ | h
  · split at hi
    · next c hc =>
      simp only [decide_eq_true_eq] at hi
      rw [h1.1] at hi
      have : __smtx_model_eval M c = SmtValue.Boolean false := by
        split at hi
        · next ht => rw [← eval_redMW hty hwf h2 h1.2.2 c (D.typed i c hc ht), hi]; rfl
        · rw [← eval_redMI hty hwf h2 h1.2.2 c, hi]; rfl
      rw [hA c (Array.mem_of_getElem? hc)] at this
      cases this
    · cases hi
  · exact hcf _ h1 h2 h

theorem closeEvery_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {D : Clauses}
    (hA : ∀ c ∈ D.A, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    (closeEvery D K).1.Ok ∧ KSound M (closeEvery D K).1.K ∧ ((closeEvery D K).2 = true → False) :=
  closeI_sound hty hwf hA _ (Lits.ok_of K) hK _
    fun _ hL' hK' h => conflictOn_false (fun _ hp => hp) hL'.2.1 hK' h

theorem closeOn_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {D : Clauses}
    (hA : ∀ c ∈ D.A, __smtx_model_eval M c = SmtValue.Boolean true)
    {B : Lits} (hB : B.Ok) (hBK : KSound M B.K) {extra : List (SmtTerm × Bool)}
    (hE : KSound M extra) :
    (closeOn D extra B).1.Ok ∧ KSound M (closeOn D extra B).1.K ∧
      ((closeOn D extra B).2 = true → False) :=
  closeI_sound hty hwf hA _ (Lits.ok_add hB extra) (kSound_append hE hBK) _
    fun _ hL' hK' h => conflictOn_false (fun _ hp => List.mem_of_mem_take hp) hL'.2.1 hK' h

theorem clauses_of_holds {M : SmtModel} {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ c ∈ (Clauses.of C).A, __smtx_model_eval M c = SmtValue.Boolean true :=
  fun c hc => hC c (by simpa [Clauses.of] using hc)

/-- What `verifyD` accepts holds where the literals `d` and `K` have their values. -/
theorem verifyD_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel} (hM : Good eqs M)
    (hwf : model_wf M) : ∀ (φ : SmtTerm) {d K : List (SmtTerm × Bool)} {m : LitMap},
      m = litMap (d ++ K) → KSound M d → KSound M K →
      verifyD eqs d K m φ = true → __smtx_model_eval M φ = SmtValue.Boolean true := by
  intro φ d K m hm hd hK hv
  have hdK := kSound_append hd hK
  cases φ
  case imp p q =>
    simp only [verifyD, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hp, hq⟩, hv⟩ := hv
    simp only [__smtx_model_eval]
    obtain ⟨bp, hbp⟩ := eval_bool hty hwf hp
    obtain ⟨bq, hbq⟩ := eval_bool hty hwf hq
    cases bp
    · rw [hbp, hbq]; cases bq <;> rfl
    · obtain ⟨K', hK', hk⟩ := verifyUnder_sound hty hwf hdK p hv hbp
      rw [hbp, verifyD_sound hty hM hwf q (by rw [List.take_append_drop])
        (fun x hx => hK' x (List.mem_of_mem_take hx))
        (fun x hx => hK' x (List.mem_of_mem_drop hx)) hk]
      rfl
  all_goals
    simp only [verifyD] at hv
    rw [hm, redM_fun] at hv
    refine verify_base hty hM hwf hdK _ ?_
    simp only [Bool.or_eq_true] at hv ⊢
    rcases hv with h | h
    · exact .inl h
    · refine .inr ?_
      simp only [clash, List.any_eq_true] at h ⊢
      obtain ⟨x, hx, h⟩ := h
      exact ⟨x, List.mem_append_left _ hx, h⟩

/-- Literals that have their values don't clash. -/
theorem clash_false (hty : LogosTyping) {eqs : List Equation} {M : SmtModel} (hM : Good eqs M)
    (hwf : model_wf M) {K : List (SmtTerm × Bool)} (hK : KSound M K) (h : clash K = true) :
    False := by
  have := verify_base hty hM hwf hK (.Boolean false) (by simp [h])
  simp [__smtx_model_eval] at this

/-- What `entailsR` accepts holds. -/
theorem entailsR_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel} (hM : Good eqs M)
    (hwf : model_wf M) {R : Lits × Bool} (hR : R.1.Ok) (hRK : KSound M R.1.K)
    (hR2 : R.2 = true → False) {B : List (SmtTerm × Bool)} {φ : SmtTerm}
    (h : entailsR eqs R B φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [entailsR, Bool.or_eq_true] at h
  rcases h with h | h
  · exact verifyD_sound hty hM hwf φ (by rw [List.take_append_drop]; exact hR.1)
      (fun x hx => hRK x (List.mem_of_mem_take hx))
      (fun x hx => hRK x (List.mem_of_mem_drop hx)) h
  · exact (hR2 h).elim

/-- What `splitR` accepts holds. -/
theorem splitR_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel} (hM : Good eqs M)
    (hwf : model_wf M) {D : Clauses}
    (hA : ∀ c ∈ D.A, __smtx_model_eval M c = SmtValue.Boolean true) {φ a : SmtTerm}
    {B : Lits} (hB : B.Ok) (hBK : KSound M B.K) (h : splitR eqs D B φ a = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [splitR, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, ht⟩, hf⟩ := h
  obtain ⟨b, hb⟩ := eval_bool hty hwf ha
  have hE : KSound M [(a, b)] := by
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact hb
  obtain ⟨h1, h2, h3⟩ := closeOn_sound hty hwf hA hB hBK hE
  cases b
  · exact entailsR_sound hty hM hwf h1 h2 h3 hf
  · exact entailsR_sound hty hM hwf h1 h2 h3 ht

/-- What `searchR` accepts holds. -/
theorem searchR_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel} (hM : Good eqs M)
    (hwf : model_wf M) {D : Clauses}
    (hA : ∀ c ∈ D.A, __smtx_model_eval M c = SmtValue.Boolean true)
    {R : Lits × Bool} (hR : R.1.Ok) (hRK : KSound M R.1.K) (hR2 : R.2 = true → False)
    {B : List (SmtTerm × Bool)} {as : List SmtTerm} {φ : SmtTerm}
    (h : searchR eqs D R B as φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [searchR, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨a, _, _, h⟩
  · exact entailsR_sound hty hM hwf hR hRK hR2 h
  · exact splitR_sound hty hM hwf hA hR hRK h

theorem imp_of_premise (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {p q : SmtTerm}
    (hp : __smtx_typeof p = .Bool) (hq : __smtx_typeof q = .Bool)
    (h : __smtx_model_eval M p = SmtValue.Boolean true →
      __smtx_model_eval M q = SmtValue.Boolean true) :
    __smtx_model_eval M (.imp p q) = SmtValue.Boolean true := by
  obtain ⟨b, hb⟩ := eval_bool hty hwf hp
  cases b
  · obtain ⟨c, hc⟩ := eval_bool hty hwf hq
    simp only [__smtx_model_eval, hb, hc, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, native_or, native_not]
    rfl
  · simp only [__smtx_model_eval, hb, h hb, __smtx_model_eval_imp]
    rfl

theorem baseOfD_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel} (hM : Good eqs M)
    (hwf : model_wf M) {D : Clauses}
    (hA : ∀ c ∈ D.A, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    (baseOfD D K).1.Ok ∧ KSound M (baseOfD D K).1.K ∧ ((baseOfD D K).2 = true → False) := by
  obtain ⟨h1, h2, h3⟩ := closeEvery_sound hty hwf hA hK
  refine ⟨h1, h2, fun h => ?_⟩
  simp only [baseOfD, Bool.or_eq_true] at h
  rcases h with h | h
  · exact h3 h
  · exact clash_false hty hM hwf h2 h

/-- What `splitP` accepts holds. -/
theorem splitP_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel} (hM : Good eqs M)
    (hwf : model_wf M) {D : Clauses}
    (hA : ∀ c ∈ D.A, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {φ a : SmtTerm}
    (h : splitP eqs D K φ a = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [splitP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, ht⟩, hf⟩ := h
  obtain ⟨b, hb⟩ := eval_bool hty hwf ha
  have hE : KSound M ((a, b) :: K) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hb
    · exact hK p hp
  obtain ⟨h1, h2, h3⟩ := baseOfD_sound hty hM hwf hA hE
  cases b
  · exact entailsR_sound hty hM hwf h1 h2 h3 hf
  · exact entailsR_sound hty hM hwf h1 h2 h3 ht

/-- What `plainP` accepts holds. -/
theorem plainP_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel} (hM : Good eqs M)
    (hwf : model_wf M) {D : Clauses}
    (hA : ∀ c ∈ D.A, __smtx_model_eval M c = SmtValue.Boolean true) {ps : List SmtTerm}
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {φ : SmtTerm}
    (h : plainP eqs D ps K φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [plainP, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨a, _, h⟩ | h
  · exact splitP_sound hty hM hwf hA hK h
  · cases φ
    all_goals try (simp at h; done)
    rename_i x y
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true] at h
    obtain ⟨⟨hp, hq⟩, h⟩ := h
    exact imp_of_premise hty hwf hp hq fun hb => by
      have hE := kSound_append (lits_sound _ true hb) hK
      rcases h with h | ⟨a, _, h⟩
      · obtain ⟨h1, h2, h3⟩ := baseOfD_sound hty hM hwf hA hE
        exact entailsR_sound hty hM hwf h1 h2 h3 h
      · exact splitP_sound hty hM hwf hA hE h

/-- What `entailedBy` accepts holds. -/
theorem entailedBy_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel}
    (hM : Good eqs M) (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {φ : SmtTerm} (h : entailedBy eqs C K φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  have hC' : ∀ c ∈ C.filter noBinder, __smtx_model_eval M c = SmtValue.Boolean true :=
    fun c hc => hC c (List.mem_of_mem_filter hc)
  obtain ⟨hB1, hB2, hB3⟩ := closeEvery_sound hty hwf (clauses_of_holds hC') hK
  have hB3' : (baseOf (C.filter noBinder) K).2 = true → False := by
    intro h
    simp only [baseOf, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hB3 h
    · exact clash_false hty hM hwf hB2 h
  have hA := clauses_of_holds (M := M)
    (C := openClauses (C.filter noBinder) (baseOf (C.filter noBinder) K).1.K)
    fun c hc => hC' c (List.mem_of_mem_filter hc)
  simp only [entailedBy, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  swap
  · exact plainP_sound hty hM hwf (clauses_of_holds hC') hK h
  rcases h with h | h
  · exact searchR_sound (R := baseOf (C.filter noBinder) K) hty hM hwf hA hB1 hB2 hB3' h
  · cases φ
    all_goals try (simp at h; done)
    rename_i x y
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, hq⟩, h⟩ := h
    exact imp_of_premise hty hwf hp hq fun hb =>
      have hO := closeOn_sound hty hwf hA hB1 hB2 (lits_sound _ true hb)
      searchR_sound hty hM hwf hA hO.1 hO.2.1 hO.2.2 h

end Inox
