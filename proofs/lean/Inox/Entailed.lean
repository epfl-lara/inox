/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Instances
public import Inox.Refute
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
# Facts that the clauses before them entail

A fact may follow from the base clauses and the clauses of the fresh-symbol steps alone, by
propositional reasoning that `verify` doesn't do: the value of a constant that a chain of
definitions gives, through the conclusions of implications whose premises hold. `entailedBy`
decides it by refutation, on the numbered subterms of the clauses (`Inox/Refute.lean`): the fact
is given the value `false`, and it follows if the values that the clauses then give are
contradictory, maybe under each value of some atoms, or if `verifyD` accepts it from them.
-/

namespace Inox

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend

/-- `m` with the values of the literals `L`, the first of a term winning: `litMap (L ++ K)`,
from `litMap K`, hashing only the literals of `L`. -/
def insertLits (L : List (SmtTerm × Bool)) (m : LitMap) : LitMap :=
  L.foldr (fun p m => m.insert p.1 p.2) m

theorem insertLits_litMap (L K : List (SmtTerm × Bool)) :
    insertLits L (litMap K) = litMap (L ++ K) := by
  simp only [insertLits, litMap, List.foldr_append]

/-! ## The entailment -/

/-- `verifyUnder` with the table `m` of the literals `K`: `k` is given the literals that `p` being
true makes known, without `K`, and they are found by adding them to `m`, not by building a table
of them with `K` again. -/
def verifyUnderM (k : List (SmtTerm × Bool) → Bool) (K : List (SmtTerm × Bool)) (m : LitMap) :
    SmtTerm → Bool
  | .or p1 p2 => verifyUnderM k K m p1 && verifyUnderM k K m p2
  | p => redM m K p = .Boolean false ||
      (let L := lits (redM m K p) true ++ lits p true
       k (unitLitsW (redM (insertLits L m) (L ++ K)) (L ++ K) ++ L))

/-- `verifyUnderM`, with the table of `K`, is `verifyUnder` whose `k` reads the literals before
`K`. -/
theorem verifyUnderM_eq (k : List (SmtTerm × Bool) → Bool) (K : List (SmtTerm × Bool)) :
    ∀ p, verifyUnderM k K (litMap K) p =
      verifyUnder (fun K' => k (K'.take (K'.length - K.length))) K p := by
  intro p
  have h : ∀ U A B : List (SmtTerm × Bool),
      (U ++ (A ++ (B ++ K))).take ((U ++ (A ++ (B ++ K))).length - K.length) = U ++ (A ++ B) := by
    intro U A B
    have e : U ++ (A ++ (B ++ K)) = (U ++ (A ++ B)) ++ K := by simp only [List.append_assoc]
    rw [e, List.length_append, Nat.add_sub_cancel]
    exact List.take_left' rfl
  cases p
  case or p1 p2 =>
    simp only [verifyUnderM, verifyUnder, verifyUnderM_eq k K p1, verifyUnderM_eq k K p2]
  all_goals
    simp only [verifyUnderM, verifyUnder, redM_fun, insertLits_litMap, unitLitsW_red, withUnits,
      List.append_assoc, h]

/-- `verify` under the literals `d ++ K`, whose table is `m`, searching only those of `d` for a
clash: those of `K` were searched once, where they were made known. -/
def verifyD (eqs : List Equation) (d K : List (SmtTerm × Bool)) (m : LitMap) : SmtTerm → Bool
  | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      verifyUnderM (fun pre => verifyD eqs (pre ++ d) K (insertLits pre m) q) (d ++ K) m p
  | φ => decide (redM m (d ++ K) φ = .Boolean true) || eqInst eqs φ ||
      mpInst eqs (d ++ K) φ || congEq (d ++ K) φ || setSplit (d ++ K) φ || clash d

/-! ## A small table over a shared one

`leafD` adds the literals of a leaf of a search to the table of those of the cache, which every
leaf shares: adding them to it would copy it, and grow it, at each leaf. `LitO` keeps them in a
table of their own, over the shared one. -/

/-- The table `top` over the table `base`: a term has its value in `top`, else that in `base`. -/
structure LitO where
  top : LitMap
  base : LitMap

/-- The value of `t` in `m`. -/
@[inline] def LitO.get? (m : LitO) (t : SmtTerm) : Option Bool :=
  match m.top[t]? with
  | some b => some b
  | none => m.base[t]?

/-- `m` with the values of the literals `L`, the first of a term winning. -/
def LitO.ins (L : List (SmtTerm × Bool)) (m : LitO) : LitO := ⟨insertLits L m.top, m.base⟩

/-- The table `mb`, with nothing over it. -/
def LitO.over (mb : LitMap) : LitO := ⟨∅, mb⟩

/-- `m` gives the values that the literals `K` give. -/
def LitO.Of (m : LitO) (K : List (SmtTerm × Bool)) : Prop := ∀ t, m.get? t = known K t

theorem known_append (L K : List (SmtTerm × Bool)) (t : SmtTerm) :
    known (L ++ K) t = match known L t with
      | some b => some b
      | none => known K t := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.cons_append, known]
    by_cases h : p.1 = t <;> simp [h, ih]

theorem insertLits_get (L : List (SmtTerm × Bool)) (m : LitMap) (t : SmtTerm) :
    (insertLits L m)[t]? = match known L t with
      | some b => some b
      | none => m[t]? := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    show ((insertLits L m).insert p.1 p.2)[t]? = _
    rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _
      (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
      (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful), ih]
    simp only [known, smtBEq_iff]
    by_cases h : p.1 = t <;> simp [h]

theorem LitO.ins_of {m : LitO} {K : List (SmtTerm × Bool)} (h : m.Of K)
    (L : List (SmtTerm × Bool)) : (m.ins L).Of (L ++ K) := by
  intro t
  have ht := h t
  simp only [LitO.get?, LitO.ins] at ht ⊢
  rw [insertLits_get, known_append]
  cases known L t <;> simp [ht]

theorem LitO.over_of (K : List (SmtTerm × Bool)) : (LitO.over (litMap K)).Of K := by
  intro t
  simp only [LitO.get?, LitO.over, Std.HashMap.getElem?_empty, litMap_get]

/-- `lookupOrL`, in the table `m`. -/
@[inline] def lookupOrO (m : LitO) (t : SmtTerm) (r : Unit → SmtTerm) : SmtTerm :=
  match m.get? t with
  | some b => .Boolean b
  | none => r ()

theorem lookupOrO_eq {m : LitO} {K : List (SmtTerm × Bool)} (h : m.Of K) (t : SmtTerm)
    (r : Unit → SmtTerm) : lookupOrO m t r = lookupOr K t (r ()) := by
  unfold lookupOrO lookupOr
  rw [h t]
  cases known K t <;> rfl

/-- `redM`, in the table `m`. -/
def redO (m : LitO) (K : List (SmtTerm × Bool)) : SmtTerm → SmtTerm
  | .ite c a b => lookupOrO m (.ite c a b) fun _ => (match redO m K c with
    | .Boolean true => redO m K a
    | .Boolean false => redO m K b
    | c' =>
      let ra := redO m K a
      let rb := redO m K b
      if ra = rb && __smtx_typeof c = .Bool then ra
      else .ite c' ra rb)
  | .not x => lookupOrO m (.not x) fun _ => (match redO m K x with
    | .Boolean b => .Boolean (SmtEval.native_not b)
    | x' => .not x')
  | .or x y => lookupOrO m (.or x y) fun _ => (orR (redO m K x) (redO m K y))
  | .and x y => lookupOrO m (.and x y) fun _ => (andR (redO m K x) (redO m K y))
  | .imp x y => lookupOrO m (.imp x y) fun _ => (impR (redO m K x) (redO m K y))
  | .eq x y =>
    lookupOrO m (.eq x y) fun _ =>
      (eqR (redO m K x) (redO m K y))
  | .Apply (.DtTester s d i) x => lookupOrO m (.Apply (.DtTester s d i) x) fun _ =>
    (if otherTesterM K s d i x then .Boolean false else testerR s d i x)
  | .Apply (.Apply g y) x => lookupOrO m (.Apply (.Apply g y) x) fun _ =>
    (match redO m K (.Apply g y) with
    | .Apply g' y' => .Apply (.Apply g' y') (redO m K x)
    | _ => .Apply (.Apply g y) (redO m K x))
  | .Apply f x => lookupOrO m (.Apply f x) fun _ => (.Apply f (redO m K x))
  | t => lookupOrO m t fun _ => (cmpR t)

theorem redO_eq {m : LitO} {K : List (SmtTerm × Bool)} (h : m.Of K) (t : SmtTerm) :
    redO m K t = red K t := by
  fun_induction red K t <;> simp only [redO, lookupOrO_eq h, otherTesterM_eq, *] <;> rfl

theorem redO_fun {m : LitO} {K : List (SmtTerm × Bool)} (h : m.Of K) : redO m K = red K :=
  funext (redO_eq h)

theorem redO_ins {m : LitO} {K : List (SmtTerm × Bool)} (h : m.Of K) (L : List (SmtTerm × Bool)) :
    redO (m.ins L) (L ++ K) = red (L ++ K) :=
  redO_fun (m.ins_of h L)

/-- `verifyUnderM`, in the table `m`. -/
def verifyUnderO (k : List (SmtTerm × Bool) → Bool) (K : List (SmtTerm × Bool)) (m : LitO) :
    SmtTerm → Bool
  | .or p1 p2 => verifyUnderO k K m p1 && verifyUnderO k K m p2
  | p => redO m K p = .Boolean false ||
      (let L := lits (redO m K p) true ++ lits p true
       k (unitLitsW (redO (m.ins L) (L ++ K)) (L ++ K) ++ L))

/-- `verifyUnderO` gives what `verifyUnderM` gives with the table of `K`. -/
theorem verifyUnderO_eq (k : List (SmtTerm × Bool) → Bool) {K : List (SmtTerm × Bool)}
    {m : LitO} (h : m.Of K) : ∀ p, verifyUnderO k K m p = verifyUnderM k K (litMap K) p := by
  intro p
  cases p
  case or p1 p2 =>
    simp only [verifyUnderO, verifyUnderM, verifyUnderO_eq k h p1, verifyUnderO_eq k h p2]
  all_goals
    simp only [verifyUnderO, verifyUnderM, redO_fun h, redO_ins h, redM_fun, insertLits_litMap]

/-- `verifyD`, in the table `m`. -/
def verifyDO (eqs : List Equation) (d K : List (SmtTerm × Bool)) (m : LitO) : SmtTerm → Bool
  | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      verifyUnderO (fun pre => verifyDO eqs (pre ++ d) K (m.ins pre) q) (d ++ K) m p
  | φ => decide (redO m (d ++ K) φ = .Boolean true) || eqInst eqs φ ||
      mpInst eqs (d ++ K) φ || congEq (d ++ K) φ || setSplit (d ++ K) φ || clash d

/-- `verifyDO` gives what `verifyD` gives with the table of `d ++ K`. -/
theorem verifyDO_eq (eqs : List Equation) (K : List (SmtTerm × Bool)) :
    ∀ (φ : SmtTerm) {d : List (SmtTerm × Bool)} {m : LitO}, m.Of (d ++ K) →
      verifyDO eqs d K m φ = verifyD eqs d K (litMap (d ++ K)) φ := by
  intro φ d m h
  cases φ
  case imp p q =>
    simp only [verifyDO, verifyD]
    rw [verifyUnderO_eq _ h]
    congr 2
    funext pre
    rw [verifyDO_eq eqs K q (by simpa only [List.append_assoc] using m.ins_of h pre),
      insertLits_litMap, List.append_assoc]
  all_goals simp only [verifyDO, verifyD, redO_fun h, redM_fun]

/-! ## The testers of a term

`otherTesterM` reads all the literals for each tester that a term has. `TestLits` has the testers that
are true by the term that they test. -/

/-- The literals that make testers true, by the term that they test: those of `top`, and of `base`. -/
abbrev TestTab := @Std.HashMap SmtTerm (List (SmtTerm × Bool)) smtBEq _

/-- The term that the literal `p` makes a tester true of. -/
def testedBy (p : SmtTerm × Bool) : Option SmtTerm := match p with
  | (.Apply (.DtTester _ _ _) x, true) => some x
  | _ => none

/-- `m` with the testers that the literals `K` make true. -/
def insertTests (K : List (SmtTerm × Bool)) (m : TestTab) : TestTab :=
  K.foldl (fun m p => match testedBy p with
    | some x => m.insert x (p :: (m[x]?).getD [])
    | none => m) m

theorem insertTests_other (s : SmtEval.native_String) (d : SmtDatatypeDecl) (i : SmtEval.native_Nat) (x : SmtTerm) :
    ∀ (K : List (SmtTerm × Bool)) (m : TestTab),
      otherTesterM (((insertTests K m)[x]?).getD []) s d i x =
        (otherTesterM K s d i x || otherTesterM ((m[x]?).getD []) s d i x)
  | [], m => rfl
  | p :: K, m => by
    have ih := insertTests_other s d i x K
    unfold insertTests at ih ⊢
    rw [List.foldl_cons, ih]
    have e : otherTesterM (p :: K) s d i x = (otherTesterM [p] s d i x || otherTesterM K s d i x) := by
      simp [otherTesterM]
    rw [e, Bool.or_comm (otherTesterM [p] s d i x), Bool.or_assoc]
    congr 1
    unfold testedBy
    split
    · next x' h =>
      split at h
      · next s' d' j _ =>
        cases h
        rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _ (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
          (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)]
        by_cases hx : x' = x
        · subst hx
          simp [otherTesterM]
        · have hb : @BEq.beq _ smtBEq x' x = false :=
            Bool.eq_false_iff.mpr fun h => hx ((smtBEq_iff _ _).mp h)
          simp [otherTesterM, hb]
      · cases h
    · next h =>
      have hp : otherTesterM [p] s d i x = false := by
        obtain ⟨t, b⟩ := p
        cases b
        · simp [otherTesterM]
        · simp only [otherTesterM, List.any_cons, List.any_nil, Bool.or_false, Bool.true_and]
          split
          · simp at h
          · rfl
      rw [hp, Bool.false_or]

/-- The testers that some literals make true: those that change with the leaf, and those that don't. -/
structure TestLits where
  top : TestTab
  base : TestTab

/-- `otherTesterM`, in the table `T`. -/
def TestLits.other (T : TestLits) (s : SmtEval.native_String) (d : SmtDatatypeDecl) (i : SmtEval.native_Nat)
    (x : SmtTerm) : Bool :=
  otherTesterM ((T.top[x]?).getD []) s d i x || otherTesterM ((T.base[x]?).getD []) s d i x

/-- `T` with the testers of the literals `L`. -/
def TestLits.ins (L : List (SmtTerm × Bool)) (T : TestLits) : TestLits := ⟨insertTests L T.top, T.base⟩

/-- `T` gives what the literals `K` give. -/
def TestLits.Of (T : TestLits) (K : List (SmtTerm × Bool)) : Prop :=
  ∀ s d i x, T.other s d i x = otherTesterM K s d i x

theorem otherTesterM_append (L K : List (SmtTerm × Bool)) (s : SmtEval.native_String) (d : SmtDatatypeDecl)
    (i : SmtEval.native_Nat) (x : SmtTerm) :
    otherTesterM (L ++ K) s d i x = (otherTesterM L s d i x || otherTesterM K s d i x) := List.any_append

theorem TestLits.Of.ins {T : TestLits} {K : List (SmtTerm × Bool)} (h : T.Of K) (L : List (SmtTerm × Bool)) :
    (T.ins L).Of (L ++ K) := by
  intro s d i x
  rw [otherTesterM_append, ← h s d i x]
  simp only [TestLits.other, TestLits.ins, insertTests_other, Bool.or_assoc]

theorem TestLits.of_base (K : List (SmtTerm × Bool)) : TestLits.Of ⟨∅, insertTests K ∅⟩ K := by
  intro s d i x
  simp only [TestLits.other, insertTests_other, Std.HashMap.getElem?_empty]
  simp [otherTesterM]

/-- `redO`, with the testers in the table `T`. -/
def redT (m : LitO) (T : TestLits) : SmtTerm → SmtTerm
  | .ite c a b => lookupOrO m (.ite c a b) fun _ => (match redT m T c with
    | .Boolean true => redT m T a
    | .Boolean false => redT m T b
    | c' =>
      let ra := redT m T a
      let rb := redT m T b
      if ra = rb && __smtx_typeof c = .Bool then ra
      else .ite c' ra rb)
  | .not x => lookupOrO m (.not x) fun _ => (match redT m T x with
    | .Boolean b => .Boolean (SmtEval.native_not b)
    | x' => .not x')
  | .or x y => lookupOrO m (.or x y) fun _ => (orR (redT m T x) (redT m T y))
  | .and x y => lookupOrO m (.and x y) fun _ => (andR (redT m T x) (redT m T y))
  | .imp x y => lookupOrO m (.imp x y) fun _ => (impR (redT m T x) (redT m T y))
  | .eq x y =>
    lookupOrO m (.eq x y) fun _ =>
      (eqR (redT m T x) (redT m T y))
  | .Apply (.DtTester s d i) x => lookupOrO m (.Apply (.DtTester s d i) x) fun _ =>
    (if T.other s d i x then .Boolean false else testerR s d i x)
  | .Apply (.Apply g y) x => lookupOrO m (.Apply (.Apply g y) x) fun _ =>
    (match redT m T (.Apply g y) with
    | .Apply g' y' => .Apply (.Apply g' y') (redT m T x)
    | _ => .Apply (.Apply g y) (redT m T x))
  | .Apply f x => lookupOrO m (.Apply f x) fun _ => (.Apply f (redT m T x))
  | t => lookupOrO m t fun _ => (cmpR t)

theorem redT_fun {T : TestLits} {K : List (SmtTerm × Bool)} (h : T.Of K) (m : LitO) : redT m T = redO m K := by
  funext t
  fun_induction redO m K t <;> simp only [redT, h _ _ _ _, *]

/-- `verifyUnderO`, with the testers in the table `T`. -/
def verifyUnderT (k : List (SmtTerm × Bool) → Bool) (K : List (SmtTerm × Bool)) (m : LitO) (T : TestLits) :
    SmtTerm → Bool
  | .or p1 p2 => verifyUnderT k K m T p1 && verifyUnderT k K m T p2
  | p =>
    let r := redT m T p
    r = .Boolean false ||
      (let L := lits r true ++ lits p true
       k (unitLitsW (redT (m.ins L) (T.ins L)) (L ++ K) ++ L))

theorem verifyUnderT_eq (k : List (SmtTerm × Bool) → Bool) {K : List (SmtTerm × Bool)} (m : LitO) {T : TestLits}
    (h : T.Of K) : ∀ p, verifyUnderT k K m T p = verifyUnderO k K m p := by
  intro p
  cases p
  case or p1 p2 => simp only [verifyUnderT, verifyUnderO, verifyUnderT_eq k m h p1, verifyUnderT_eq k m h p2]
  all_goals simp only [verifyUnderT, verifyUnderO, redT_fun h, redT_fun (h.ins _)]

/-- `verifyDO`, with the testers in the table `T`. -/
def verifyDT (eqs : List Equation) (d K : List (SmtTerm × Bool)) (m : LitO) (T : TestLits) : SmtTerm → Bool
  | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      verifyUnderT (fun pre => verifyDT eqs (pre ++ d) K (m.ins pre) (T.ins pre) q) (d ++ K) m T p
  | φ => decide (redT m T φ = .Boolean true) || eqInst eqs φ ||
      mpInst eqs (d ++ K) φ || congEq (d ++ K) φ || setSplit (d ++ K) φ || clash d

theorem verifyDT_eq (eqs : List Equation) (K : List (SmtTerm × Bool)) :
    ∀ (φ : SmtTerm) {d : List (SmtTerm × Bool)} (m : LitO) {T : TestLits}, T.Of (d ++ K) →
      verifyDT eqs d K m T φ = verifyDO eqs d K m φ := by
  intro φ d m T h
  cases φ
  case imp p q =>
    simp only [verifyDT, verifyDO]
    rw [verifyUnderT_eq _ m h]
    congr 2
    funext pre
    exact verifyDT_eq eqs K q _ (by simpa only [List.append_assoc] using h.ins pre)
  all_goals simp only [verifyDT, verifyDO, redT_fun h]

/-- `verifyD` accepts `φ` from the literals `Kb`, whose table is `mb`, and those of the nodes of
`T` that have a value in `V` and none in the cache `rc`. -/
def leafD (eqs : List Equation) (rc : Refute.RCache) (Kb : List (SmtTerm × Bool)) (mb : LitMap)
    (φ : SmtTerm) (T : Refute.Nodes) (V : Refute.Vals) : Bool :=
  let L := Refute.litsFrom T rc.s.V V
  verifyDT eqs L Kb ((LitO.over mb).ins L) (TestLits.ins L ⟨∅, insertTests Kb ∅⟩) φ

theorem leafD_eq (eqs : List Equation) (rc : Refute.RCache) (Kb : List (SmtTerm × Bool))
    (φ : SmtTerm) (T : Refute.Nodes) (V : Refute.Vals) :
    leafD eqs rc Kb (litMap Kb) φ T V = verifyD eqs (Refute.litsFrom T rc.s.V V) Kb
      (litMap (Refute.litsFrom T rc.s.V V ++ Kb)) φ :=
  (verifyDT_eq eqs Kb φ _ ((TestLits.of_base Kb).ins _)).trans
    (verifyDO_eq eqs Kb φ (LitO.ins_of (LitO.over_of Kb) _))

/-- The definitions that the equalities of `K` that are true give of constants that aren't Booleans. -/
def eqBinds (K : List (SmtTerm × Bool)) : List (SmtEval.native_String × SmtType × SmtTerm) :=
  let bind (x y : SmtTerm) : Option (SmtEval.native_String × SmtType × SmtTerm) := match x with
    | .UConst s T => if decide (Unreserved s) && plainHead y && decide (T ≠ .Bool) &&
        decide (__smtx_typeof x ≠ .None) && decide (__smtx_typeof x ≠ .RegLan) then some (s, T, y)
      else none
    | _ => none
  K.filterMap fun
    | (.eq x y, true) => (bind x y).or (bind y x)
    | _ => none

/-- The literals `K`, with the equalities of their equalities the other way around. -/
def withFlips (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  K ++ K.filterMap fun
    | (.eq x y, b) => some (.eq y x, b)
    | _ => none

/-- `t` under the literals `K`, whose table is `m`, with the definitions `σ` in place, up to `n`
times over. -/
def redDefs (σ : List (SmtEval.native_String × SmtType × SmtTerm)) (m : LitO)
    (K : List (SmtTerm × Bool)) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t => if noBinder t then redDefs σ m K n (redO m K (substSmt σ t)) else t

/-! ### Congruence

The equalities between applications, which define no constant, are read by congruence: `congN` rewrites
the parts of applications and of equalities from the inside out by rules that the equalities give
(`addEq`), and two literals of terms that it makes the same have the same value. -/

/-- The term `t` has the other value than `b`: it is a literal, or it is decided on its own, such as an equality
of sums of numbers (`Refute.decided`). -/
def isOther (t : SmtTerm) (b : Bool) : Bool :=
  decide (t = .Boolean !b) || Refute.decided t == some !b

/-- Rules that replace a term by one of the same value. -/
abbrev TermMap := @Std.HashMap SmtTerm SmtTerm smtBEq _

/-- `t` after up to `n` rules of `ρ` that replace it as a whole. -/
def chase (ρ : TermMap) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t => match ρ[t]? with
    | some u => chase ρ n u
    | none => t

/-- The number that a sum, a difference, a product or the opposite of numbers is, and other terms as
they are. -/
def foldNum : SmtTerm → SmtTerm
  | .plus (.Numeral a) (.Numeral b) => .Numeral (a + b)
  | .plus (.Rational a) (.Rational b) => .Rational (a + b)
  | .neg (.Numeral a) (.Numeral b) => .Numeral (a - b)
  | .neg (.Rational a) (.Rational b) => .Rational (a - b)
  | .mult (.Numeral a) (.Numeral b) => .Numeral (a * b)
  | .mult (.Rational a) (.Rational b) => .Rational (a * b)
  | .uneg (.Numeral a) => .Numeral (-a)
  | .uneg (.Rational a) => .Rational (-a)
  | t => t

/-- `t` with the rules of `ρ` applied to the parts of its applications, equalities, comparisons and
sums, the inner ones first, where sums of numbers are numbers (`foldNum`). -/
def congN (ρ : TermMap) : SmtTerm → SmtTerm
  | .Apply f a =>
    let a' := congN ρ a
    let f' := congN ρ f
    chase ρ 100 (if plainHead f && plainHead f' then .Apply f' a' else .Apply f a')
  | .eq x y => .eq (congN ρ x) (congN ρ y)
  | .lt x y => .lt (congN ρ x) (congN ρ y)
  | .leq x y => .leq (congN ρ x) (congN ρ y)
  | .gt x y => .gt (congN ρ x) (congN ρ y)
  | .geq x y => .geq (congN ρ x) (congN ρ y)
  | .plus x y => chase ρ 100 (foldNum (.plus (congN ρ x) (congN ρ y)))
  | .neg x y => chase ρ 100 (foldNum (.neg (congN ρ x) (congN ρ y)))
  | .mult x y => chase ρ 100 (foldNum (.mult (congN ρ x) (congN ρ y)))
  | .uneg x => chase ρ 100 (foldNum (.uneg (congN ρ x)))
  | t => chase ρ 100 t

/-- The order in which `addEq` keeps the terms of a class: literals, then constants, then
applications. -/
def congRank : SmtTerm → Nat
  | .Numeral _ | .Boolean _ | .Rational _ | .String _ => 0
  | .UConst _ _ => 1
  | .Apply _ _ => 2
  | _ => 3

/-- `ρ` with a rule for the literal `p` where it is a true equality of terms that `ρ` keeps apart, or
an application, which has the value of the literal. Two literals stay apart: their equality is false. -/
def addEq (ρ : TermMap) (p : SmtTerm × Bool) : TermMap :=
  match p with
  | (.eq x y, true) =>
    let x' := congN ρ x
    let y' := congN ρ y
    if smtBEq.beq x' y' || decide (__smtx_typeof x = .None) || decide (__smtx_typeof x = .RegLan) ||
        congRank x' == 0 && congRank y' == 0 then ρ
    else if congRank x' ≤ congRank y' then ρ.insert y' x' else ρ.insert x' y'
  | (.Apply f a, b) => match congN ρ (.Apply f a) with
    | .Boolean _ => ρ
    | t => ρ.insert t (.Boolean b)
  | _ => ρ

/-- The rules of the equalities among the literals `A`, read `n` times over, until they give no
more. -/
def congRules (A : List (SmtTerm × Bool)) : Nat → TermMap → TermMap
  | 0, ρ => ρ
  | n + 1, ρ =>
    let ρ' := A.foldl addEq ρ
    if ρ'.size = ρ.size then ρ' else congRules A n ρ'

/-- The value of the term that the literals of `m` or its reduction give. -/
def valOf (m : LitMap) (t : SmtTerm) : Option Bool :=
  match m[t]? with
  | some b => some b
  | none => match red [] t with
    | .Boolean b => some b
    | _ => Refute.decided t

/-- The value of the tester `t` of a constructor applied to a constructor, or to a field of one, whatever
the sorts of the fields, which `Refute.decided` computes; `other` is that of another term. -/
def testerU (t : SmtTerm) (other : Unit → Option Bool) : Option Bool :=
  match t with
  | .Apply (.DtTester s d i) x =>
    (ctorHead (selU x)).map fun (s', d', j) => decide (SmtTerm.DtCons s' d' j = .DtCons s d i)
  | _ => other ()

/-- `valOf` with the values of testers that `testerU` gives. -/
def valOfU (m : LitMap) (t : SmtTerm) : Option Bool :=
  match m[t]? with
  | some b => some b
  | none => testerU t fun _ => valOf m t

/-- Whether `t` has the other value than `b` once it is reduced (`isOther`), with the values of testers
that `testerU` gives. -/
def isOtherU (t : SmtTerm) (b : Bool) : Bool :=
  testerU t (fun _ => if isOther (red [] t) b then some !b else none) == some !b

/-- The atoms of `T` without a value in `V`, with those that they have by the rules of `ρ` and the
literals of `m`, which `val` gives. -/
def congAdds (val : LitMap → SmtTerm → Option Bool) (T : Refute.Nodes) (V : Refute.Vals) (ρ : TermMap)
    (m : LitMap) : List (Nat × Bool) :=
  (List.range T.size).filterMap fun i => match (T[i]?).map Refute.Node.kind, Refute.valAt V i with
    | some .atom, none => (val m (congN ρ (Refute.termAt T i))).map fun b => (i, b)
    | _, _ => none

/-- `s` with the values that the rules of the nodes give, read from the last to the first and back. -/
def visitAll (T : Refute.Nodes) (s : Refute.PState) : Refute.PState :=
  let l := List.range T.size
  (l.reverse ++ l ++ l.reverse).foldl (Refute.PState.visit T) s

/-- The values that `V` gives the nodes of `T` can't all hold: by congruence, two atoms say opposite
things, or one of them reduces to the other value, or so it is with the values that the atoms without
one then have and those that they give the other nodes, up to `n` times over. `val` gives the values of atoms
(`valOf`), and `other` tells the atoms that reduce to the other value. -/
def congClashBy (val : LitMap → SmtTerm → Option Bool) (other : SmtTerm → Bool → Bool)
    (T : Refute.Nodes) : Nat → Refute.Vals → Bool
  | 0, _ => false
  | n + 1, V =>
    let A := Refute.atomLits T V
    let ρ := congRules A 8 ∅
    !ρ.isEmpty &&
      let B := A.map fun p => (congN ρ p.1, p.2)
      let m := litMap B
      (B.any fun p => m[p.1]? == some !p.2 || other p.1 p.2) ||
        let l := congAdds val T V ρ m
        !l.isEmpty &&
          let s := visitAll T (Refute.PState.assignAll ⟨V, [], false⟩ l)
          s.bad || congClashBy val other T n s.V

/-- `congClashBy` with the values that terms have. Most values of a search don't contradict one another, which shows
without reading the sorts of the fields of constructions (`testerU`), which a tester needs to have its value. -/
def congClash (T : Refute.Nodes) (n : Nat) (V : Refute.Vals) : Bool :=
  congClashBy valOfU isOtherU T n V && congClashBy valOf (fun t b => isOther (red [] t) b) T n V

/-! ### `redDefs`, once for each subterm

The atoms of a search share most of their subterms: `redAnyT` reduces each of them once. -/

/-- Whether one of the literals `ps` has the other value under the literals `K` and the definitions `σ`
(`redDefs`). -/
def redAny (σ : List (SmtEval.native_String × SmtType × SmtTerm)) (m : LitO)
    (K ps : List (SmtTerm × Bool)) : Bool :=
  ps.any fun p => isOther (redDefs σ m K 4 p.1) p.2

section Shared

variable (σ : List (SmtEval.native_String × SmtType × SmtTerm)) (m : LitO) (K : List (SmtTerm × Bool))

/-- What a step of `redDefs` makes of `t`: `t` with the definitions in place, that reduced, and whether
`t` has no binder. -/
structure Step1 (t : SmtTerm) where
  sub : SmtTerm
  red : SmtTerm
  plain : Bool
  sub_eq : sub = substSmt σ t
  red_eq : red = redO m K (substSmt σ t)
  plain_eq : plain = noBinder t

/-- The steps of the terms that were read. -/
abbrev StepTab := @Std.HashMap SmtTerm ((t : SmtTerm) × Step1 σ m K t) smtBEq _

/-- `redO` of an application, given that of its function. -/
def redApp (f rf x rx : SmtTerm) : SmtTerm :=
  lookupOrO m (.Apply f x) fun _ => match f with
    | .DtTester s d i => if otherTesterM K s d i x then .Boolean false else testerR s d i x
    | .Apply _ _ => match rf with
      | .Apply g' y' => .Apply (.Apply g' y') rx
      | _ => .Apply f rx
    | _ => .Apply f rx

theorem redApp_eq (f x : SmtTerm) :
    redApp m K f (redO m K f) x (redO m K x) = redO m K (.Apply f x) := by
  unfold redApp
  split
  · rw [redO]
  · rw [redO]
  · next h1 h2 => rw [redO] <;> first | exact h1 | exact h2

/-- `redO` of a conditional, given those of its parts. -/
def redIte (c rc a ra b rb : SmtTerm) : SmtTerm :=
  lookupOrO m (.ite c a b) fun _ => match rc with
    | .Boolean true => ra
    | .Boolean false => rb
    | c' => if ra = rb && __smtx_typeof c = .Bool then ra else .ite c' ra rb

variable {σ m K}

/-- The step of a term that isn't read by its parts. -/
def Step1.of (t : SmtTerm) : Step1 σ m K t :=
  let s := substSmt σ t
  ⟨s, redO m K s, noBinder t, rfl, rfl, rfl⟩

/-- The step of a term `f x y`, whose parts have the steps `a` and `b`, reduced as `r` says. -/
def Step1.bin {x y : SmtTerm} (f : SmtTerm → SmtTerm → SmtTerm) (a : Step1 σ m K x) (b : Step1 σ m K y)
    (r : SmtTerm) (hs : substSmt σ (f x y) = f (substSmt σ x) (substSmt σ y))
    (hr : r = redO m K (f (substSmt σ x) (substSmt σ y)))
    (hp : noBinder (f x y) = (noBinder x && noBinder y)) : Step1 σ m K (f x y) :=
  ⟨f a.sub b.sub, r, a.plain && b.plain, by rw [a.sub_eq, b.sub_eq, hs], by rw [hr, hs],
    by rw [a.plain_eq, b.plain_eq, hp]⟩

/-- The step of a term whose parts are two terms, which is reduced as a whole. -/
def Step1.whole {x y : SmtTerm} (f : SmtTerm → SmtTerm → SmtTerm) (a : Step1 σ m K x)
    (b : Step1 σ m K y) (hs : substSmt σ (f x y) = f (substSmt σ x) (substSmt σ y))
    (hp : noBinder (f x y) = (noBinder x && noBinder y)) : Step1 σ m K (f x y) :=
  .bin f a b (redO m K (f a.sub b.sub)) hs (by rw [a.sub_eq, b.sub_eq]) hp

/-- The step of `t`, from the table `T` or by `r`, which reads its parts first. -/
@[inline] def shared (T : StepTab σ m K) (t : SmtTerm)
    (r : StepTab σ m K → Step1 σ m K t × StepTab σ m K) : Step1 σ m K t × StepTab σ m K :=
  let new (_ : Unit) := let (q, T) := r T; (q, T.insert t ⟨t, q⟩)
  match T[t]? with
  | some ⟨u, q⟩ => if h : smtBEq.beq u t then ((smtBEq_iff _ _).mp h ▸ q, T) else new ()
  | none => new ()

/-- The step of `t`, each of whose subterms is read once. -/
def stepT (T : StepTab σ m K) : (t : SmtTerm) → Step1 σ m K t × StepTab σ m K
  | .Apply f x => shared T (.Apply f x) fun T =>
    let (a, T) := stepT T f
    let (b, T) := stepT T x
    (.bin .Apply a b (redApp m K a.sub a.red b.sub b.red) rfl
      (by rw [a.sub_eq, a.red_eq, b.sub_eq, b.red_eq, redApp_eq]) rfl, T)
  | .ite c x y => shared T (.ite c x y) fun T =>
    let (q, T) := stepT T c
    let (a, T) := stepT T x
    let (b, T) := stepT T y
    (⟨.ite q.sub a.sub b.sub, redIte m q.sub q.red a.sub a.red b.sub b.red,
      q.plain && a.plain && b.plain, by rw [q.sub_eq, a.sub_eq, b.sub_eq]; rfl,
      by
        rw [q.sub_eq, q.red_eq, a.sub_eq, a.red_eq, b.sub_eq, b.red_eq]
        simp only [redIte, substSmt, redO],
      by rw [q.plain_eq, a.plain_eq, b.plain_eq]; rfl⟩, T)
  | .not x => shared T (.not x) fun T =>
    let (a, T) := stepT T x
    (⟨.not a.sub, lookupOrO m (.not a.sub) fun _ => match a.red with
        | .Boolean b => .Boolean (SmtEval.native_not b)
        | x' => .not x', a.plain, by rw [a.sub_eq]; rfl,
      by rw [a.sub_eq, a.red_eq]; simp only [substSmt, redO], by rw [a.plain_eq]; rfl⟩, T)
  | .or x y => shared T (.or x y) fun T =>
    let (a, T) := stepT T x
    let (b, T) := stepT T y
    (.bin .or a b (lookupOrO m (.or a.sub b.sub) fun _ => orR a.red b.red) rfl
      (by rw [a.sub_eq, a.red_eq, b.sub_eq, b.red_eq, redO]) rfl, T)
  | .and x y => shared T (.and x y) fun T =>
    let (a, T) := stepT T x
    let (b, T) := stepT T y
    (.bin .and a b (lookupOrO m (.and a.sub b.sub) fun _ => andR a.red b.red) rfl
      (by rw [a.sub_eq, a.red_eq, b.sub_eq, b.red_eq, redO]) rfl, T)
  | .imp x y => shared T (.imp x y) fun T =>
    let (a, T) := stepT T x
    let (b, T) := stepT T y
    (.bin .imp a b (lookupOrO m (.imp a.sub b.sub) fun _ => impR a.red b.red) rfl
      (by rw [a.sub_eq, a.red_eq, b.sub_eq, b.red_eq, redO]) rfl, T)
  | .eq x y => shared T (.eq x y) fun T =>
    let (a, T) := stepT T x
    let (b, T) := stepT T y
    (.bin .eq a b (lookupOrO m (.eq a.sub b.sub) fun _ => eqR a.red b.red) rfl
      (by rw [a.sub_eq, a.red_eq, b.sub_eq, b.red_eq, redO]) rfl, T)
  | .plus x y => shared T (.plus x y) fun T =>
    let (a, T) := stepT T x
    let (b, T) := stepT T y
    (.whole .plus a b rfl rfl, T)
  | .neg x y => shared T (.neg x y) fun T =>
    let (a, T) := stepT T x
    let (b, T) := stepT T y
    (.whole .neg a b rfl rfl, T)
  | .mult x y => shared T (.mult x y) fun T =>
    let (a, T) := stepT T x
    let (b, T) := stepT T y
    (.whole .mult a b rfl rfl, T)
  | .lt x y => shared T (.lt x y) fun T =>
    let (a, T) := stepT T x
    let (b, T) := stepT T y
    (.whole .lt a b rfl rfl, T)
  | .leq x y => shared T (.leq x y) fun T =>
    let (a, T) := stepT T x
    let (b, T) := stepT T y
    (.whole .leq a b rfl rfl, T)
  | .gt x y => shared T (.gt x y) fun T =>
    let (a, T) := stepT T x
    let (b, T) := stepT T y
    (.whole .gt a b rfl rfl, T)
  | .geq x y => shared T (.geq x y) fun T =>
    let (a, T) := stepT T x
    let (b, T) := stepT T y
    (.whole .geq a b rfl rfl, T)
  | t => shared T t fun T => (.of t, T)

/-- `redDefs`, with the steps of the subterms in `T`. -/
def redDefsT (T : StepTab σ m K) : Nat → SmtTerm → SmtTerm × StepTab σ m K
  | 0, t => (t, T)
  | n + 1, t =>
    let (q, T) := stepT T t
    if q.plain then redDefsT T n q.red else (t, T)

theorem redDefsT_eq : ∀ (n : Nat) (T : StepTab σ m K) (t : SmtTerm), (redDefsT T n t).1 = redDefs σ m K n t
  | 0, _, _ => rfl
  | n + 1, T, t => by
    simp only [redDefsT, redDefs, (stepT T t).1.plain_eq, (stepT T t).1.red_eq]
    split
    · exact redDefsT_eq n _ _
    · rfl

/-- `redAny`, with the steps of the subterms in `T`. -/
def redAnyL (T : StepTab σ m K) : List (SmtTerm × Bool) → Bool
  | [] => false
  | p :: ps =>
    let (u, T) := redDefsT T 4 p.1
    isOther u p.2 || redAnyL T ps

theorem redAnyL_eq (ps : List (SmtTerm × Bool)) : ∀ T : StepTab σ m K, redAnyL T ps = redAny σ m K ps := by
  induction ps with
  | nil => exact fun _ => rfl
  | cons p ps ih =>
    intro T
    simp only [redAnyL, redDefsT_eq, ih, redAny, List.any_cons]

end Shared

/-- `redAny`, which reads each subterm once. -/
def redAnyT (σ : List (SmtEval.native_String × SmtType × SmtTerm)) (m : LitO)
    (K ps : List (SmtTerm × Bool)) : Bool :=
  redAnyL (∅ : StepTab σ m K) ps

@[csimp] theorem redAny_eq_T : @redAny = @redAnyT := by
  funext σ m K ps
  exact (redAnyL_eq ps _).symm

/-- What `t` is after up to `n` steps in the table `R`, which gives terms others that have their
values. -/
def rootIn (R : @Std.HashMap SmtTerm SmtTerm smtBEq _) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t => match R[t]? with
    | some u => rootIn R n u
    | none => t

/-- Whether `t` is a literal. -/
def isValue : SmtTerm → Bool
  | .Numeral _ | .Boolean _ | .Rational _ | .String _ | .Binary _ _ => true
  | _ => false

/-- The terms of a table that gives each term but one of those that equalities make the same another
of them. -/
abbrev RootTab := @Std.HashMap SmtTerm SmtTerm smtBEq _

/-- What the literal `p` adds to the table `R`, if it is an equality that is true and whose sides are
of a sort that has values and is not that of regular languages: the root of one side, and that of the
other. A literal is what the others lead to, and two literals are not joined: their equality is the
one that `eqClash` refutes. -/
def rootStep (R : RootTab) : SmtTerm × Bool → Option (SmtTerm × SmtTerm)
  | (.eq x y, true) =>
    let a := rootIn R 64 x
    let b := rootIn R 64 y
    if smtBEq.beq a b || decide (__smtx_typeof x = .None) || decide (__smtx_typeof x = .RegLan) then none
    else match isValue a, isValue b with
      | true, true => none
      | true, false => some (b, a)
      | false, _ => some (a, b)
  | _ => none

/-- The table `q.1` with the equalities of the literals `K`, and `q.2` with the terms that these give
another. -/
def addRoots (K : List (SmtTerm × Bool)) (q : RootTab × List SmtTerm) : RootTab × List SmtTerm :=
  K.foldl (fun q p => match rootStep q.1 p with
    | some (a, b) => (q.1.insert a b, a :: q.2)
    | none => q) q

/-- The equalities of the table `R` make the equality `p` have the other value, by symmetry and
transitivity. -/
def eqClash (R : RootTab) : SmtTerm × Bool → Bool
  | (.eq x y, b) =>
    let a := rootIn R 64 x
    let a' := rootIn R 64 y
    if smtBEq.beq a a' then !b else decide (red [] (.eq a a') = .Boolean !b)
  | _ => false

/-- Literals, by terms. -/
abbrev LitsOf := @Std.HashMap SmtTerm (List (SmtTerm × Bool)) smtBEq _

/-- The equalities among `K`, by what their sides are in the table `R`. -/
def eqsByRoot (R : RootTab) (K : List (SmtTerm × Bool)) : LitsOf :=
  K.foldl (fun I p => match p.1 with
    | .eq x y =>
      let a := rootIn R 64 x
      let b := rootIn R 64 y
      let I := I.insert a (p :: (I[a]?).getD [])
      I.insert b (p :: (I[b]?).getD [])
    | _ => I) ∅

/-- What `leafClash` reads of the values `V` before the splits, which those after them extend: the
literals of the nodes, their table, the definitions and the equalities that they give, and whether
the latter contradict one another. -/
structure LeafBase where
  V : Refute.Vals
  K : List (SmtTerm × Bool)
  m : LitMap
  σ : List (SmtEval.native_String × SmtType × SmtTerm)
  R : RootTab
  eqs : LitsOf
  clash : Bool

/-- `LeafBase` of the values `V` of the nodes of `T`. -/
def leafBase (T : Refute.Nodes) (V : Refute.Vals) : LeafBase :=
  let L := Refute.litsFrom T #[] V
  let K := withFlips L
  let R := (addRoots L (∅, [])).1
  { V, K, m := litMap K, σ := eqBinds K, R, eqs := eqsByRoot R L, clash := L.any (eqClash R) }

/-- The values that `V` gives the nodes of `T` can't all hold, where `B` is of values that hold with
them: the equalities contradict one another (`eqClash`), or one of the atoms has the other value once
the constants have in their place what the equalities make them, and the conditionals the branch
that their conditions choose, or, if `cong`, by congruence (`congClash`), which reads all the values again. Only the literals that `B` doesn't have are read again, and the
equalities of the terms that these make the same as others. -/
def leafClash (T : Refute.Nodes) (B : LeafBase) (V : Refute.Vals) (cong : Bool := true) :
    Bool :=
  let L := Refute.litsFrom T B.V V
  let q := addRoots L (B.R, [])
  B.clash || L.any (eqClash q.1) || q.2.any (fun t => ((B.eqs[t]?).getD []).any (eqClash q.1)) ||
    (let K := withFlips L
     let σ := eqBinds K ++ B.σ
     !σ.isEmpty && (let m := (LitO.over B.m).ins K
      redAny σ m (K ++ B.K) (Refute.atomLits T V))) ||
    cong && congClash T 4 V

/-- `φ` is true where the clauses and the literals of the cache `rc` hold, in the models of the
defining equations `eqs`: assuming it false gives a node of the table both values, under each
value of the atoms that a search splits on, or it gives the nodes values from which `verifyD`
accepts `φ`, or that can't hold under any value of the conditions of conditionals (`leafClash`), also by
congruence if `cong`. `Kb` are the literals of the nodes that have a value in `rc`, and `mb` their table. -/
def refutedBy (eqs : List Equation) (rc : Refute.RCache) (Kb : List (SmtTerm × Bool))
    (mb : LitMap) (φ : SmtTerm) (cong : Bool := true) : Bool :=
  rc.entails (leafD eqs rc Kb mb φ) leafBase (fun T B V => leafClash T B V false) leafClash cong φ

/-- What `refutedBy` accepts without congruence, it accepts. -/
theorem refutedBy_mono {eqs : List Equation} {rc : Refute.RCache} {Kb : List (SmtTerm × Bool)}
    {mb : LitMap} {φ : SmtTerm} (cong : Bool) (h : refutedBy eqs rc Kb mb φ false = true) :
    refutedBy eqs rc Kb mb φ cong = true :=
  Refute.RCache.entails_mono cong h

/-- The fact `φ` follows from the clauses `C`, in the models of the defining equations `eqs`
where the literals `K` have their values: no model of the clauses without binders and of `K`
makes it false (`refutedBy`), or the atoms that they give a value clash. -/
def entailedBy (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool)) (φ : SmtTerm) :
    Bool :=
  let rc := Refute.refuteCache (C.filter noBinder) K
  let Kb := Refute.litsFrom rc.B.nodes #[] rc.s.V
  refutedBy eqs rc Kb (litMap Kb) φ || rc.ok && clash (Refute.atomLits rc.B.nodes rc.s.V)

/-! ## The entailment, computed once

`entailedBy eqs C K φ` numbers the subterms of the clauses and propagates the values that they
give, which are the same for every `φ`. `EntailCache` holds them, each computed when a fact first
needs it, so that a check of many facts against the same clauses builds the table once. -/

/-- What `entailedBy eqs C K` computes from the clauses alone. -/
structure EntailCache where
  eqs : List Equation
  /-- the table of the subterms of the clauses, with the values that they give (`refuteCache`) -/
  nodes : Thunk Refute.RCache
  /-- the literals of the nodes that have a value, their table, and whether those of the atoms
  clash -/
  baseK : Thunk (List (SmtTerm × Bool))
  baseM : Thunk LitMap
  baseClash : Thunk Bool
  /-- whether congruence is asked too (`congClash`) -/
  cong : Bool := true

/-- The cache of `entailedBy eqs C K`. -/
def entailCache (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool)) :
    EntailCache :=
  let nodes : Thunk Refute.RCache := Thunk.mk fun _ => Refute.refuteCache (C.filter noBinder) K
  let baseK : Thunk (List (SmtTerm × Bool)) :=
    Thunk.mk fun _ => Refute.litsFrom nodes.get.B.nodes #[] nodes.get.s.V
  { eqs, nodes, baseK, baseM := Thunk.mk fun _ => litMap baseK.get
    baseClash := Thunk.mk fun _ =>
      nodes.get.ok && clash (Refute.atomLits nodes.get.B.nodes nodes.get.s.V) }

/-- `entailedBy`, given what it computes from the clauses alone. -/
def EntailCache.entailedBy (c : EntailCache) (φ : SmtTerm) : Bool :=
  refutedBy c.eqs c.nodes.get c.baseK.get c.baseM.get φ c.cong || c.baseClash.get

/-- The cache `c`, which doesn't ask congruence: it reads all the clauses again for each value of the
conditions, so a check asks it last. -/
def EntailCache.quick (c : EntailCache) : EntailCache := { c with cong := false }

/-- What follows without congruence follows. -/
theorem EntailCache.of_quick {c : EntailCache} {φ : SmtTerm} (h : c.quick.entailedBy φ = true) :
    c.entailedBy φ = true := by
  simp only [entailedBy, quick, Bool.or_eq_true] at h ⊢
  exact h.imp_left (refutedBy_mono _)

/-- The cache gives what `entailedBy` computes. -/
theorem entailCache_entailedBy (eqs : List Equation) (C : List SmtTerm)
    (K : List (SmtTerm × Bool)) (φ : SmtTerm) :
    (entailCache eqs C K).entailedBy φ = entailedBy eqs C K φ := rfl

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

theorem imp_true {x y : SmtValue} (h : __smtx_model_eval_imp x y = SmtValue.Boolean true) :
    x = SmtValue.Boolean false ∨ y = SmtValue.Boolean true := by
  unfold __smtx_model_eval_imp at h
  rcases or_eq_true h with h | h
  · exact .inl (by simpa using not_eq h)
  · exact .inr h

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
    · rw [hm, verifyUnderM_eq] at hv
      obtain ⟨K', hK', hk⟩ := verifyUnder_sound hty hwf hdK p hv hbp
      rw [hbp, verifyD_sound hty hM hwf q
        (by rw [insertLits_litMap, List.append_assoc])
        (kSound_append (fun x hx => hK' x (List.mem_of_mem_take hx)) hd) hK hk]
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

theorem eval_eq_flip {M : SmtModel} {x y : SmtTerm} {b : Bool}
    (h : __smtx_model_eval M (.eq x y) = SmtValue.Boolean b) :
    __smtx_model_eval M (.eq y x) = SmtValue.Boolean b := by
  rw [← h]
  simp only [__smtx_model_eval]
  generalize __smtx_model_eval M x = u
  generalize __smtx_model_eval M y = v
  by_cases hr : ∃ r1 r2, u = .RegLan r1 ∧ v = .RegLan r2
  · obtain ⟨r1, r2, rfl, rfl⟩ := hr
    simp only [__smtx_model_eval_eq]
    split <;> split
    · rfl
    · next h1 h2 => exact False.elim (h2 fun s hs => (h1 s hs).symm)
    · next h1 h2 => exact False.elim (h1 fun s hs => (h2 s hs).symm)
    · rfl
  · unfold __smtx_model_eval_eq
    split
    · exact (hr ⟨_, _, rfl, rfl⟩).elim
    · split
      · exact (hr ⟨_, _, rfl, rfl⟩).elim
      · simp only [native_veq, eq_comm]

theorem withFlips_sound {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    KSound M (withFlips K) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hK p hp
  · obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp hp
    split at he
    · cases he
      exact eval_eq_flip (hK _ hq)
    · cases he

/-- An equality that is true makes its sides the same, where one is of a sort that has values and is
not that of regular languages. -/
theorem eval_of_eq_true (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {x y : SmtTerm}
    (h : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true)
    (h1 : __smtx_typeof x ≠ .None) (h2 : __smtx_typeof x ≠ .RegLan) :
    __smtx_model_eval M x = __smtx_model_eval M y := by
  have hx : ∀ r, __smtx_model_eval M x ≠ .RegLan r := by
    intro r he
    have ht := (hty.1 M x hwf h1).1
    rw [he] at ht
    exact h2 (by simpa [__smtx_typeof_value] using ht.symm)
  simp only [__smtx_model_eval] at h
  unfold __smtx_model_eval_eq at h
  split at h
  · exact (hx _ (by assumption)).elim
  · simpa only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] using h

theorem eqBinds_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) : ∀ e ∈ eqBinds K,
      (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
        M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
  have key : ∀ {x y : SmtTerm} {e : SmtEval.native_String × SmtType × SmtTerm},
      __smtx_model_eval M (.eq x y) = SmtValue.Boolean true →
      (match x with
        | .UConst s T => if decide (Unreserved s) && plainHead y && decide (T ≠ .Bool) &&
            decide (__smtx_typeof x ≠ .None) && decide (__smtx_typeof x ≠ .RegLan)
          then some (s, T, y) else none
        | _ => none) = some e →
      (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
        M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
    intro x y e h he
    split at he
    · split at he
      · next hc =>
        cases he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨hc.1.1.1, by
          simpa only [__smtx_model_eval, native_model_lookup] using eval_of_eq_true hty hwf h hc.1.2 hc.2⟩
      · cases he
    · cases he
  intro e he
  obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp he
  split at h
  · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · exact key (hK _ hp) h
    · exact key (eval_eq_flip (hK _ hp)) h
  · cases h

theorem eval_redDefs (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {m : LitO} (hm : m.Of K)
    {σ : List (SmtEval.native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2) :
    ∀ (n : Nat) (t : SmtTerm),
      __smtx_model_eval M (redDefs σ m K n t) = __smtx_model_eval M t
  | 0, _ => rfl
  | n + 1, t => by
    unfold redDefs
    split
    · next hnb =>
      rw [eval_redDefs hty hwf hK hm hσ n, redO_eq hm, eval_red hty hwf hK,
        eval_subst (fun e he => (hσ e he).1) M _ hnb, setConsts_self]
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact (hσ e' he').2
    · rfl

/-! ### Congruence -/

/-- The rules of `ρ` keep the values of the terms in `M`. -/
def RulesSound (M : SmtModel) (ρ : TermMap) : Prop :=
  ∀ t u, ρ[t]? = some u → __smtx_model_eval M t = __smtx_model_eval M u

theorem eval_chase {M : SmtModel} {ρ : TermMap} (h : RulesSound M ρ) :
    ∀ (n : Nat) (t : SmtTerm), __smtx_model_eval M (chase ρ n t) = __smtx_model_eval M t
  | 0, _ => rfl
  | n + 1, t => by
    unfold chase
    split
    · next u hu => rw [eval_chase h n u, h t u hu]
    · rfl

/-- What `isOther` says of a term is its value. -/
theorem isOther_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {t : SmtTerm} {b : Bool}
    (h : isOther t b = true) : __smtx_model_eval M t = SmtValue.Boolean !b := by
  simp only [isOther, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with rfl | h
  · simp [__smtx_model_eval]
  · exact Refute.decided_sound hty hwf h

theorem eval_foldNum (M : SmtModel) (t : SmtTerm) :
    __smtx_model_eval M (foldNum t) = __smtx_model_eval M t := by
  unfold foldNum
  split
  case h_9 => rfl
  all_goals simp [__smtx_model_eval, __smtx_model_eval_plus, __smtx_model_eval__,
    __smtx_model_eval_mult, __smtx_model_eval_uneg, native_zplus, native_zmult, native_zneg]
  · exact Rat.cast_add _ _
  · exact Int.sub_eq_add_neg
  · exact (Rat.cast_sub _ _).trans (sub_eq_add_neg _ _)
  · exact Rat.cast_mul _ _
  · exact Rat.cast_neg _

theorem eval_congN {M : SmtModel} {ρ : TermMap} (h : RulesSound M ρ) (t : SmtTerm) :
    __smtx_model_eval M (congN ρ t) = __smtx_model_eval M t := by
  cases t
  case Apply f a =>
    have ha := eval_congN h a
    have hf := eval_congN h f
    unfold congN
    rw [eval_chase h]
    split
    · next hp =>
      simp only [Bool.and_eq_true] at hp
      rw [eval_apply_plain M hp.1, eval_apply_plain M hp.2, ha, hf]
    · cases f <;> simp only [__smtx_model_eval, ha]
  case eq x y => simp only [congN, __smtx_model_eval, eval_congN h x, eval_congN h y]
  case lt x y => simp only [congN, __smtx_model_eval, eval_congN h x, eval_congN h y]
  case leq x y => simp only [congN, __smtx_model_eval, eval_congN h x, eval_congN h y]
  case gt x y => simp only [congN, __smtx_model_eval, eval_congN h x, eval_congN h y]
  case geq x y => simp only [congN, __smtx_model_eval, eval_congN h x, eval_congN h y]
  case plus x y =>
    simp only [congN, eval_chase h, eval_foldNum, __smtx_model_eval, eval_congN h x, eval_congN h y]
  case neg x y =>
    simp only [congN, eval_chase h, eval_foldNum, __smtx_model_eval, eval_congN h x, eval_congN h y]
  case mult x y =>
    simp only [congN, eval_chase h, eval_foldNum, __smtx_model_eval, eval_congN h x, eval_congN h y]
  case uneg x => simp only [congN, eval_chase h, eval_foldNum, __smtx_model_eval, eval_congN h x]
  all_goals
    unfold congN
    exact eval_chase h _ _
termination_by structural t

theorem rules_insert {M : SmtModel} {ρ : TermMap} (h : RulesSound M ρ) {x y : SmtTerm}
    (he : __smtx_model_eval M x = __smtx_model_eval M y) : RulesSound M (ρ.insert x y) := by
  intro t u hu
  rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _ (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
    (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)] at hu
  split at hu
  · next hxt =>
    cases hu
    rw [← (smtBEq_iff _ _).mp hxt, he]
  · exact h t u hu

theorem addEq_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {ρ : TermMap}
    (h : RulesSound M ρ) {p : SmtTerm × Bool}
    (hp : __smtx_model_eval M p.1 = SmtValue.Boolean p.2) : RulesSound M (addEq ρ p) := by
  unfold addEq
  split
  · next x y =>
    dsimp only
    split
    · exact h
    · next hc =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      have he : __smtx_model_eval M (congN ρ x) = __smtx_model_eval M (congN ρ y) := by
        rw [eval_congN h, eval_congN h]
        exact eval_of_eq_true hty hwf hp hc.1.1.2 hc.1.2
      split
      · exact rules_insert h he.symm
      · exact rules_insert h he
  · next f a b =>
    have he := eval_congN h (.Apply f a)
    rw [hp] at he
    split
    · exact h
    · exact rules_insert h (by rw [he]; simp only [__smtx_model_eval])
  · exact h

theorem congRules_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {A : List (SmtTerm × Bool)} (hA : KSound M A) : ∀ (n : Nat) {ρ : TermMap}, RulesSound M ρ →
      RulesSound M (congRules A n ρ)
  | 0, _, h => h
  | n + 1, ρ, h => by
    have hf : ∀ (l : List (SmtTerm × Bool)), KSound M l → ∀ {ρ : TermMap}, RulesSound M ρ →
        RulesSound M (l.foldl addEq ρ) := by
      intro l
      induction l with
      | nil => exact fun _ _ h => h
      | cons p l ih =>
        exact fun hl _ h => ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
          (addEq_sound hty hwf h (hl p List.mem_cons_self))
    unfold congRules
    dsimp only
    split
    · exact hf A hA h
    · exact congRules_sound hty hwf hA n (hf A hA h)

theorem valOf_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {B : List (SmtTerm × Bool)} (hB : KSound M B) {t : SmtTerm} {b : Bool}
    (h : valOf (litMap B) t = some b) : __smtx_model_eval M t = SmtValue.Boolean b := by
  unfold valOf at h
  split at h
  · next b' hb =>
    cases h
    rw [litMap_get] at hb
    exact hB _ (known_mem hb)
  · split at h
    · next b' hb =>
      cases h
      rw [← eval_red hty hwf (K := []) (fun _ h => absurd h List.not_mem_nil) t, hb]
      simp only [__smtx_model_eval]
    · exact Refute.decided_sound hty hwf h

/-- No model has the values of the nodes that `congClashBy` accepts, by the values that terms have. -/
theorem congClashBy_false (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Refute.Nodes}
    (hT : Refute.Wf T) : ∀ (n : Nat) {V : Refute.Vals}, Refute.SoundV M T V →
      congClashBy valOf (fun t b => isOther (red [] t) b) T n V = true → False
  | 0, _, _, h => by cases h
  | n + 1, V, hV, h => by
    have hA := Refute.atomLits_sound hV
    have hρ := congRules_sound hty hwf hA 8 (ρ := ∅) fun t u hu => by simp at hu
    have hB : KSound M ((Refute.atomLits T V).map fun p =>
        (congN (congRules (Refute.atomLits T V) 8 ∅) p.1, p.2)) := by
      intro q hq
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
      rw [eval_congN hρ]
      exact hA q0 hq0
    simp only [congClashBy, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h
    obtain ⟨-, ⟨p, hp, he⟩ | ⟨-, h⟩⟩ := h
    · have h1 := hB p hp
      rcases he with he | he
      · rw [litMap_get] at he
        have h2 := hB _ (known_mem he)
        rw [h1] at h2
        simp at h2
      · have h2 := eval_red hty hwf (K := []) (fun _ h => absurd h List.not_mem_nil) p.1
        rw [isOther_sound hty hwf he, h1] at h2
        simp at h2
    · have hs := Refute.visits_sound hty hwf hT
        ((List.range T.size).reverse ++ List.range T.size ++ (List.range T.size).reverse)
        (Refute.assignAll_sound (congAdds valOf T V (congRules (Refute.atomLits T V) 8 ∅) (litMap _))
          (s := ⟨V, [], false⟩) ⟨hV, rfl⟩ fun p hp => by
            simp only [congAdds, List.mem_filterMap] at hp
            obtain ⟨i, -, hi⟩ := hp
            split at hi
            · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hi
              rw [← eval_congN hρ]
              exact valOf_sound hty hwf hB hb
            · cases hi)
      rcases h with h | h
      · have := hs.2
        unfold visitAll at h
        rw [h] at this
        cases this
      · exact congClashBy_false hty hwf hT n hs.1 h

/-- No model has the values of the nodes that `congClash` accepts. -/
theorem congClash_false (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Refute.Nodes}
    (hT : Refute.Wf T) (n : Nat) {V : Refute.Vals} (hV : Refute.SoundV M T V) (h : congClash T n V = true) :
    False :=
  congClashBy_false hty hwf hT n hV (Bool.and_eq_true_iff.mp h).2

/-- A table that gives terms others that have their values in `M`. -/
def RootsSound (M : SmtModel) (R : RootTab) : Prop :=
  ∀ t u, R[t]? = some u → __smtx_model_eval M t = __smtx_model_eval M u

theorem rootIn_eval {M : SmtModel} {R : @Std.HashMap SmtTerm SmtTerm smtBEq _}
    (hR : RootsSound M R) : ∀ (n : Nat) (t : SmtTerm),
      __smtx_model_eval M (rootIn R n t) = __smtx_model_eval M t
  | 0, _ => rfl
  | n + 1, t => by
    unfold rootIn
    split
    · next u h => rw [rootIn_eval hR n u, hR t u h]
    · rfl

theorem RootsSound.insert {M : SmtModel} {R : @Std.HashMap SmtTerm SmtTerm smtBEq _}
    (hR : RootsSound M R) {a b : SmtTerm} (h : __smtx_model_eval M a = __smtx_model_eval M b) :
    RootsSound M (R.insert a b) := by
  intro t u ht
  rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _
    (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
    (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)] at ht
  split at ht
  · next hc =>
    cases ht
    rw [← (smtBEq_iff _ _).mp hc, h]
  · exact hR t u ht

theorem rootStep_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {R : RootTab}
    (hR : RootsSound M R) {p : SmtTerm × Bool} (hp : __smtx_model_eval M p.1 = SmtValue.Boolean p.2)
    {a b : SmtTerm} (h : rootStep R p = some (a, b)) :
    __smtx_model_eval M a = __smtx_model_eval M b := by
  unfold rootStep at h
  split at h
  · next x y =>
    dsimp only at h
    split at h
    · cases h
    · next hc =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      have he : __smtx_model_eval M (rootIn R 64 x) = __smtx_model_eval M (rootIn R 64 y) := by
        rw [rootIn_eval hR, rootIn_eval hR]
        exact eval_of_eq_true hty hwf hp hc.1.2 hc.2
      split at h <;> cases h
      · exact he.symm
      · exact he
  · cases h

theorem addRoots_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) :
    ∀ (K : List (SmtTerm × Bool)) (q : RootTab × List SmtTerm), KSound M K → RootsSound M q.1 →
      RootsSound M (addRoots K q).1
  | [], _, _, h => h
  | p :: K, q, hK, h => by
    unfold addRoots
    rw [List.foldl_cons]
    refine addRoots_sound hty hwf K _ (fun q hq => hK q (List.mem_cons_of_mem _ hq)) ?_
    split
    · next hs => exact h.insert (rootStep_sound hty hwf h (hK p (List.mem_cons_self ..)) hs)
    · exact h

theorem eqClash_false (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {R : RootTab}
    (hR : RootsSound M R) {p : SmtTerm × Bool} (hp : __smtx_model_eval M p.1 = SmtValue.Boolean p.2)
    (he : eqClash R p = true) : False := by
  unfold eqClash at he
  split at he
  · next x y b =>
    dsimp only at he
    split at he
    · next hb =>
      have h1 := congrArg (__smtx_model_eval M) ((smtBEq_iff _ _).mp hb)
      rw [rootIn_eval hR, rootIn_eval hR] at h1
      simp only [__smtx_model_eval, h1, Inox.Fresh.eval_eq_self] at hp
      cases b <;> simp at he hp
    have h1 := eval_red hty hwf (K := []) (fun _ h => nomatch h) (.eq (rootIn R 64 x) (rootIn R 64 y))
    rw [of_decide_eq_true he] at h1
    simp only [__smtx_model_eval, rootIn_eval hR] at h1 hp
    rw [hp] at h1
    simp at h1
  · cases he

/-- The literals of a table have their values in `M`. -/
def LitsSound (M : SmtModel) (I : LitsOf) : Prop := ∀ t : SmtTerm, KSound M ((I[t]?).getD [])

theorem LitsSound.insert {M : SmtModel} {I : LitsOf} (hI : LitsSound M I) {p : SmtTerm × Bool}
    (hp : __smtx_model_eval M p.1 = SmtValue.Boolean p.2) (a : SmtTerm) :
    LitsSound M (I.insert a (p :: (I[a]?).getD [])) := by
  intro t
  rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _
    (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
    (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)]
  split
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hI a q hq
  · exact hI t

theorem eqsByRoot_sound {M : SmtModel} (R : RootTab) {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    LitsSound M (eqsByRoot R K) := by
  suffices key : ∀ (L : List (SmtTerm × Bool)) (I : LitsOf), KSound M L → LitsSound M I →
      LitsSound M (L.foldl (fun I p => match p.1 with
        | .eq x y =>
          let a := rootIn R 64 x
          let b := rootIn R 64 y
          let I := I.insert a (p :: (I[a]?).getD [])
          I.insert b (p :: (I[b]?).getD [])
        | _ => I) I) from
    key K _ hK (fun t q hq => by simp at hq)
  intro L
  induction L with
  | nil => exact fun _ _ hI => hI
  | cons p L ih =>
    intro I hL hI
    rw [List.foldl_cons]
    refine ih _ (fun q hq => hL q (List.mem_cons_of_mem _ hq)) ?_
    have hp := hL p (List.mem_cons_self ..)
    split
    · exact (hI.insert hp _).insert hp _
    · exact hI

/-- No model has the values that `leafClash` accepts, of which those of the base hold too. -/
theorem leafClash_false (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Refute.Nodes}
    (hT : Refute.Wf T) {V0 V : Refute.Vals} {cong : Bool} (hV0 : Refute.SoundV M T V0)
    (hV : Refute.SoundV M T V) (h : leafClash T (leafBase T V0) V cong = true) : False := by
  have hL0 := Refute.litsFrom_sound hV0 #[]
  have hL := Refute.litsFrom_sound hV V0
  have hK0 := withFlips_sound hL0
  have hK := withFlips_sound hL
  have hR0 := addRoots_sound hty hwf _ (∅, []) hL0 (fun t u h => by simp at h)
  have hR := addRoots_sound hty hwf _ ((leafBase T V0).R, []) hL hR0
  simp only [leafClash, redAny, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with (((h | ⟨p, hp, h⟩) | ⟨t, -, p, hp, h⟩) | ⟨-, p, hp, he⟩) | h
  rotate_right
  · exact congClash_false hty hwf hT 4 hV h.2
  · obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
    exact eqClash_false hty hwf hR0 (hL0 p hp) h
  · exact eqClash_false hty hwf hR (hL p hp) h
  · exact eqClash_false hty hwf hR (eqsByRoot_sound _ hL0 t p hp) h
  have hσ := List.forall_mem_append.mpr ⟨eqBinds_sound hty hwf hK, eqBinds_sound hty hwf hK0⟩
  have h1 := eval_redDefs hty hwf (kSound_append hK hK0) (LitO.ins_of (LitO.over_of _) _) hσ 4 p.1
  simp only [leafBase] at he
  rw [isOther_sound hty hwf he, Refute.atomLits_sound hV p hp] at h1
  simp at h1

/-- What `entailedBy` accepts holds. -/
theorem entailedBy_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel}
    (hM : Good eqs M) (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {φ : SmtTerm} (h : entailedBy eqs C K φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  have hC' : ∀ c ∈ C.filter noBinder, __smtx_model_eval M c = SmtValue.Boolean true :=
    fun c hc => hC c (List.mem_of_mem_filter hc)
  have hrc := Refute.refuteCache_sound hty hwf hC' hK
  simp only [entailedBy, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Refute.RCache.entails_sound hty hwf hrc (fun hok T V hV hl =>
      verifyD_sound hty hM hwf φ rfl (Refute.litsFrom_sound hV _)
        (Refute.litsFrom_sound (hrc hok).2.1.1 _) (by rwa [leafD_eq] at hl))
      (fun _ _ _ hT => leafClash_false hty hwf hT) (fun _ _ _ hT => leafClash_false hty hwf hT) h
  · exact (clash_false hty hM hwf (Refute.atomLits_sound (hrc h.1).2.1.1) h.2).elim

end Inox
