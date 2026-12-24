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

/-- `verifyD` accepts `φ` from the literals `Kb`, whose table is `mb`, and those of the nodes of
`T` that have a value in `V` and none in the cache `rc`. -/
def leafD (eqs : List Equation) (rc : Refute.RCache) (Kb : List (SmtTerm × Bool)) (mb : LitMap)
    (φ : SmtTerm) (T : Refute.Nodes) (V : Refute.Vals) : Bool :=
  verifyDO eqs (Refute.litsFrom T rc.s.V V) Kb ((LitO.over mb).ins (Refute.litsFrom T rc.s.V V)) φ

theorem leafD_eq (eqs : List Equation) (rc : Refute.RCache) (Kb : List (SmtTerm × Bool))
    (φ : SmtTerm) (T : Refute.Nodes) (V : Refute.Vals) :
    leafD eqs rc Kb (litMap Kb) φ T V = verifyD eqs (Refute.litsFrom T rc.s.V V) Kb
      (litMap (Refute.litsFrom T rc.s.V V ++ Kb)) φ :=
  verifyDO_eq eqs Kb φ (LitO.ins_of (LitO.over_of Kb) _)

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
def redDefs (σ : List (SmtEval.native_String × SmtType × SmtTerm)) (m : LitMap)
    (K : List (SmtTerm × Bool)) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t => if noBinder t then redDefs σ m K n (redM m K (substSmt σ t)) else t

/-- The values that `V` gives the nodes of `T` can't all hold: one of the atoms has the other value
once the constants have in their place what the equalities make them, and the conditionals the branch
that their conditions choose. -/
def leafClash (T : Refute.Nodes) (V : Refute.Vals) : Bool :=
  let K := withFlips (Refute.litsFrom T #[] V)
  let σ := eqBinds K
  let m := litMap K
  !σ.isEmpty && (Refute.atomLits T V).any fun p => decide (redDefs σ m K 4 p.1 = .Boolean !p.2)

/-- `φ` is true where the clauses and the literals of the cache `rc` hold, in the models of the
defining equations `eqs`: assuming it false gives a node of the table both values, under each
value of the atoms that a search splits on, or it gives the nodes values from which `verifyD`
accepts `φ`, or that can't hold under any value of the conditions of conditionals (`leafClash`). `Kb` are the literals of the nodes that have a value in `rc`, and `mb` their table. -/
def refutedBy (eqs : List Equation) (rc : Refute.RCache) (Kb : List (SmtTerm × Bool))
    (mb : LitMap) (φ : SmtTerm) : Bool :=
  rc.entails (leafD eqs rc Kb mb φ) leafClash φ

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
  refutedBy c.eqs c.nodes.get c.baseK.get c.baseM.get φ || c.baseClash.get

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
    {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {σ : List (SmtEval.native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2) :
    ∀ (n : Nat) (t : SmtTerm),
      __smtx_model_eval M (redDefs σ (litMap K) K n t) = __smtx_model_eval M t
  | 0, _ => rfl
  | n + 1, t => by
    unfold redDefs
    split
    · next hnb =>
      rw [eval_redDefs hty hwf hK hσ n, redM_eq, eval_red hty hwf hK,
        eval_subst (fun e he => (hσ e he).1) M _ hnb, setConsts_self]
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact (hσ e' he').2
    · rfl

/-- No model has the values that `leafClash` accepts. -/
theorem leafClash_false (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {T : Refute.Nodes}
    {V : Refute.Vals} (hV : Refute.SoundV M T V) (h : leafClash T V = true) : False := by
  simp only [leafClash, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, p, hp, he⟩ := h
  have hK := withFlips_sound (Refute.litsFrom_sound hV #[])
  have h1 := eval_redDefs hty hwf hK (eqBinds_sound hty hwf hK) 4 p.1
  rw [he, Refute.atomLits_sound hV p hp] at h1
  simp [__smtx_model_eval] at h1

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
      (fun _ _ => leafClash_false hty hwf) h
  · exact (clash_false hty hM hwf (Refute.atomLits_sound (hrc h.1).2.1.1) h.2).elim

end Inox
