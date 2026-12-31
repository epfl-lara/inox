/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.OneObject
public import Inox.Rules.LamReach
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
# The calls that evaluation goes through, all at once

`reachedBy` and `Paths.reachedLam` ask of one call whether evaluation goes through it where some
literals hold, and read for each the bodies of all calls that are known to have values. `reachTab`
collects the calls that evaluation goes through where the literals hold in a table, once for all calls that
are asked about (`ReachTab.by_eq`, `ReachTab.lamBy_eq`).
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics Inox

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- A set of terms. -/
abbrev CallSet := @Std.HashSet SmtTerm smtBEq _

/-- The set of the terms `ts`. -/
def callSet (ts : List SmtTerm) : CallSet := @Std.HashSet.ofList _ smtBEq _ ts

/-- Whether `t` is one of the terms of `s`. -/
def CallSet.has (s : CallSet) (t : SmtTerm) : Bool := s.contains t

theorem callSet_has (ts : List SmtTerm) (t : SmtTerm) :
    (callSet ts).has t = true ↔ t ∈ ts := by
  rw [CallSet.has, callSet, @Std.HashSet.contains_ofList _ smtBEq _
    (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
    (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)]
  exact @List.contains_iff_mem _ smtBEq smtBEq_lawful _ _

/-- A table of what `f` makes of the terms `ts`. -/
def memoOf {β : Type} (f : SmtTerm → β) (ts : List SmtTerm) : @Std.HashMap SmtTerm β smtBEq _ :=
  ts.foldl (fun (m : @Std.HashMap SmtTerm β smtBEq _) t => if m.contains t then m else m.insert t (f t)) ∅

/-- `f`, reading its value out of the table where that has it. -/
@[inline] def memoGet {β : Type} (f : SmtTerm → β) (m : @Std.HashMap SmtTerm β smtBEq _) (t : SmtTerm) : β :=
  match m[t]? with
  | some b => b
  | none => f t

theorem memoGet_eq {β : Type} (f : SmtTerm → β) (ts : List SmtTerm) : memoGet f (memoOf f ts) = f := by
  have h : ∀ (ts : List SmtTerm) (m : @Std.HashMap SmtTerm β smtBEq _), (∀ t b, m[t]? = some b → b = f t) →
      ∀ t b, (ts.foldl (fun (m : @Std.HashMap SmtTerm β smtBEq _) t =>
        if m.contains t then m else m.insert t (f t)) m)[t]? = some b → b = f t := by
    intro ts
    induction ts with
    | nil => exact fun _ h => h
    | cons a ts ih =>
      intro m hm
      refine ih _ fun t b hb => ?_
      dsimp only at hb
      split at hb
      · exact hm t b hb
      · rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _
          (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
          (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)] at hb
        split at hb
        · next he => rw [← (smtBEq_iff _ _).mp he]; exact (Option.some.inj hb).symm
        · exact hm t b hb
  funext t
  unfold memoGet
  split
  · next b hb => exact h ts ∅ (by simp) t b hb
  · rfl

/-- The calls of an expression that its evaluation may go through, with the conditions on which this
depends: a call, those of two operands, those of the branches of a conditional, and those of an operand
that is evaluated where the condition has the value `v`. -/
inductive Walk where
  | nil
  | call (c : SmtTerm)
  | both (a b : Walk)
  | ite (x : SmtTerm) (a b : Walk)
  | when (v : Bool) (x : SmtTerm) (a : Walk)

/-- `Walk.both`, without a part that has no calls. -/
def Walk.seq : Walk → Walk → Walk
  | .nil, b => b
  | a, .nil => a
  | a, b => .both a b

/-- `Walk.ite`, without the condition where the branches have no calls. -/
def Walk.iteOf (x : SmtTerm) : Walk → Walk → Walk
  | .nil, .nil => .nil
  | a, b => .ite x a b

/-- `Walk.when`, without the condition where the operand has no calls. -/
def Walk.whenOf (v : Bool) (x : SmtTerm) : Walk → Walk
  | .nil => .nil
  | a => .when v x a

/-- Evaluation goes through the call `c`, where `r` reduces the conditions. -/
def Walk.has (r : SmtTerm → SmtTerm) (c : SmtTerm) : Walk → Bool
  | .nil => false
  | .call c' => @BEq.beq _ smtBEq c' c
  | .both a b => a.has r c || b.has r c
  | .ite x a b =>
    let x' := r x
    if x' = .Boolean true then a.has r c else if x' = .Boolean false then b.has r c else
      a.has r c && b.has r c
  | .when v x a => a.has r c && decide (r x = .Boolean v)

/-- The calls that evaluation may go through, whatever the conditions. -/
def Walk.leaves : Walk → List SmtTerm
  | .nil => []
  | .call c => [c]
  | .both a b | .ite _ a b => a.leaves ++ b.leaves
  | .when _ _ a => a.leaves

theorem Walk.mem_leaves {r : SmtTerm → SmtTerm} {c : SmtTerm} : ∀ {W : Walk}, W.has r c = true → c ∈ W.leaves
  | .nil, h => by cases h
  | .call c', h => by rw [(smtBEq_iff _ _).mp h]; exact List.mem_singleton_self _
  | .both a b, h => by
    simp only [Walk.has, Bool.or_eq_true] at h
    exact List.mem_append.mpr (h.imp Walk.mem_leaves Walk.mem_leaves)
  | .ite x a b, h => by
    simp only [Walk.has] at h
    refine List.mem_append.mpr ?_
    split at h
    · exact .inl (Walk.mem_leaves h)
    · split at h
      · exact .inr (Walk.mem_leaves h)
      · exact .inl (Walk.mem_leaves ((Bool.and_eq_true _ _).mp h).1)
  | .when v x a, h => by
    simp only [Walk.has] at h
    exact Walk.mem_leaves (W := a) ((Bool.and_eq_true _ _).mp h).1

/-- The calls that evaluating the expression of a term may go through, seen through `w` (`reachesW`). -/
def walkOf (w : SmtTerm → SmtTerm) : Bool → SmtTerm → Walk
  | top, .Apply f a =>
    let W := (walkOf w false f).seq (walkOf w true a)
    if top && isCall f then .both (.call (w (SmtTerm.Apply f a))) W else W
  | _, .ite x a b => (walkOf w true x).seq (Walk.iteOf (w x) (walkOf w true a) (walkOf w true b))
  | _, .and x y => (walkOf w true x).seq (Walk.whenOf true (w x) (walkOf w true y))
  | _, .or x y => (walkOf w true x).seq (Walk.whenOf false (w x) (walkOf w true y))
  | _, .imp x y => (walkOf w true x).seq (Walk.whenOf true (w x) (walkOf w true y))
  | _, .not x => walkOf w true x
  | _, .uneg x => walkOf w true x
  | _, .eq x y => (walkOf w true x).seq (walkOf w true y)
  | _, .plus x y => (walkOf w true x).seq (walkOf w true y)
  | _, .neg x y => (walkOf w true x).seq (walkOf w true y)
  | _, .mult x y => (walkOf w true x).seq (walkOf w true y)
  | _, .div x y => (walkOf w true x).seq (walkOf w true y)
  | _, .qdiv x y => (walkOf w true x).seq (walkOf w true y)
  | _, .mod x y => (walkOf w true x).seq (walkOf w true y)
  | _, .lt x y => (walkOf w true x).seq (walkOf w true y)
  | _, .gt x y => (walkOf w true x).seq (walkOf w true y)
  | _, .leq x y => (walkOf w true x).seq (walkOf w true y)
  | _, .geq x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvneg x => walkOf w true x
  | _, .bvnot x => walkOf w true x
  | _, .bvadd x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvsub x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvmul x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvudiv x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvurem x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvult x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvugt x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvule x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvuge x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvsdiv x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvsrem x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvsmod x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvslt x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvsgt x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvsle x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvsge x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvand x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvor x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvxor x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvshl x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvashr x y => (walkOf w true x).seq (walkOf w true y)
  | _, .bvlshr x y => (walkOf w true x).seq (walkOf w true y)
  | _, .extract _ _ x => walkOf w true x
  | _, .zero_extend _ x => walkOf w true x
  | _, .sign_extend _ x => walkOf w true x
  | _, .ubv_to_int x => walkOf w true x
  | _, .sbv_to_int x => walkOf w true x
  | _, .int_to_bv _ x => walkOf w true x
  | _, .str_len x => walkOf w true x
  | _, .str_concat x y => (walkOf w true x).seq (walkOf w true y)
  | _, .str_substr x y z => (walkOf w true x).seq ((walkOf w true y).seq (walkOf w true z))
  | _, .set_singleton x => walkOf w true x
  | _, .set_union x y => (walkOf w true x).seq (walkOf w true y)
  | _, .set_inter x y => (walkOf w true x).seq (walkOf w true y)
  | _, .set_minus x y => (walkOf w true x).seq (walkOf w true y)
  | _, .set_member x y => (walkOf w true x).seq (walkOf w true y)
  | _, .set_subset x y => (walkOf w true x).seq (walkOf w true y)
  | _, .select x y => (walkOf w true x).seq (walkOf w true y)
  | _, .store x y z => (walkOf w true x).seq ((walkOf w true y).seq (walkOf w true z))
  | _, _ => .nil

theorem has_seq (r : SmtTerm → SmtTerm) (c : SmtTerm) (a b : Walk) :
    (a.seq b).has r c = (a.has r c || b.has r c) := by
  cases a <;> cases b <;> simp [Walk.seq, Walk.has]

theorem has_iteOf (r : SmtTerm → SmtTerm) (c x : SmtTerm) (a b : Walk) :
    (Walk.iteOf x a b).has r c = (Walk.ite x a b).has r c := by
  cases a <;> cases b <;> simp [Walk.iteOf, Walk.has]

theorem has_whenOf (r : SmtTerm → SmtTerm) (c : SmtTerm) (v : Bool) (x : SmtTerm) (a : Walk) :
    (Walk.whenOf v x a).has r c = (a.has r c && decide (r x = .Boolean v)) := by
  cases a <;> simp [Walk.whenOf, Walk.has]

theorem smtBEq_eq (a b : SmtTerm) : (@BEq.beq _ smtBEq a b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, smtBEq_iff, decide_eq_true_eq]

theorem has_walkOf (w : SmtTerm → SmtTerm) (K : List (SmtTerm × Bool)) (c : SmtTerm) (top : Bool)
    (t : SmtTerm) : (walkOf w top t).has (red K) c = reachesW w K c top t := by
  fun_induction reachesW w K c top t with
  | case1 top f a ih1 ih2 =>
    simp only [walkOf]
    split
    · next h => simp only [Walk.has, has_seq, ih1, ih2, h, Bool.true_and, Bool.or_assoc, smtBEq_eq]
    · next h =>
      simp only [has_seq, ih1, ih2, Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_or]
  | case2 _ x a b ihx iha ihb =>
    simp only [walkOf, has_seq, has_iteOf, Walk.has, ihx, iha, ihb, Bool.or_assoc]
    refine congrArg _ ?_
    split
    · next h =>
      rw [h]
      cases reachesW w K c true a <;> cases reachesW w K c true b <;> rfl
    · split
      · next h h' =>
        rw [h']
        cases reachesW w K c true a <;> cases reachesW w K c true b <;> rfl
      · next h h' => simp only [decide_eq_false h, decide_eq_false h', Bool.false_and, Bool.false_or]
  | _ =>
    first
    | (simp only [walkOf, has_seq, *, Bool.or_assoc]; done)
    | (simp only [walkOf, has_seq, has_whenOf, *, Bool.and_comm]; done)
    | simp_all [walkOf, Walk.has]

/-- What `reachesBody` reads of the equations `eqs`: the function of each, its parameters and its body. -/
def eqBodies (eqs : List Equation) : List (SmtTerm × List (native_String × SmtType) × SmtTerm) :=
  eqs.filterMap fun e => match __eo_to_smt e.term with
    | .eq lhs rhs => some (smtHead lhs, e.params, rhs)
    | _ => none

/-- The calls that evaluating the body of the function that `c` calls may go through. -/
def bodyWalk (es : List (SmtTerm × List (native_String × SmtType) × SmtTerm)) (c : SmtTerm) : List Walk :=
  let h := smtHead c
  let us := smtArgs c
  es.flatMap fun e => if decide (e.1 = h) && paramsB e.2.1 us then
    [walkOf (substSmt (bindParams e.2.1 us)) true e.2.2] else []

theorem has_bodyWalk (eqs : List Equation) (K : List (SmtTerm × Bool)) (c c' : SmtTerm) :
    ((bodyWalk (eqBodies eqs) c').any fun W => W.has (red K) c) = reachesBody eqs K c c' := by
  rw [Bool.eq_iff_iff]
  simp only [bodyWalk, eqBodies, List.mem_flatMap, List.mem_filterMap, reachesBody, List.any_eq_true]
  constructor
  · rintro ⟨W, ⟨e', ⟨e, he, h⟩, hc⟩, hW⟩
    refine ⟨e, he, ?_⟩
    split at h <;> cases h
    split at hc
    · next _ _ _ heq hp =>
      rw [heq]
      dsimp only at hp hc ⊢
      rw [hp, Bool.true_and, ← has_walkOf, ← List.mem_singleton.mp hc]
      exact hW
    · cases hc
  · rintro ⟨e, he, h⟩
    split at h
    · next lhs rhs heq =>
      simp only [Bool.and_eq_true] at h
      refine ⟨_, ⟨(smtHead lhs, e.params, rhs), ⟨e, he, by rw [heq]⟩, ?_⟩, (has_walkOf ..).trans h.2⟩
      rw [ite_eq_left (by simp only [h, Bool.and_self])]
      exact List.mem_singleton_self _
    · cases h

/-! ## The tables -/

/-- `groupTab`, of pairs whose equal parts are one object. -/
def groupTabOf {β : Type} (l : List (SmtTerm × β)) : @Std.HashMap SmtTerm (List β) smtBEq _ :=
  l.foldr (fun q (T : @Std.HashMap SmtTerm (List β) smtBEq _) => T.insert q.1 (q.2 :: T.getD q.1 [])) ∅

theorem groupTabOf_getD {β : Type} (l : List (SmtTerm × β)) (c : SmtTerm) :
    (groupTabOf l).getD c [] = (l.filter fun q => decide (q.1 = c)).map Prod.snd := by
  induction l with
  | nil => simp [groupTabOf]
  | cons q l ih =>
    rw [groupTabOf, List.foldr_cons, ← groupTabOf, @Std.HashMap.getD_insert _ _ smtBEq _ _
      (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
      (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)]
    by_cases hc : q.1 = c
    · rw [ite_eq_left ((smtBEq_iff _ _).mpr hc), hc, ih, List.filter_cons_of_pos (by simp [hc])]
      rfl
    · rw [ite_eq_right (fun h => hc ((smtBEq_iff _ _).mp h)), ih, List.filter_cons_of_neg (by simp [hc])]

/-- For each term of the pairs `l`, what they give it. -/
def groupTab {β : Type} (l : List (SmtTerm × β)) : @Std.HashMap SmtTerm (List β) smtBEq _ := groupTabOf (oneObject l)

theorem groupTab_getD {β : Type} (l : List (SmtTerm × β)) (c : SmtTerm) :
    (groupTab l).getD c [] = (l.filter fun q => decide (q.1 = c)).map Prod.snd := by
  rw [groupTab, oneObject_eq, groupTabOf_getD]

theorem groupTab_cons {β : Type} (q : SmtTerm × β) (l : List (SmtTerm × β)) :
    groupTab (q :: l) = (groupTab l).insert q.1 (q.2 :: (groupTab l).getD q.1 []) := by
  simp only [groupTab, oneObject_eq, groupTabOf, List.foldr_cons]

/-- The calls that evaluating the base clauses may go through. -/
def baseWalks (p : Paths) : List Walk := p.base.map fun t => walkOf id true (__eo_to_smt t)

/-- What is known of the calls `J`, each with a guard where it has a value: the guards of each call, the
bodies and base clauses whose evaluation may go through each call, with the guards of the calls of the
former, and the calls that may apply one of the lambdas that are looked for. -/
structure CallIdx where
  guards : @Std.HashMap SmtTerm (List SmtTerm) smtBEq _
  walks : @Std.HashMap SmtTerm (List (Option SmtTerm × Walk)) smtBEq _
  apps : List SmtTerm

/-- The table of the calls `J`: `bs` are the base clauses (`baseWalks`), and `es` gives the bodies of the
functions of calls (`bodyWalk`). -/
def callIdx (D : List Data) (qs : List LamCode) (bs : List Walk) (es : SmtTerm → List Walk)
    (J : List (SmtTerm × SmtTerm)) : CallIdx :=
  let Ws : List (Option SmtTerm × Walk) := bs.map (none, ·) ++ J.flatMap fun j => (es j.2).map (some j.1, ·)
  { guards := groupTab (J.map fun j => (j.2, j.1))
    walks := groupTab (Ws.flatMap fun e => e.2.leaves.uniqT.map (·, e))
    apps := (J.map Prod.snd).uniqT.filter fun c => qs.any fun q => decide (c = q.call D (smtArgs c)) }

/-- `calledIn`, from the table `T`, where `m` has the literals. -/
def CallIdx.called (T : CallIdx) (m : LitO) (c : SmtTerm) : Bool :=
  (T.guards.getD c []).any fun g => decide (m.get? g = some true)

/-- `reachedBy0`, from the table `T`, where `m` has the literals `K`. -/
def CallIdx.by0 (T : CallIdx) (alls : List (native_String × SmtType × SmtTerm)) (m : LitO)
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  ((T.walks.getD c []).any fun e => (match e.1 with
    | some g => decide (m.get? g = some true)
    | none => true) && e.2.has (redO m K) c) || alls.any fun a => (smtArgs c).any fun u => reachesAll K c a u

/-- `reachedBy`, from the table `T`, where `m` has the literals `K`. -/
def CallIdx.by (T : CallIdx) (alls : List (native_String × SmtType × SmtTerm)) (m : LitO)
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  T.by0 alls m K c || (eqAlts K c).any (T.by0 alls m K)

/-- `lamAppsIn`, from the table `T`, where `m` has the literals `K`. -/
def CallIdx.lamApps (T : CallIdx) (D : List Data) (qs : List LamCode) (m : LitO)
    (K : List (SmtTerm × Bool)) : List (LamCode × List SmtTerm) :=
  (T.apps.filter (T.called m)).flatMap fun c => match smtArgs c with
    | u :: us => (qs.filter fun q => decide (c = q.call D (u :: us)) && valueSortB q.code &&
        termEqIn K u q.code && conjunctsTrueIn K (.Boolean true) q.guard &&
        paramsB q.eq.params (q.code :: us)).map (·, us)
    | [] => []

/-- The bodies of the lambdas that `CallIdx.lamApps` gives. -/
def lamWalks (D : List Data) (S : List Sig) (as : List (LamCode × List SmtTerm)) : List Walk :=
  as.map fun a => walkOf (substSmt (a.1.subst D a.2)) true (a.1.bodyT D S)

/-- `Paths.reachedLam`, from the table `T`, where `m` has the literals `K` and `ls` are the bodies of the
lambdas that are applied (`lamWalks`). -/
def CallIdx.lamBy (T : CallIdx) (alls : List (native_String × SmtType × SmtTerm)) (m : LitO)
    (K : List (SmtTerm × Bool)) (ls : List Walk) (c : SmtTerm) : Bool :=
  let cs := eqAlts K c
  T.by0 alls m K c || cs.any (T.by0 alls m K) ||
    (c :: cs).any fun c' => T.called m c' || ls.any fun W => W.has (redO m K) c'

section
variable (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode) (J : List (SmtTerm × SmtTerm))
  {m : LitO} {K : List (SmtTerm × Bool)}

theorem callIdx_called (bs : List Walk) (es : SmtTerm → List Walk) (hm : m.Of K) :
    (callIdx D qs bs es J).called m = calledIn J K := by
  funext c
  simp only [CallIdx.called, callIdx, groupTab_getD, List.filter_map, List.map_map, List.any_map, List.any_filter,
    calledIn, hm _, Function.comp_def]

theorem callIdx_guards (bs : List Walk) (es : SmtTerm → List Walk) (g c : SmtTerm) :
    ((callIdx D qs bs es J).guards.getD c []).contains g = J.contains (g, c) := by
  rw [Bool.eq_iff_iff]
  simp [callIdx, groupTab_getD]

theorem callIdx_by0 (hm : m.Of K) : (callIdx D qs (baseWalks p) (bodyWalk (eqBodies p.eqs)) J).by0 p.alls m K =
    reachedBy0 p.eqs p.base p.alls J K := by
  funext c
  have h : (((callIdx D qs (baseWalks p) (bodyWalk (eqBodies p.eqs)) J).walks.getD c []).any fun e => (match e.1 with
      | some g => decide (m.get? g = some true)
      | none => true) && e.2.has (redO m K) c) =
      (p.base.any (fun t => reaches K c true (__eo_to_smt t)) ||
        J.any fun q => decide (known K q.1 = some true) && reachesBody p.eqs K c q.2) := by
    simp only [callIdx, groupTab_getD, redO_fun hm, ← has_bodyWalk]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_append,
      List.mem_eraseDups, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, baseWalks, reaches]
    constructor
    · rintro ⟨e, ⟨q, ⟨⟨e', he, c', hc', rfl⟩, rfl⟩, rfl⟩, h1, h2⟩
      rcases he with ⟨W, ⟨t, ht, rfl⟩, rfl⟩ | ⟨j, hj, W, hW, rfl⟩
      · exact .inl ⟨t, ht, (has_walkOf ..).symm.trans h2⟩
      · exact .inr ⟨j, hj, by simpa [hm _] using h1, W, hW, h2⟩
    · rintro (⟨t, ht, h⟩ | ⟨j, hj, hk, W, hW, h⟩)
      · have h := (has_walkOf ..).trans h
        exact ⟨(none, _), ⟨(c, _), ⟨⟨(none, _), .inl ⟨_, ⟨t, ht, rfl⟩, rfl⟩, c, Walk.mem_leaves h, rfl⟩, rfl⟩, rfl⟩, rfl, h⟩
      · exact ⟨(some j.1, W), ⟨(c, _), ⟨⟨(some j.1, W), .inr ⟨j, hj, W, hW, rfl⟩, c, Walk.mem_leaves h, rfl⟩, rfl⟩, rfl⟩,
          by simpa [hm _] using hk, h⟩
  rw [CallIdx.by0, h, reachedBy0, Bool.or_assoc, Bool.or_assoc, Bool.or_comm (J.any _)]

theorem callIdx_by (hm : m.Of K) : (callIdx D qs (baseWalks p) (bodyWalk (eqBodies p.eqs)) J).by p.alls m K =
    reachedBy p.eqs p.base p.alls J K := by
  funext c
  rw [CallIdx.by, reachedBy, callIdx_by0 p D qs J hm]

theorem callIdx_lamApps (bs : List Walk) (es : SmtTerm → List Walk) (hm : m.Of K) :
    (callIdx D qs bs es J).lamApps D qs m K = lamAppsIn D qs J K := by
  have hf : ∀ (f : SmtTerm → List (LamCode × List SmtTerm)) (g h : SmtTerm → Bool)
      (_ : ∀ c, g c = false → f c = []) (l : List SmtTerm),
      ((l.filter g).filter h).flatMap f = (l.filter h).flatMap f := by
    intro f g h hg l
    induction l with
    | nil => rfl
    | cons c l ih =>
      cases hc : g c <;> cases hh : h c <;> simp [-List.filter_filter, hc, hh, ih, hg]
  rw [CallIdx.lamApps, callIdx_called D qs J bs es hm]
  refine hf _ _ _ (fun c hc => ?_) _
  split
  · next u us h =>
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro q hq
    have := List.any_eq_false.mp hc q hq
    rw [h] at this
    simp only [decide_eq_true_eq] at this
    simp [this]
  · rfl

theorem callIdx_lamBy (hm : m.Of K) :
    (callIdx D qs (baseWalks p) (bodyWalk (eqBodies p.eqs)) J).lamBy p.alls m K
      (lamWalks D S (lamAppsIn D qs J K)) = p.reachedLam D S qs J K := by
  funext c
  simp only [CallIdx.lamBy, callIdx_by0 p D qs J hm, callIdx_called D qs J _ _ hm, lamWalks, List.any_map,
    Function.comp_def, redO_fun hm, has_walkOf, Paths.reachedLam, reachedBy]

end

end Inox.Rules
