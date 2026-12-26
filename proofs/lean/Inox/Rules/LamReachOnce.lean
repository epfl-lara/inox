/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.LamReach
public import Inox.Rules.EqTab
public import Inox.Rules.ReachTab
public import Inox.Rules.Coverage.Units

@[expose] public section

/-!
# The calls in the bodies of lambdas, with what is known in tables

`lamCalls` collects what each guard makes known (`Paths.knowLam`), each time from scratch: it reads the
definitions to put in place out of all those of the certificate for each term, and it compares each
literal with all others. `lamCallsOnce` reads the definitions once, keeps the terms with these in
place and the literals in tables, and collects what doesn't depend on the calls found so far once
for each guard. The equations of the definitions, which each guard makes known, are in tables that all
share (`LitTab`), and a definition is only read where one of its conditions is known (`WatchTab`). The
compiler uses it for `lamCalls` (`lamCalls_eq_once`).
-/

namespace Inox.Rules

open Eo SmtEval Smtm Logos Inox.Bridge Inox.Fresh Inox.Extend
open Inox.Rules.Coverage (LitSet)

/-! ## Lists of literals -/

/-- The table of the literals `K`. -/
def litSet (K : List (SmtTerm × Bool)) (m : LitSet := {}) : LitSet := K.foldl LitSet.add m

theorem litSet_of : ∀ {K S : List (SmtTerm × Bool)} {m : LitSet}, m.Of S → (litSet K m).Of (S ++ K)
  | [], S, m, h => by simpa [litSet] using h
  | k :: K, S, m, h => by
    have h' : (m.add k).Of (S ++ [k]) := fun l => by
      rw [LitSet.has_add, h, List.mem_append, List.mem_singleton, or_comm]
    simpa [litSet] using litSet_of (K := K) h'

theorem litSet_nil : LitSet.Of {} [] := fun l => by
  obtain ⟨t, v⟩ := l
  cases v <;> simp [LitSet.has, LitSet.side]

theorem has_eq_contains {m : LitSet} {S : List (SmtTerm × Bool)} (h : m.Of S) (l : SmtTerm × Bool) :
    m.has l = S.contains l := by
  rw [Bool.eq_iff_iff, h, List.contains_iff_mem]

/-- The literals of `K` that `m` doesn't have, each once, after the reverse of `acc`. -/
def dedupGo : List (SmtTerm × Bool) → LitSet → List (SmtTerm × Bool) → List (SmtTerm × Bool)
  | [], _, acc => acc.reverse
  | k :: K, m, acc => if m.has k then dedupGo K m acc else dedupGo K (m.add k) (k :: acc)

/-- `List.eraseDups`, with the literals in a table. -/
def dedupLits (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) := dedupGo K {} []

theorem dedupGo_eq : ∀ (K : List (SmtTerm × Bool)) {m : LitSet} {acc : List (SmtTerm × Bool)}, m.Of acc →
    dedupGo K m acc = List.eraseDupsBy.loop (· == ·) K acc
  | [], _, _, _ => rfl
  | k :: K, m, acc, h => by
    have hc : acc.any (k == ·) = m.has k := by
      rw [has_eq_contains h, List.contains_eq_any_beq]
    unfold dedupGo List.eraseDupsBy.loop
    rw [hc]
    cases hk : m.has k
    · exact dedupGo_eq K fun l => by rw [LitSet.has_add, h, List.mem_cons]
    · exact dedupGo_eq K h

theorem dedupLits_eq (K : List (SmtTerm × Bool)) : dedupLits K = K.eraseDups :=
  dedupGo_eq K litSet_nil

theorem known_isNone (K : List (SmtTerm × Bool)) (t : SmtTerm) :
    (known K t).isNone = (!K.contains (t, true) && !K.contains (t, false)) := by
  induction K with
  | nil => rfl
  | cons k K ih =>
    obtain ⟨u, v⟩ := k
    unfold known
    by_cases h : u = t
    · subst h; cases v <;> simp
    · have h' : ¬ t = u := fun e => h e.symm
      simp [h, h', ih]

/-! ## The definitions -/

/-- The definitions whose conditions are Booleans, with the conjuncts of these. -/
def boolDefs (p : Paths) : List (SmtTerm × List SmtTerm) :=
  p.defs.filterMap fun d =>
    if decide (__smtx_typeof d.2 = SmtType.Bool) then some (d.1, conjuncts d.2) else none

/-- `Paths.withDefined`, where `ds` are the definitions of `boolDefs` and `m` has the literals `K`. -/
def withDefinedM (ds : List (SmtTerm × List SmtTerm)) :
    Nat → LitSet → List (SmtTerm × Bool) → LitSet × List (SmtTerm × Bool)
  | 0, m, K => (m, K)
  | n + 1, m, K =>
    let new := ds.filterMap fun d =>
      if !m.has (d.1, true) && !m.has (d.1, false) &&
        d.2.all fun t => decide (t = .Boolean true) || m.has (t, true) then some (d.1, true) else none
    if new.isEmpty then (m, K) else withDefinedM ds n (litSet new m) (K ++ new)

theorem withDefinedM_spec (p : Paths) : ∀ (n : Nat) {m : LitSet} {K : List (SmtTerm × Bool)}, m.Of K →
    (withDefinedM (boolDefs p) n m K).1.Of (p.withDefined n K) ∧
      (withDefinedM (boolDefs p) n m K).2 = p.withDefined n K
  | 0, _, _, h => ⟨h, rfl⟩
  | n + 1, m, K, h => by
    have hnew : ((boolDefs p).filterMap fun d =>
        if !m.has (d.1, true) && !m.has (d.1, false) &&
          d.2.all fun t => decide (t = .Boolean true) || m.has (t, true) then some (d.1, true) else none) =
        (p.defs.filter fun d => (known K d.1).isNone &&
          conjunctsTrueIn K (.Boolean true) d.2).map fun d => (d.1, true) := by
      rw [boolDefs, List.filterMap_filterMap, ← List.filterMap_eq_filter, List.map_filterMap]
      refine List.filterMap_congr fun d _ => ?_
      have ht : termTrueIn K (.Boolean true) =
          fun t => decide (t = .Boolean true) || K.contains (t, true) := by
        funext t; simp [termTrueIn]
      simp only [has_eq_contains h, known_isNone, conjunctsTrueIn, ht]
      by_cases ht : __smtx_typeof d.2 = SmtType.Bool
      · simp only [ht, decide_true, ite_true, Option.bind_some, Bool.true_and, Option.guard]
        split <;> rfl
      · simp [ht, Option.guard]
    unfold withDefinedM Paths.withDefined
    simp only [hnew, List.isEmpty_map]
    generalize p.defs.filter _ = new
    cases new with
    | nil => exact ⟨h, rfl⟩
    | cons d new => exact withDefinedM_spec p n (litSet_of h)

/-- Some definitions (`boolDefs`), each with the number of the first of its conditions, and the numbers of
these conditions, or `0` for one without any. -/
structure WatchTab where
  num : @Std.HashMap SmtTerm Nat smtBEq _
  ds : List (Nat × SmtTerm × List SmtTerm)

/-- The number of the condition `t`. -/
def WatchTab.at (W : WatchTab) (t : SmtTerm) : Nat := W.num.getD t 0

/-- The first of the conditions `ts` that isn't `true`. -/
def watched (ts : List SmtTerm) : Option SmtTerm := ts.find? fun t => !decide (t = .Boolean true)

/-- The table of the definitions `ds`. -/
def watchTab (ds : List (SmtTerm × List SmtTerm)) : WatchTab :=
  let num := (ds.filterMap fun d => watched d.2).foldl
    (fun (m : @Std.HashMap SmtTerm Nat smtBEq _) t => if m.contains t then m else m.insert t (m.size + 1)) ∅
  let W : WatchTab := ⟨num, []⟩
  { W with ds := ds.map fun d => (((watched d.2).map W.at).getD 0, d) }

/-- `withDefinedM`, where `hit` has the numbers of the conditions of `K`: it doesn't read the conditions of a
definition whose first one isn't known. -/
def withDefinedT (W : WatchTab) :
    Nat → LitSet → Std.HashSet Nat → List (SmtTerm × Bool) → LitSet × List (SmtTerm × Bool)
  | 0, m, _, K => (m, K)
  | n + 1, m, hit, K =>
    let new := W.ds.filterMap fun d =>
      if d.1 != 0 && !hit.contains d.1 then none
      else if !m.has (d.2.1, true) && !m.has (d.2.1, false) &&
        d.2.2.all fun t => decide (t = .Boolean true) || m.has (t, true) then some (d.2.1, true) else none
    if new.isEmpty then (m, K)
    else withDefinedT W n (litSet new m) (hit.insertMany (new.map fun k => W.at k.1)) (K ++ new)

theorem withDefinedT_eq (ds : List (SmtTerm × List SmtTerm)) : ∀ (n : Nat) {m : LitSet} {hit : Std.HashSet Nat}
    {K : List (SmtTerm × Bool)}, m.Of K → (∀ k ∈ K, hit.contains ((watchTab ds).at k.1) = true) →
    withDefinedT (watchTab ds) n m hit K = withDefinedM ds n m K
  | 0, _, _, _, _, _ => rfl
  | n + 1, m, hit, K, hm, hh => by
    have hds : (watchTab ds).ds = ds.map fun d => (((watched d.2).map (watchTab ds).at).getD 0, d) := rfl
    unfold withDefinedT withDefinedM
    rw [hds, List.filterMap_map]
    have hnew : ((fun d : Nat × SmtTerm × List SmtTerm => if d.1 != 0 && !hit.contains d.1 then none
        else if !m.has (d.2.1, true) && !m.has (d.2.1, false) &&
          d.2.2.all fun t => decide (t = .Boolean true) || m.has (t, true) then some (d.2.1, true) else none) ∘
          fun d => (((watched d.2).map (watchTab ds).at).getD 0, d)) =
        fun d => if !m.has (d.1, true) && !m.has (d.1, false) &&
          d.2.all fun t => decide (t = .Boolean true) || m.has (t, true) then some (d.1, true) else none := by
      funext d
      simp only [Function.comp_apply]
      split
      · next h =>
        cases hw : watched d.2 with
        | none => simp [hw] at h
        | some w =>
          simp only [hw, Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true'] at h
          have hf : (d.2.all fun t => decide (t = .Boolean true) || m.has (t, true)) = false := by
            rw [List.all_eq_false]
            refine ⟨w, List.mem_of_find?_eq_some hw, ?_⟩
            have h1 := List.find?_some hw
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
            intro ht
            simp only [h1, decide_false, Bool.false_or] at ht
            rw [hh _ ((hm _).mp ht)] at h
            exact Bool.noConfusion h.2
          simp [hf]
      · rfl
    rw [hnew]
    dsimp only
    split
    · rfl
    · refine withDefinedT_eq ds n (litSet_of hm) fun k hk => ?_
      rw [Std.HashSet.contains_insertMany_list, Bool.or_eq_true]
      exact (List.mem_append.mp hk).imp (hh k) fun h =>
        List.contains_iff_mem.mpr (List.mem_map_of_mem (f := fun k => (watchTab ds).at k.1) h)

/-- The terms `ts` with what `f` makes of them, in a table. -/
def tabOf (f : SmtTerm → SmtTerm) (ts : List SmtTerm) : Std.HashMap SmtTerm SmtTerm :=
  ts.foldl (fun m t => if m.contains t then m else m.insert t (f t)) ∅

/-- `f`, reading its value out of the table where that has it. -/
@[inline] def byTab (f : SmtTerm → SmtTerm) (m : Std.HashMap SmtTerm SmtTerm) (t : SmtTerm) : SmtTerm :=
  match m[t]? with
  | some u => u
  | none => f t

theorem byTab_tabOf (f : SmtTerm → SmtTerm) (ts : List SmtTerm) : byTab f (tabOf f ts) = f := by
  have h : ∀ (ts : List SmtTerm) (m : Std.HashMap SmtTerm SmtTerm), (∀ t u, m[t]? = some u → u = f t) →
      ∀ t u, (ts.foldl (fun m t => if m.contains t then m else m.insert t (f t)) m)[t]? = some u →
        u = f t := by
    intro ts
    induction ts with
    | nil => exact fun _ h => h
    | cons a ts ih =>
      intro m hm
      refine ih _ fun t u hu => ?_
      dsimp only at hu
      split at hu
      · exact hm t u hu
      · rw [Std.HashMap.getElem?_insert] at hu
        split at hu
        · next he => rw [← eq_of_beq he]; exact (Option.some.inj hu).symm
        · exact hm t u hu
  funext t
  unfold byTab
  split
  · next u hu => exact h ts ∅ (by simp) t u hu
  · rfl

/-! ## Definitions in place -/

/-- The terms of the constants that `σ` binds. -/
def constTab (σ : List (native_String × SmtType × SmtTerm)) : Std.HashMap SmtTerm SmtTerm :=
  σ.foldr (fun e m => m.insert (.UConst e.1 e.2.1) e.2.2) ∅

theorem constTab_get (s : native_String) (T : SmtType) : ∀ (σ : List (native_String × SmtType × SmtTerm)),
    ((constTab σ)[SmtTerm.UConst s T]?).getD (.UConst s T) = substConst σ s T
  | [] => by simp [constTab, substConst]
  | e :: σ => by
    have ih := constTab_get s T σ
    rw [constTab, List.foldr_cons, ← constTab, Std.HashMap.getElem?_insert, substConst, List.find?_cons]
    rw [substConst] at ih
    by_cases h : e.1 = s ∧ e.2.1 = T
    · simp [h.1, h.2]
    · have h1 : (SmtTerm.UConst e.1 e.2.1 == .UConst s T) = false := by simpa using h
      have h2 : (e.1 == s && e.2.1 == T) = false := by
        rw [Bool.eq_false_iff]
        intro h'
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        exact h h'
      rw [h1, h2]
      exact ih

/-- `substSmt`, where `m` has the terms of the constants that `σ` binds. -/
def substSmtT (σ : List (native_String × SmtType × SmtTerm)) (m : Std.HashMap SmtTerm SmtTerm) : SmtTerm → SmtTerm
  | .UConst s T => (m[SmtTerm.UConst s T]?).getD (.UConst s T)
  | .not a => .not (substSmtT σ m a)
  | .Apply a b => .Apply (substSmtT σ m a) (substSmtT σ m b)
  | .or a b => .or (substSmtT σ m a) (substSmtT σ m b)
  | .and a b => .and (substSmtT σ m a) (substSmtT σ m b)
  | .imp a b => .imp (substSmtT σ m a) (substSmtT σ m b)
  | .eq a b => .eq (substSmtT σ m a) (substSmtT σ m b)
  | .plus a b => .plus (substSmtT σ m a) (substSmtT σ m b)
  | .neg a b => .neg (substSmtT σ m a) (substSmtT σ m b)
  | .mult a b => .mult (substSmtT σ m a) (substSmtT σ m b)
  | .lt a b => .lt (substSmtT σ m a) (substSmtT σ m b)
  | .leq a b => .leq (substSmtT σ m a) (substSmtT σ m b)
  | .gt a b => .gt (substSmtT σ m a) (substSmtT σ m b)
  | .geq a b => .geq (substSmtT σ m a) (substSmtT σ m b)
  | .div a b => .div (substSmtT σ m a) (substSmtT σ m b)
  | .mod a b => .mod (substSmtT σ m a) (substSmtT σ m b)
  | .select a b => .select (substSmtT σ m a) (substSmtT σ m b)
  | .set_union a b => .set_union (substSmtT σ m a) (substSmtT σ m b)
  | .set_inter a b => .set_inter (substSmtT σ m a) (substSmtT σ m b)
  | .set_minus a b => .set_minus (substSmtT σ m a) (substSmtT σ m b)
  | .set_member a b => .set_member (substSmtT σ m a) (substSmtT σ m b)
  | .set_subset a b => .set_subset (substSmtT σ m a) (substSmtT σ m b)
  | .ite c a b => .ite (substSmtT σ m c) (substSmtT σ m a) (substSmtT σ m b)
  | t => substSmt σ t

theorem substSmtT_eq (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm) :
    substSmtT σ (constTab σ) t = substSmt σ t := by
  fun_induction substSmtT σ (constTab σ) t <;> simp only [substSmt, constTab_get, *]

/-- `normT`, where `m` has the terms of the constants that `σ` binds. -/
def normTT (σ : List (native_String × SmtType × SmtTerm)) (m : Std.HashMap SmtTerm SmtTerm) :
    Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t =>
    if noBinder t then
      let t' := substSmtT σ m t
      if t' = t then t else normTT σ m n t'
    else t

theorem normTT_eq (σ : List (native_String × SmtType × SmtTerm)) : ∀ (n : Nat) (t : SmtTerm),
    normTT σ (constTab σ) n t = normT σ n t
  | 0, _ => rfl
  | n + 1, t => by simp only [normTT, normT, substSmtT_eq, normTT_eq σ n]

/-! ## Literals among which are given ones -/

/-- `fieldAlts`, where `same` gives the terms that the literals make the same. -/
def fieldAltsBy (same : SmtTerm → List SmtTerm) : SmtTerm → List SmtTerm
  | .Apply (.DtSel s d i j) a =>
    ((same a ++ fieldAltsBy same a).filterMap (selArg s d i j)).flatMap fun t => t :: same t
  | _ => []

theorem fieldAltsBy_eq (K : List (SmtTerm × Bool)) (t : SmtTerm) : fieldAltsBy (sameAs K) t = fieldAlts K t := by
  induction t using fieldAlts.induct with
  | case1 s d i j a ih => simp only [fieldAltsBy, fieldAlts, ih]
  | case2 t h => rw [fieldAltsBy, fieldAlts] <;> exact h

/-- `altEqs`, where `same` gives the terms that the literals make the same. -/
def altEqsBy (same : SmtTerm → List SmtTerm) (hs : List SmtTerm) : List (SmtTerm × Bool) :=
  hs.flatMap fun h => (same h ++ fieldAltsBy same h).map fun w => (.eq h w, true)

theorem altEqsBy_eq (K : List (SmtTerm × Bool)) (hs : List SmtTerm) : altEqsBy (sameAs K) hs = altEqs K hs :=
  List.flatMap_congr fun h _ => congrArg _ (congrArg _ (fieldAltsBy_eq K h))

/-- Literals, with the tables of what is asked of them. -/
structure LitTab where
  l : List (SmtTerm × Bool)
  set : LitSet
  map : LitMap
  /-- the numbers of the terms of the equalities among them, and these by the numbers -/
  eqs : NumTab × List (Nat × Nat)
  /-- whether all of these are terms that hold -/
  pos : Bool

/-- The tables of the literals `l`. -/
def litTab (l : List (SmtTerm × Bool)) : LitTab :=
  ⟨l, litSet l, litMap l, NumTab.empty.addPairs (eqPairs l), l.all (·.2)⟩

/-- `altEqs`, of the literals of `X` with `as` before them and `bs` after them. -/
def LitTab.altEqs (X : LitTab) (as bs : List (SmtTerm × Bool)) (hs : List SmtTerm) : List (SmtTerm × Bool) :=
  let A := X.eqs.1.addPairs (eqPairs as)
  let B := A.1.addPairs (eqPairs bs)
  let ns := A.2 ++ (X.eqs.2 ++ B.2)
  let n := ns.length
  altEqsBy (fun t => if valueSortB t then B.1.same ns n t else []) hs

theorem litTab_altEqs (l as bs : List (SmtTerm × Bool)) (hs : List SmtTerm) :
    (litTab l).altEqs as bs hs = Rules.altEqs (as ++ (l ++ bs)) hs := by
  have hp : eqPairs (as ++ (l ++ bs)) = eqPairs as ++ (eqPairs l ++ eqPairs bs) := by
    simp only [eqPairs, List.filterMap_append]
  rw [← altEqsBy_eq]
  unfold LitTab.altEqs litTab
  dsimp only
  have h0 := NumTab.empty.addPairs_spec (eqPairs l)
  generalize NumTab.empty.addPairs (eqPairs l) = L at h0
  have h1 := L.1.addPairs_spec (eqPairs as)
  generalize L.1.addPairs (eqPairs as) = A at h1
  have h2 := A.1.addPairs_spec (eqPairs bs)
  generalize A.1.addPairs (eqPairs bs) = B at h2
  have h : B.1.Of (eqPairs (as ++ (l ++ bs))) (A.2 ++ (L.2 ++ B.2)) := by
    rw [hp]
    exact (h1.2.mono h2.1).append ((h0.2.mono (h1.1.trans h2.1)).append h2.2)
  congr 1
  funext t
  rw [h.same, h.length]
  rfl

theorem eraseDups_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.eraseDups = l.eraseDups
  | _, [], _ => rfl
  | n + 1, a :: l, hn => by
    rw [List.eraseDups_cons, List.eraseDups_cons, List.filter_eq_self.mpr fun b hb => ?_,
      eraseDups_eraseDups n _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hn))]
    exact (List.mem_filter.mp (List.mem_eraseDups.mp hb)).2

/-- The literals of `tab`, each once, with `pre` before them and `post` after them. -/
structure LitsX where
  tab : LitTab
  pre : List (SmtTerm × Bool)
  post : List (SmtTerm × Bool)
  ok : tab = litTab tab.l ∧ dedupLits tab.l = tab.l

/-- The literals. -/
def LitsX.all (K : LitsX) : List (SmtTerm × Bool) := K.pre ++ (K.tab.l ++ K.post)

/-- The table of the values of the literals. -/
def LitsX.map (K : LitsX) : LitO :=
  if K.tab.pos && K.post.all (·.2) then ⟨litMap (K.pre ++ K.post), K.tab.map⟩ else .over (litMap K.all)

theorem known_of_pos : ∀ {K : List (SmtTerm × Bool)}, K.all (·.2) = true → ∀ (t : SmtTerm),
    known K t = none ∨ known K t = some true
  | [], _, _ => .inl rfl
  | k :: K, h, t => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold known
    split
    · exact .inr (congrArg some h.1)
    · exact known_of_pos h.2 t

theorem LitsX.map_of (K : LitsX) : K.map.Of K.all := by
  unfold LitsX.map
  split
  · next h =>
    rw [K.ok.1] at h
    simp only [litTab, Bool.and_eq_true] at h
    intro t
    have hm : K.tab.map = litMap K.tab.l := by rw [K.ok.1]; rfl
    simp only [LitO.get?, LitsX.all, hm, litMap_get, known_append]
    cases known K.pre t with
    | some b => rfl
    | none =>
      rcases known_of_pos h.1 t with h1 | h1 <;> rcases known_of_pos h.2 t with h2 | h2 <;> simp [h1, h2]
  · exact LitO.over_of _

/-- Whether `l` is one of the literals, where `m` has those of `pre` and `post`. -/
def LitsX.has (K : LitsX) (m : LitSet) (l : SmtTerm × Bool) : Bool := m.has l || K.tab.set.has l

theorem litTab_set (l : List (SmtTerm × Bool)) (k : SmtTerm × Bool) : (litTab l).set.has k = l.contains k := by
  have h : (litSet l).Of l := by simpa using litSet_of (K := l) litSet_nil
  exact has_eq_contains h k

theorem LitsX.has_eq (K : LitsX) (l : SmtTerm × Bool) :
    K.has (litSet (K.pre ++ K.post)) l = K.all.contains l := by
  have h : (litSet (K.pre ++ K.post)).Of (K.pre ++ K.post) := by
    simpa using litSet_of (K := K.pre ++ K.post) litSet_nil
  have hs : K.tab.set.has l = K.tab.l.contains l := by rw [K.ok.1]; exact litTab_set _ _
  rw [LitsX.has, has_eq_contains h, hs, LitsX.all, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_append]
  grind

theorem LitsX.has_fun (K : LitsX) : K.has (litSet (K.pre ++ K.post)) = K.all.contains :=
  funext K.has_eq

/-- `dedupLits (as ++ (X.l ++ bs))`, where `Y` has the literals of `X`, each once. -/
def dedupX (X Y : LitTab) (hY : Y = litTab (dedupLits X.l)) (as bs : List (SmtTerm × Bool)) : LitsX :=
  if as.any X.set.has then ⟨litTab [], dedupLits (as ++ (X.l ++ bs)), [], ⟨rfl, rfl⟩⟩
  else
    let m := litSet as
    ⟨Y, dedupLits as, dedupLits (bs.filter fun b => !m.has b && !X.set.has b), by
      subst hY
      exact ⟨rfl, by simp only [litTab, dedupLits_eq]; exact eraseDups_eraseDups _ _ (Nat.le_refl _)⟩⟩

theorem dedupX_all {X Y : LitTab} (hX : X = litTab X.l) (hY : Y = litTab (dedupLits X.l))
    (as bs : List (SmtTerm × Bool)) : (dedupX X Y hY as bs).all = dedupLits (as ++ (X.l ++ bs)) := by
  have hs : ∀ k, X.set.has k = X.l.contains k := fun k => by rw [hX]; exact litTab_set _ _
  have hm : (litSet as).Of as := by simpa using litSet_of (K := as) litSet_nil
  unfold dedupX
  split
  · simp [LitsX.all, litTab]
  · next h =>
    have h0 : X.l.removeAll as = X.l := by
      refine List.filter_eq_self.mpr fun k hk => ?_
      rw [Bool.not_eq_true']
      refine Bool.eq_false_iff.mpr fun hc => h (List.any_eq_true.mpr ⟨k, List.contains_iff_mem.mp hc, ?_⟩)
      rw [hs]
      exact List.contains_iff_mem.mpr hk
    subst hY
    simp only [LitsX.all, dedupLits_eq, litTab, has_eq_contains hm, hs]
    rw [List.eraseDups_append]
    congr 1
    have ha : (X.l ++ bs).removeAll as = X.l ++ bs.removeAll as := by
      simp only [List.removeAll, List.filter_append] at h0 ⊢
      rw [h0]
    rw [ha, List.eraseDups_append]
    congr 2
    simp only [List.removeAll, List.filter_filter]
    exact List.filter_congr fun k _ => Bool.and_comm _ _

/-- The tables of some literals, as they are and each once. -/
structure LitTab2 where
  raw : LitTab
  once : LitTab
  ok : once = litTab (dedupLits raw.l)

/-- The tables of the literals `l`. -/
def litTab2 (l : List (SmtTerm × Bool)) : LitTab2 := ⟨litTab l, litTab (dedupLits l), rfl⟩

/-! ## What is known -/

/-- What `Paths.knowEq` makes known whatever the calls, but for the equations of the definitions: `K` with
the constants whose definitions hold, with its table, and that with the definitions in place. `W` is the
table of the definitions of `boolDefs`, and `nm` puts definitions in place. -/
def knowPre (W : WatchTab) (nm : SmtTerm → SmtTerm) (K : List (SmtTerm × Bool)) :
    List (SmtTerm × Bool) × LitO × List (SmtTerm × Bool) :=
  let (m, K) := withDefinedT W 8 (litSet K) (Std.HashSet.insertMany ∅ (K.map fun k => W.at k.1)) K
  (K, .over (litMap K), K ++ (K.map fun k => (nm k.1, k.2)).filter fun k => !m.has k)

/-- `Paths.knowEq`, after `knowPre`, where `T` is the table of the calls (`callIdx`), and `X` has the
equations of the definitions. `inst` gives the equation of a call. -/
def knowPost (p : Paths) (inst : SmtTerm → Option SmtTerm) (T : CallIdx) (hs : List SmtTerm) (X : LitTab2)
    (K : List (SmtTerm × Bool) × LitO × List (SmtTerm × Bool)) : LitsX :=
  let bs := ((hs.filter fun h => T.called K.2.1 h || T.by p.alls K.2.1 K.1 h).filterMap inst).map (·, true)
  dedupX X.raw X.once X.ok K.2.2 (bs ++ X.raw.altEqs K.2.2 bs hs)

/-- The equations that `Paths.knowEq` adds for the definitions and the terms of `hs`. -/
def defEqsOf (p : Paths) (nm : SmtTerm → SmtTerm) (hs : List SmtTerm) : List (SmtTerm × Bool) :=
  p.defs.map (fun d => (.eq d.1 d.2, true)) ++
    (hs.filter valueSortB).map (fun h => (.eq h (nm h), true))

/-- The table of the calls `J` for `p` and the lambdas `qs`. -/
abbrev Paths.idx (p : Paths) (D : List Data) (qs : List LamCode) (J : List (SmtTerm × SmtTerm)) : CallIdx :=
  callIdx D qs (baseWalks p) (bodyWalk (eqBodies p.eqs)) J

theorem knowPost_eq (p : Paths) (D : List Data) (qs : List LamCode) (J : List (SmtTerm × SmtTerm)) (hs : List SmtTerm)
    (K : List (SmtTerm × Bool)) :
    (knowPost p (eqInstOfCall? p.eqs) (Paths.idx p D qs J) hs (litTab2 (defEqsOf p p.norm hs))
      (knowPre (watchTab (boolDefs p)) p.norm K)).all =
      p.knowEq J hs K := by
  obtain ⟨h1, h2⟩ := withDefinedM_spec p 8 (litSet_of (K := K) litSet_nil)
  have hw := withDefinedT_eq (boolDefs p) 8 (by simpa using litSet_of (K := K) litSet_nil)
    (hit := Std.HashSet.insertMany ∅ (K.map fun k => (watchTab (boolDefs p)).at k.1)) fun k hk => by
      rw [Std.HashSet.contains_insertMany_list, Bool.or_eq_true]
      exact .inr (List.contains_iff_mem.mpr
        (List.mem_map_of_mem (f := fun k => (watchTab (boolDefs p)).at k.1) hk))
  unfold knowPost knowPre Paths.knowEq Paths.withNorm
  simp only [List.nil_append] at h1 h2
  rw [dedupX_all rfl]
  rw [hw]
  generalize withDefinedM (boolDefs p) 8 (litSet K) K = r at h1 h2
  obtain ⟨m, K1⟩ := r
  dsimp only at h1 h2
  subst h2
  have hl : (litTab2 (defEqsOf p p.norm hs)).raw =
      litTab (defEqsOf p p.norm hs) := rfl
  have hl' : (litTab (defEqsOf p p.norm hs)).l = defEqsOf p p.norm hs := rfl
  rw [hl, hl']
  simp only [litTab_altEqs, dedupLits_eq, has_eq_contains h1, defEqsOf, List.append_assoc,
    callIdx_called D qs J _ _ (LitO.over_of _), callIdx_by p D qs J (LitO.over_of _)]

/-- What an application of a lambda gives whatever holds: the lambda, the function value and the other
arguments, the equations of its body, and what evaluating that goes through. -/
structure AppRead where
  q : LamCode
  u : SmtTerm
  us : List SmtTerm
  eqs : Thunk (List (SmtTerm × Bool))
  walk : Thunk Walk

/-- What the call `c` gives as an application of the lambdas `qs`, where `nm` puts definitions in place. -/
def appReads (nm : SmtTerm → SmtTerm) (D : List Data) (S : List Sig) (qs : List LamCode) (c : SmtTerm) :
    List AppRead :=
  match smtArgs c with
  | u :: us => (qs.filter fun q => decide (c = q.call D (u :: us)) && valueSortB q.code &&
      paramsB q.eq.params (q.code :: us)).map fun q =>
      { q := q, u := u, us := us
        eqs := Thunk.mk fun _ => if noBinder (q.bodyT D S) then
            let b := substSmt (q.subst D us) (q.bodyT D S)
            let l := q.call D (q.code :: us)
            [(.eq l b, true), (.eq l (nm b), true)]
          else []
        walk := Thunk.mk fun _ => walkOf (substSmt (q.subst D us)) true (q.bodyT D S) }
  | [] => []

/-- `termEqIn`, where `has` says what the literals are. -/
def termEqBy (has : SmtTerm × Bool → Bool) (a b : SmtTerm) : Bool :=
  decide (a = b) || has (.eq a b, true) || has (.eq b a, true)

/-- `conjunctsTrueIn`, where `has` says what the literals are. -/
def conjunctsTrueBy (has : SmtTerm × Bool → Bool) (g : SmtTerm) : Bool :=
  decide (__smtx_typeof g = SmtType.Bool) && (conjuncts g).all fun t => decide (t = .Boolean true) || has (t, true)

theorem conjunctsTrueBy_eq (K : List (SmtTerm × Bool)) (g : SmtTerm) :
    conjunctsTrueBy K.contains g = conjunctsTrueIn K (.Boolean true) g := by
  have ht : termTrueIn K (.Boolean true) = fun t => decide (t = .Boolean true) || K.contains (t, true) := by
    funext t; simp [termTrueIn]
  rw [conjunctsTrueBy, conjunctsTrueIn, ht]

/-- The applications of lambdas among the calls of the table `T` where `m` has the literals and `has` says
what these are, where `rd` gives those of a call (`appReads`). -/
def CallIdx.appsOf (T : CallIdx) (rd : SmtTerm → List AppRead) (m : LitO) (has : SmtTerm × Bool → Bool) :
    List AppRead :=
  (T.apps.filter (T.called m)).flatMap fun c => (rd c).filter fun a =>
    termEqBy has a.u a.q.code && conjunctsTrueBy has a.q.guard

theorem appsOf_map (T : CallIdx) (nm : SmtTerm → SmtTerm) (D : List Data) (S : List Sig) (qs : List LamCode)
    (m : LitO) (K : List (SmtTerm × Bool)) :
    (T.appsOf (appReads nm D S qs) m K.contains).map (fun a => (a.q, a.us)) = T.lamApps D qs m K := by
  unfold CallIdx.appsOf CallIdx.lamApps
  rw [List.map_flatMap]
  refine List.flatMap_congr fun c _ => ?_
  unfold appReads
  cases smtArgs c with
  | nil => rfl
  | cons u us =>
    dsimp only
    rw [List.filter_map, List.filter_filter, List.map_map]
    refine congrArg _ (List.filter_congr fun q _ => ?_)
    simp only [Function.comp_apply, conjunctsTrueBy_eq]
    rw [show termEqBy K.contains u q.code = termEqIn K u q.code from rfl]
    ac_rfl

theorem appsOf_read {T : CallIdx} {nm : SmtTerm → SmtTerm} {D : List Data} {S : List Sig} {qs : List LamCode}
    {m : LitO} {has : SmtTerm × Bool → Bool} {a : AppRead} (h : a ∈ T.appsOf (appReads nm D S qs) m has) :
    a.eqs.get = (if noBinder (a.q.bodyT D S) then
      let b := substSmt (a.q.subst D a.us) (a.q.bodyT D S)
      [(.eq (a.q.call D (a.q.code :: a.us)) b, true), (.eq (a.q.call D (a.q.code :: a.us)) (nm b), true)]
      else []) ∧ a.walk.get = walkOf (substSmt (a.q.subst D a.us)) true (a.q.bodyT D S) := by
  obtain ⟨c, -, h⟩ := List.mem_flatMap.mp h
  replace h := List.mem_of_mem_filter h
  unfold appReads at h
  split at h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, rfl⟩
  · cases h

/-- What evaluating the bodies of the lambdas `as` goes through. -/
theorem appsOf_walks (T : CallIdx) (nm : SmtTerm → SmtTerm) (D : List Data) (S : List Sig) (qs : List LamCode)
    (m : LitO) (K : List (SmtTerm × Bool)) :
    (T.appsOf (appReads nm D S qs) m K.contains).map (·.walk.get) = lamWalks D S (T.lamApps D qs m K) := by
  rw [← appsOf_map T nm D S, lamWalks, List.map_map]
  exact List.map_congr_left fun a h => (appsOf_read h).2

/-- `Paths.lamEqs`, where `rd` gives the applications of a call, `m` has the literals and `has` says what
these are. -/
def lamEqsBy (rd : SmtTerm → List AppRead) (T : CallIdx) (m : LitO) (has : SmtTerm × Bool → Bool) :
    List (SmtTerm × Bool) :=
  (T.appsOf rd m has).flatMap (·.eqs.get)

theorem lamEqsBy_eq (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (J : List (SmtTerm × SmtTerm)) {m : LitO} {K : List (SmtTerm × Bool)} (hm : m.Of K) :
    lamEqsBy (appReads p.norm D S qs) (Paths.idx p D qs J) m K.contains = p.lamEqs D S qs J K := by
  have hf {α β : Type} (f : α → Bool) (g : α → List β) (l : List α) :
      (l.filter f).flatMap g = l.flatMap fun a => if f a then g a else [] := by
    induction l with
    | nil => rfl
    | cons a l ih => cases h : f a <;> simp [h, ih]
  rw [Paths.lamEqs, ← callIdx_lamApps D qs J _ _ hm, ← appsOf_map _ p.norm D S, hf, List.flatMap_map]
  exact List.flatMap_congr fun a h => (appsOf_read h).1

/-- `Paths.lamIn`, with the literals in tables. -/
def lamInM (rd : SmtTerm → List AppRead) (T : CallIdx) (hs : List SmtTerm) : Nat → LitsX → LitsX
  | 0, K => K
  | n + 1, K =>
    let m := litSet (K.pre ++ K.post)
    let L := lamEqsBy rd T K.map (K.has m)
    if L.isEmpty then K else
    let E := L.filter fun e => !K.has m e
    if E.isEmpty then K else
      let bs := K.post ++ E
      lamInM rd T hs n (dedupX K.tab K.tab (by rw [K.ok.2]; exact K.ok.1) K.pre
        (bs ++ K.tab.altEqs K.pre bs hs))

theorem lamInM_eq (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (J : List (SmtTerm × SmtTerm)) (hs : List SmtTerm) : ∀ (n : Nat) (K : LitsX),
      (lamInM (appReads p.norm D S qs) (Paths.idx p D qs J) hs n K).all = p.lamIn D S qs J hs n K.all
  | 0, _ => rfl
  | n + 1, K => by
    have hl := lamEqsBy_eq p D S qs J K.map_of
    have ha : ∀ bs, K.tab.altEqs K.pre bs hs = altEqs (K.pre ++ (K.tab.l ++ bs)) hs := fun bs => by
      rw [K.ok.1]; exact litTab_altEqs _ _ _ _
    unfold lamInM Paths.lamIn
    simp only [K.has_fun, hl]
    split
    · next h => simp [List.isEmpty_iff.mp h]
    · split
      · rfl
      · rw [lamInM_eq p D S qs J hs n, dedupX_all K.ok.1, ha, dedupLits_eq]
        simp only [LitsX.all, List.append_assoc]

/-! ## The calls -/

/-- `lamStep`, where `KK` gives the cases of the guard, each after `knowPre`, `mk` the table of the
calls, and `nc` a call with definitions in place in its arguments. -/
def lamStepM (p : Paths) (mk : List (SmtTerm × SmtTerm) → CallIdx) (nc : SmtTerm → SmtTerm)
    (inst : SmtTerm → Option SmtTerm) (rd : SmtTerm → List AppRead) (hs : List SmtTerm)
    (J : List (SmtTerm × SmtTerm) × CallIdx)
    (g : SmtTerm) (cs : List SmtTerm)
    (X : LitTab2)
    (KK : Thunk (List (List (List (SmtTerm × Bool) × LitO × List (SmtTerm × Bool))))) :
    List (SmtTerm × SmtTerm) × CallIdx :=
  let T := J.2
  let new := cs.filter fun c => !(T.guards.getD c []).contains g
  if new.isEmpty then J
  else
    let KK := KK.get.map fun Ks => Ks.map fun K => Thunk.mk fun _ =>
      let K := lamInM rd T hs J.1.length (knowPost p inst T hs X K)
      let m := K.map
      (K.all, m, (T.appsOf rd m (K.has (litSet (K.pre ++ K.post)))).map (·.walk.get))
    let E := (new.filter fun c => KK.any fun Ks => Ks.all fun X => let (K, m, ls) := X.get
      T.lamBy p.alls m K ls c || T.lamBy p.alls m K ls (nc c) ||
        T.lamBy p.alls m K ls (p.pickCall K c)).flatMap fun c =>
        [(g, c), (g, nc c)]
    if E.isEmpty then J else
      let J' := E ++ J.1
      (J', mk J')

/-- The cases of the guard `g`, each after `knowPre`. -/
def casesPre (p : Paths) (g : SmtTerm) :
    List (List (List (SmtTerm × Bool) × LitO × List (SmtTerm × Bool))) :=
  (p.casesOf g).map fun Ks => Ks.map (knowPre (watchTab (boolDefs p)) p.norm)

theorem lamStepM_eq (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (hs : List SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (g : SmtTerm) (cs : List SmtTerm) :
    lamStepM p (Paths.idx p D qs) p.normCall (eqInstOfCall? p.eqs)
        (appReads p.norm D S qs) hs (J, Paths.idx p D qs J) g cs
        (litTab2 (defEqsOf p p.norm hs)) (Thunk.mk fun _ => casesPre p g) =
      (lamStep p D S qs hs J g cs, Paths.idx p D qs (lamStep p D S qs hs J g cs)) := by
  have hK (K : List (SmtTerm × Bool)) :
      (lamInM (appReads p.norm D S qs) (Paths.idx p D qs J) hs J.length
        (knowPost p (eqInstOfCall? p.eqs) (Paths.idx p D qs J) hs (litTab2 (defEqsOf p p.norm hs))
          (knowPre (watchTab (boolDefs p)) p.norm K))).all =
        p.knowLam D S qs J hs K := by
    rw [lamInM_eq, knowPost_eq p D qs J hs]; rfl
  have hr (K : LitsX) : (Paths.idx p D qs J).lamBy p.alls K.map K.all
      (((Paths.idx p D qs J).appsOf (appReads p.norm D S qs) K.map K.all.contains).map (·.walk.fn ())) =
        p.reachedLam D S qs J K.all := by
    refine Eq.trans (congrArg (CallIdx.lamBy _ _ _ _) (appsOf_walks ..)) ?_
    rw [callIdx_lamApps D qs J _ _ K.map_of, callIdx_lamBy p D S qs J K.map_of]
  unfold lamStepM lamStep
  simp only [LitsX.has_fun, callIdx_guards, Thunk.get, casesPre, List.map_map, Function.comp_def, List.any_map,
    List.all_map, hr]
  simp only [hK]
  split
  · rfl
  · split
    · next h => rw [List.isEmpty_iff.mp h]; rfl
    · rfl

/-- `lamIter`, where the calls `gs` come with the cases of their guards. -/
def lamIterM (p : Paths) (mk : List (SmtTerm × SmtTerm) → CallIdx) (nc : SmtTerm → SmtTerm)
    (inst : SmtTerm → Option SmtTerm) (rd : SmtTerm → List AppRead) (hs : List SmtTerm) (X : LitTab2)
    (gs : List (SmtTerm × List SmtTerm ×
      Thunk (List (List (List (SmtTerm × Bool) × LitO × List (SmtTerm × Bool)))))) :
    Nat → List (SmtTerm × SmtTerm) × CallIdx → List (SmtTerm × SmtTerm)
  | 0, J => J.1
  | n + 1, J =>
    let J' := gs.foldl (fun J g => lamStepM p mk nc inst rd hs J g.1 g.2.1 X g.2.2) J
    if J'.1.length = J.1.length then J.1 else lamIterM p mk nc inst rd hs X gs n J'

theorem lamIterM_eq (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (hs : List SmtTerm)
    (gs : List (SmtTerm × List SmtTerm)) :
    ∀ (n : Nat) (J : List (SmtTerm × SmtTerm)),
      lamIterM p (Paths.idx p D qs) p.normCall (eqInstOfCall? p.eqs)
        (appReads p.norm D S qs) hs (litTab2 (defEqsOf p p.norm hs))
          (gs.map fun g => (g.1, g.2, Thunk.mk fun _ => casesPre p g.1)) n (J, Paths.idx p D qs J) =
        lamIter p D S qs hs gs n J
  | 0, _ => rfl
  | n + 1, J => by
    have h : ∀ (gs : List (SmtTerm × List SmtTerm)) (J : List (SmtTerm × SmtTerm)),
        gs.foldl (fun J g => lamStepM p (Paths.idx p D qs) p.normCall (eqInstOfCall? p.eqs)
        (appReads p.norm D S qs) hs J g.1 g.2
          (litTab2 (defEqsOf p p.norm hs)) (Thunk.mk fun _ => casesPre p g.1)) (J, Paths.idx p D qs J) =
        (gs.foldl (fun J g => lamStep p D S qs hs J g.1 g.2) J,
          Paths.idx p D qs (gs.foldl (fun J g => lamStep p D S qs hs J g.1 g.2) J)) := by
      intro gs
      induction gs with
      | nil => exact fun _ => rfl
      | cons g gs ih => intro J; rw [List.foldl_cons, lamStepM_eq p D S qs hs, ih]; rfl
    unfold lamIterM lamIter
    simp only [List.foldl_map, h, lamIterM_eq p D S qs hs gs n]

/-- The pairs `J`, where equal terms are one object. -/
def shareP (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  let m := memoOf id (J.map Prod.fst ++ J.map Prod.snd)
  J.map fun j => (memoGet id m j.1, memoGet id m j.2)

theorem shareP_eq (J : List (SmtTerm × SmtTerm)) : shareP J = J := by
  simp [shareP, memoGet_eq]

/-- A table of what `f` makes of the terms `ts`, each computed when it is read. -/
def lazyOf {β : Type} (f : SmtTerm → β) (ts : List SmtTerm) : @Std.HashMap SmtTerm (Thunk β) smtBEq _ :=
  memoOf (fun t => Thunk.mk fun _ => f t) ts

/-- `f`, reading its value out of the table where that has it. -/
@[inline] def lazyGet {β : Type} (f : SmtTerm → β) (m : @Std.HashMap SmtTerm (Thunk β) smtBEq _)
    (t : SmtTerm) : β :=
  (memoGet (fun t => Thunk.mk fun _ => f t) m t).get

theorem lazyGet_eq {β : Type} (f : SmtTerm → β) (ts : List SmtTerm) : lazyGet f (lazyOf f ts) = f := by
  funext t
  rw [lazyGet, lazyOf, memoGet_eq]
  rfl

/-- `LamCode.norm`, where `nm` puts definitions in place. -/
def LamCode.normBy (nm : SmtTerm → SmtTerm) (q : LamCode) : LamCode :=
  { q with code := nm q.code, caps := q.caps.map fun z => (z.1, z.2.1, nm z.2.2) }

/-- `appliedValues`, where `nm` puts definitions in place. -/
def appliedValuesBy (nm : SmtTerm → SmtTerm) (D : List Data) (qs : List LamCode) (cs : List SmtTerm) :
    List SmtTerm :=
  let hs := qs.map (·.head D)
  ((cs.filter fun c => let h := smtHead c; hs.any fun q => decide (h = q)).flatMap fun c =>
    match smtArgs c with
    | u :: _ => let v := nm u; u :: v :: appTerms v
    | [] => []).eraseDups

theorem appliedValuesBy_eq (p : Paths) (D : List Data) (qs : List LamCode) (cs : List SmtTerm) :
    appliedValuesBy p.norm D qs cs = appliedValues p D qs cs := by
  simp only [appliedValuesBy, appliedValues, List.any_map, Function.comp_def]
  rfl

/-- `lamCalls`, which reads the definitions and the bodies of the calls once, and collects what the cases of
a guard make known whatever the calls once. -/
def lamCallsOnce (r : TermSteps) (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  if qs.isEmpty || !dataCheck D then J
  else
    let gs := ofHeads (callHeads p D S qs J) (byGuard (callCands r))
    let σ := p.binds
    let σT := constTab σ
    let nm0 := fun t => flatT (normTT σ σT 8 t)
    let hs := appliedValuesBy nm0 D qs
      ((r.facts.map __eo_to_smt).flatMap appTerms ++ p.defs.flatMap fun d => appTerms d.2)
    let gs := gs.map fun g => (g.1, g.2, p.casesOf g.1)
    let tab := tabOf nm0 (p.K0.map Prod.fst ++ p.defs.map Prod.fst ++
      gs.flatMap fun g => (g.2.2.flatMap fun Ks => Ks.flatMap fun K => K.map Prod.fst) ++ g.2.1.flatMap smtArgs)
    let nm := byTab nm0 tab
    let W := watchTab (boolDefs p)
    let X := litTab2 (defEqsOf p nm hs)
    let J := shareP (J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map nm)))
    let es := eqBodies p.eqs
    let bs := baseWalks p
    let nc := fun c => spine (smtHead c) ((smtArgs c).map nm)
    let cs := gs.flatMap (·.2.1)
    let ncs := lazyOf nc cs
    let all := J.map Prod.snd ++ (cs ++ cs.map (lazyGet nc ncs))
    let ws := lazyOf (bodyWalk es) all
    let qs := ((qs.filter (lamCodeB D S)).map (LamCode.normBy nm)).filter (lamCodeB D S)
    let rd := appReads nm D S qs
    let hd := qs.map (·.head D)
    let rds := lazyOf rd (all.filter fun c => let h := smtHead c; hd.any fun q => decide (h = q))
    let inst := eqInstOfCall? p.eqs
    let ins := lazyOf inst hs
    let mk := fun J => callIdx D qs bs (lazyGet (bodyWalk es) ws) J
    lamIterM p mk (lazyGet nc ncs) (lazyGet inst ins) (lazyGet rd rds) hs X
      (gs.map fun g => (g.1, g.2.1, Thunk.mk fun _ => g.2.2.map fun Ks => Ks.map (knowPre W nm)))
      gs.length (J, mk J)

@[csimp] theorem lamCalls_eq_once : @lamCalls = @lamCallsOnce := by
  funext r p D S qs J
  have hn : (fun t => flatT (normT p.binds 8 t)) = p.norm := rfl
  have hq : LamCode.normBy p.norm = LamCode.norm p := rfl
  unfold lamCalls lamCallsOnce
  simp only [normTT_eq, hn, byTab_tabOf, appliedValuesBy_eq, hq, lazyGet_eq, shareP_eq, List.map_map, List.length_map,
    Function.comp_def]
  split
  · rfl
  · exact (lamIterM_eq p D S _ _ _ _ _).symm

end Inox.Rules
