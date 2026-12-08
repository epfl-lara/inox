/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Instances
import Inox.Refute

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

/-- `verifyD` accepts `φ` from the literals `Kb`, whose table is `mb`, and those of the nodes of
`T` that have a value in `V` and none in the cache `rc`. -/
def leafD (eqs : List Equation) (rc : Refute.RCache) (Kb : List (SmtTerm × Bool)) (mb : LitMap)
    (φ : SmtTerm) (T : Refute.Nodes) (V : Refute.Vals) : Bool :=
  verifyD eqs (Refute.litsFrom T rc.s.V V) Kb (insertLits (Refute.litsFrom T rc.s.V V) mb) φ

/-- `φ` is true where the clauses and the literals of the cache `rc` hold, in the models of the
defining equations `eqs`: assuming it false gives a node of the table both values, under each
value of the atoms that a search splits on, or it gives the nodes values from which `verifyD`
accepts `φ`. `Kb` are the literals of the nodes that have a value in `rc`, and `mb` their table. -/
def refutedBy (eqs : List Equation) (rc : Refute.RCache) (Kb : List (SmtTerm × Bool))
    (mb : LitMap) (φ : SmtTerm) : Bool :=
  rc.entails (leafD eqs rc Kb mb φ) φ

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
      verifyD_sound hty hM hwf φ (insertLits_litMap _ _) (Refute.litsFrom_sound hV _)
        (Refute.litsFrom_sound (hrc hok).2.1.1 _) hl) h
  · exact (clash_false hty hM hwf (Refute.atomLits_sound (hrc h.1).2.1.1) h.2).elim

end Inox
