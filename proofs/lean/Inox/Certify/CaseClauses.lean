/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.DefClauses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# What clauses say of the terms of each branch

The solver states of a call whose function has several branches what holds of the value of each: that the
call of a function that builds a value of a quotient in each branch is equal to another value where the
representations of both are equivalent. The clauses that hold of the quotients are about the values that
the branches build. `caseClauses` gives those of the terms of the steps which are among the clauses in
each of the branches, where the calls stand for the bodies of their functions (`resolve`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- What an equation of `C` whose hypotheses are among `H` says that the term `t` is equal to, where `t` is
not a regular language: these are equal where they have the same words. -/
def defOf (C H : List SmtTerm) (t : SmtTerm) : Option SmtTerm :=
  if decide (__smtx_typeof t = .None) || decide (__smtx_typeof t = .RegLan) then none else C.findSome? fun x =>
    if (match conclOf x with | .eq a _ => decide (a = t) | _ => false) then match leafOf H x with
      | some (.eq a b) => if decide (a = t) then some b else none
      | _ => none
    else none

/-- The term `t` with the terms that the equations `C` say that its calls are equal to in their place, and
the branches that the conditions `H` choose, for `n` levels. -/
def resolve (C H : List SmtTerm) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, .ite c a b =>
    if heldBy H c then resolve C H n a else if heldBy H (.not c) then resolve C H n b else .ite c a b
  | n + 1, t => match defOf C H t with
    | some u => resolve C H n u
    | none => match t with
      | .eq a b => .eq (resolve C H n a) (resolve C H n b)
      | .Apply (.DtSel s d i j) x => .Apply (.DtSel s d i j) (resolve C H n x)
      | .Apply (.Apply (.UConst s T) y) x =>
        .Apply (.Apply (.UConst s T) (resolve C H n y)) (resolve C H n x)
      | .Apply (.UConst s T) x => .Apply (.UConst s T) (resolve C H n x)
      | t => t

/-- The condition of the first branch that `resolve` leaves in a term. -/
def condOf : SmtTerm → Option SmtTerm
  | .ite c _ _ => some c
  | .eq a b => condOf a <|> condOf b
  | .Apply f x => condOf f <|> condOf x
  | _ => none

/-- Whether the clause `g` is one of `Q`, or the conclusion of one under `H`, in each of the cases of its branches, for at most `n` conditions
one under the other, where the conditions `H` hold. -/
def casesB (Q C : List SmtTerm) (g : SmtTerm) : Nat → List SmtTerm → Bool
  | 0, _ => false
  | n + 1, H =>
    let g' := resolve C H 16 g
    Q.contains g' || (Q.any fun x => decide (conclOf x = g') && decide (leafOf H x = some g')) || match condOf g' with
      | some c => decide (__smtx_typeof c = .Bool) && casesB Q C g n (c :: H) && casesB Q C g n (.not c :: H)
      | none => false

/-- The equations of a term of `as` with one of `es` that a clause of `Q` may say in each case, where `form`
gives the terms as the first case has them: the two sides of the conclusion of one, or terms that have
branches. -/
def pairsOf (form : SmtTerm → SmtTerm) (Q as es : List SmtTerm) : List SmtTerm :=
  let ends := Q.filterMap fun x => match conclOf x with
    | .eq a b => some (a, b)
    | _ => none
  let read := fun (side : SmtTerm × SmtTerm → SmtTerm) (ts : List SmtTerm) => ts.filterMap fun t =>
    let u := form t
    let open_ := (condOf u).isSome
    if open_ || ends.any fun p => decide (side p = u) then some (t, u, open_) else none
  let es := read Prod.snd es
  (read Prod.fst as).flatMap fun (a, u, oa) => es.filterMap fun (e, v, oe) =>
    if oa || oe || ends.any fun p => decide (p.2 = v) && decide (p.1 = u) then some (.eq a e) else none

/-- The clauses of the terms `T` which the clauses `Q` of quotients say in each case (`casesB`), by the
equations `C`: the equalities of two terms with the equivalences of two others, and those of the classes of
terms with these. The terms are read in their normal forms by `norm`. -/
def caseClauses (norm : SmtTerm → SmtTerm) (T U Q C : List SmtTerm) : List SmtTerm :=
  let eqvs := (Q.filterMap fun
    | .eq (.eq _ _) (.Apply (.Apply f _) _) => some f
    | _ => none).eraseDups
  let clss := (Q.filterMap fun
    | .eq (.Apply h (.Apply h' _)) (.Apply h'' _) => if h = h' ∧ h' = h'' then some h else none
    | _ => none).eraseDups
  let lhs : SmtTerm → SmtTerm := fun
    | .imp _ (.eq a _) => a
    | .eq a _ => a
    | t => t
  let C := C.filter fun c => !eqvs.contains (smtHead (lhs c))
  let es := T.filter fun
    | .Apply (.Apply f _) _ => eqvs.contains f
    | _ => false
  let as := T.filter fun
    | .eq _ _ => true
    | _ => false
  let gs : List SmtTerm := pairsOf (fun t => resolve C U 15 (norm t)) Q as es ++ T.filterMap fun
    | .Apply h t => if clss.contains h then some (SmtTerm.eq (.Apply h t) t) else none
    | _ => none
  gs.filter fun g => !Q.contains g && casesB Q C (norm g) 6 U

/-! ## The clauses hold -/

theorem eq_of_eval_eq {u v : SmtValue} (h : __smtx_model_eval_eq u v = .Boolean true)
    (hu : __smtx_typeof_value u ≠ .RegLan) : u = v := by
  cases u <;> cases v <;> simp_all [__smtx_model_eval_eq, native_veq, __smtx_typeof_value]

theorem defOf_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {C H : List SmtTerm}
    (hC : ∀ u ∈ C, __smtx_model_eval M u = .Boolean true)
    (hH : ∀ u ∈ H, __smtx_model_eval M u = .Boolean true) {t u : SmtTerm} (h : defOf C H t = some u) :
    __smtx_model_eval M u = __smtx_model_eval M t := by
  unfold defOf at h
  split at h
  · cases h
  next ht =>
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at ht
  obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
  replace h := (Option.ite_none_right_eq_some.mp h).2
  split at h
  · next a b hl =>
    split at h
    · next hd =>
      cases h
      obtain rfl := of_decide_eq_true hd
      refine (eq_of_eval_eq (leafOf_true hH hl (hC x hx)) ?_).symm
      rw [(hty.1 M a hw ht.1).1]
      exact ht.2
    · cases h
  · cases h

/-- The term that `resolve` gives has the value of the term. -/
theorem eval_resolve (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {C H : List SmtTerm}
    (hC : ∀ u ∈ C, __smtx_model_eval M u = .Boolean true)
    (hH : ∀ u ∈ H, __smtx_model_eval M u = .Boolean true) (n : Nat) (t : SmtTerm) :
    __smtx_model_eval M (resolve C H n t) = __smtx_model_eval M t := by
  fun_induction resolve C H n t with
  | case1 => rfl
  | case2 n c a b h ih =>
    rw [ih]
    simp only [__smtx_model_eval, heldBy_true hH h, __smtx_model_eval_ite]
  | case3 n c a b _ h ih =>
    have h := heldBy_true hH h
    have hc : __smtx_model_eval M c = .Boolean false := by
      simp only [__smtx_model_eval] at h
      generalize __smtx_model_eval M c = v at h
      cases v <;> simp_all [__smtx_model_eval_not, native_not]
    rw [ih]
    simp only [__smtx_model_eval, hc, __smtx_model_eval_ite]
  | case4 => rfl
  | case5 n t _ u h ih => exact ih.trans (defOf_true hty hw hC hH h)
  | case6 n a b _ _ ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case7 n s d i j x _ _ ih => simp only [__smtx_model_eval, ih]
  | case8 n s T y x _ _ ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case9 n s T x _ _ ih => simp only [__smtx_model_eval, ih]
  | case10 => rfl

/-- A clause that `casesB` accepts holds. -/
theorem casesB_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {Q C : List SmtTerm}
    (hQ : ∀ u ∈ Q, __smtx_model_eval M u = .Boolean true)
    (hC : ∀ u ∈ C, __smtx_model_eval M u = .Boolean true) {g : SmtTerm} :
    ∀ (n : Nat) (H : List SmtTerm), (∀ u ∈ H, __smtx_model_eval M u = .Boolean true) →
      casesB Q C g n H = true → __smtx_model_eval M g = .Boolean true
  | 0, _, _, h => by cases h
  | n + 1, H, hH, h => by
    simp only [casesB, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, decide_eq_true_eq,
      Bool.and_eq_true] at h
    rcases h with (h | ⟨x, hx, -, h⟩) | h
    · rw [← eval_resolve hty hw hC hH 16 g]
      exact hQ _ h
    · rw [← eval_resolve hty hw hC hH 16 g]
      exact leafOf_true hH h (hQ x hx)
    split at h
    swap
    · cases h
    next c _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨b, hb⟩ := eval_bool hty hw h.1.1
    cases b
    · refine casesB_true hty hw hQ hC n _ (fun u hu => ?_) h.2
      rcases List.mem_cons.mp hu with rfl | hu
      · simp only [__smtx_model_eval, hb]; rfl
      · exact hH u hu
    · refine casesB_true hty hw hQ hC n _ (fun u hu => ?_) h.1.2
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hb
      · exact hH u hu

/-- **The clauses of `caseClauses` hold** where those of `Q`, the equations `C` and the terms `U` do. -/
theorem caseClauses_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {norm : SmtTerm → SmtTerm}
    (hn : ∀ t, __smtx_model_eval M (norm t) = __smtx_model_eval M t) {T U Q C : List SmtTerm}
    (hU : ∀ u ∈ U, __smtx_model_eval M u = .Boolean true)
    (hQ : ∀ u ∈ Q, __smtx_model_eval M u = .Boolean true)
    (hC : ∀ u ∈ C, __smtx_model_eval M u = .Boolean true) :
    ∀ c ∈ caseClauses norm T U Q C, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold caseClauses at hc
  dsimp only at hc
  have h := (List.mem_filter.mp hc).2
  simp only [Bool.and_eq_true] at h
  rw [← hn]
  exact casesB_true hty hw hQ (fun u hu => hC u (List.mem_of_mem_filter hu)) 6 U hU h.2

/-! ## The clauses, read from tables -/

/-- What `caseClauses` reads before it looks for cases: the equations that aren't of equivalences, the
applications of these, the equalities, and the equalities of the classes. -/
def caseTerms (T Q C : List SmtTerm) : List SmtTerm × List SmtTerm × List SmtTerm × List SmtTerm :=
  let eqvs := (Q.filterMap fun
    | .eq (.eq _ _) (.Apply (.Apply f _) _) => some f
    | _ => none).eraseDups
  let clss := (Q.filterMap fun
    | .eq (.Apply h (.Apply h' _)) (.Apply h'' _) => if h = h' ∧ h' = h'' then some h else none
    | _ => none).eraseDups
  let lhs : SmtTerm → SmtTerm := fun
    | .imp _ (.eq a _) => a
    | .eq a _ => a
    | t => t
  (C.filter fun c => !eqvs.contains (smtHead (lhs c)),
    T.filter fun
      | .Apply (.Apply f _) _ => eqvs.contains f
      | _ => false,
    T.filter fun
      | .eq _ _ => true
      | _ => false,
    T.filterMap fun
      | .Apply h t => if clss.contains h then some (SmtTerm.eq (.Apply h t) t) else none
      | _ => none)

theorem caseClauses_terms (norm : SmtTerm → SmtTerm) (T U Q C : List SmtTerm) :
    caseClauses norm T U Q C =
      let (C, es, as, cs) := caseTerms T Q C
      (pairsOf (fun t => resolve C U 15 (norm t)) Q as es ++ cs).filter fun g =>
        !Q.contains g && casesB Q C (norm g) 6 U := rfl

section Tables

attribute [local instance 2000] smtBEq
local instance (priority := 2000) : LawfulBEq SmtTerm := smtBEq_lawful

/-- The elements of `xs` by their keys, each list in the order of `xs`. -/
def groupBy {β : Type} (key : β → Option SmtTerm) (xs : List β) : Std.HashMap SmtTerm (List β) :=
  xs.foldr (fun x m => match key x with
    | some k => m.insert k (x :: m.getD k [])
    | none => m) ∅

theorem groupBy_getD {β : Type} (key : β → Option SmtTerm) (xs : List β) (k : SmtTerm) :
    (groupBy key xs).getD k [] = xs.filter fun x => decide (key x = some k) := by
  induction xs with
  | nil => simp [groupBy]
  | cons x xs ih =>
    rw [List.filter_cons, ← ih]
    simp only [groupBy, List.foldr_cons]
    cases hk : key x with
    | none => simp
    | some k' =>
      simp only [Std.HashMap.getD_insert, Option.some.injEq, decide_eq_true_eq]
      by_cases h : k' = k
      · subst h; simp
      · simp [h]

/-- `heldBy`, where `mem` says which terms are among the conditions. -/
def heldW (mem : SmtTerm → Bool) (h : SmtTerm) : Bool :=
  mem h || (match h with
    | .eq a b => a == b
    | _ => false) || match Inox.TypedTerms.groundVal h with | some (.Boolean true) => true | _ => false

theorem heldW_eq {mem : SmtTerm → Bool} {U : List SmtTerm} (hm : ∀ x, mem x = decide (x ∈ U)) (h : SmtTerm) :
    heldW mem h = heldBy U h := by
  have hc : @List.contains _ instBEqOfDecidableEq U h = decide (h ∈ U) := by simp
  simp only [heldW, heldBy, hc, hm]
  rw [Bool.or_comm, Bool.or_assoc]
  congr 2
  split <;> exact Bool.eq_iff_iff.mpr (by simp)

/-- `leafOf`, where `mem` says which terms are among the conditions. -/
def leafW (mem : SmtTerm → Bool) : SmtTerm → Option SmtTerm
  | .imp h c => if heldW mem h then leafW mem c else none
  | t => some t

theorem leafW_eq {mem : SmtTerm → Bool} {U : List SmtTerm} (hm : ∀ x, mem x = decide (x ∈ U)) (t : SmtTerm) :
    leafW mem t = leafOf U t := by
  fun_induction leafOf U t <;> simp_all [leafW, heldW_eq hm]

/-- The term that a clause defines: the left side of its conclusion. -/
def defKey (x : SmtTerm) : Option SmtTerm :=
  match conclOf x with
  | .eq a _ => some a
  | _ => none

/-- `defOf`, where `defs` gives the equations of each term. -/
def defW (defs : SmtTerm → List SmtTerm) (mem : SmtTerm → Bool) (t : SmtTerm) : Option SmtTerm :=
  match (defs t).findSome? fun x => match leafW mem x with
    | some (.eq a b) => if a == t then some b else none
    | _ => none with
  | none => none
  | some b => if decide (__smtx_typeof t = .None) || decide (__smtx_typeof t = .RegLan) then none else some b

theorem findSome?_ite {α β : Type} (p : α → Bool) (f : α → Option β) (xs : List α) :
    (xs.findSome? fun x => if p x then f x else none) = (xs.filter p).findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findSome?_cons, List.filter_cons]
    cases p x <;> simp [ih, List.findSome?_cons]

theorem defW_eq (C : List SmtTerm) {mem : SmtTerm → Bool} {H : List SmtTerm} (hm : ∀ x, mem x = decide (x ∈ H))
    (t : SmtTerm) : defW ((groupBy defKey C).getD · []) mem t = defOf C H t := by
  have hp : (fun x : SmtTerm => match conclOf x with | .eq a _ => decide (a = t) | _ => false) =
      fun x => decide (defKey x = some t) := by
    funext x
    rw [defKey.eq_def]
    generalize conclOf x = y
    cases y <;> simp
  have h := findSome?_ite (fun x : SmtTerm => match conclOf x with | .eq a _ => decide (a = t) | _ => false)
    (fun x => match leafOf H x with
      | some (.eq a b) => if decide (a = t) then some b else none
      | _ => none) C
  unfold defOf
  refine Eq.trans ?_ (congrArg _ h.symm)
  rw [hp]
  have hm' : ∀ (c : Bool) (o : Option SmtTerm), (match o with | none => none | some b => if c then none else some b) =
      if c then none else o := by
    intro c o
    cases o <;> simp
  simp only [defW, groupBy_getD, leafW_eq hm, beq_iff_eq, decide_eq_true_eq]
  exact hm' _ _

/-- `resolve`, where `defs` gives the equations of each term and `mem` says which terms are among the
conditions. -/
def resolveW (defs : SmtTerm → List SmtTerm) (mem : SmtTerm → Bool) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, .ite c a b =>
    if heldW mem c then resolveW defs mem n a else if heldW mem (.not c) then resolveW defs mem n b else .ite c a b
  | n + 1, t => match defW defs mem t with
    | some u => resolveW defs mem n u
    | none => match t with
      | .eq a b => .eq (resolveW defs mem n a) (resolveW defs mem n b)
      | .Apply (.DtSel s d i j) x => .Apply (.DtSel s d i j) (resolveW defs mem n x)
      | .Apply (.Apply (.UConst s T) y) x =>
        .Apply (.Apply (.UConst s T) (resolveW defs mem n y)) (resolveW defs mem n x)
      | .Apply (.UConst s T) x => .Apply (.UConst s T) (resolveW defs mem n x)
      | t => t

theorem resolveW_eq (C : List SmtTerm) {mem : SmtTerm → Bool} {H : List SmtTerm}
    (hm : ∀ x, mem x = decide (x ∈ H)) (n : Nat) (t : SmtTerm) :
    resolveW ((groupBy defKey C).getD · []) mem n t = resolve C H n t := by
  fun_induction resolve C H n t with
  | case5 n t ht u hu ih =>
    unfold resolveW
    split
    · next h => cases h
    · next h => exact absurd rfl (ht _ _ _)
    · next n' _ h _ => cases h; simp only [defW_eq C hm, hu, ih]
  | _ => simp_all [resolveW, heldW_eq hm, defW_eq C hm]

/-- `casesB`, where `inQ` says which clauses there are, `concl` gives those of each conclusion, `defs` the
equations of each term, and `mem` says which terms are among the conditions. -/
def casesW (inQ : SmtTerm → Bool) (concl defs : SmtTerm → List SmtTerm) (g : SmtTerm) :
    Nat → (SmtTerm → Bool) → Bool
  | 0, _ => false
  | n + 1, mem =>
    let g' := resolveW defs mem 16 g
    inQ g' || ((concl g').any fun x => leafW mem x == some g') || match condOf g' with
      | some c => decide (__smtx_typeof c = .Bool) &&
          casesW inQ concl defs g n (fun x => x == c || mem x) &&
          casesW inQ concl defs g n (fun x => x == .not c || mem x)
      | none => false

theorem casesW_eq {inQ : SmtTerm → Bool} {Q : List SmtTerm} (hQ : ∀ x, inQ x = decide (x ∈ Q))
    (C : List SmtTerm) (g : SmtTerm) : ∀ (n : Nat) {mem : SmtTerm → Bool} {H : List SmtTerm},
      (∀ x, mem x = decide (x ∈ H)) →
        casesW inQ ((groupBy (some <| conclOf ·) Q).getD · []) ((groupBy defKey C).getD · []) g n mem =
          casesB Q C g n H
  | 0, _, _, _ => rfl
  | n + 1, mem, H, hm => by
    have hc : ∀ x, @List.contains _ instBEqOfDecidableEq Q x = decide (x ∈ Q) := fun x => by simp
    have hb : ∀ a b : Option SmtTerm, (a == b) = decide (a = b) := fun a b =>
      Bool.eq_iff_iff.mpr (by simp)
    have h1 : ∀ c, casesW inQ ((groupBy (some <| conclOf ·) Q).getD · []) ((groupBy defKey C).getD · []) g n
        (fun x => x == c || mem x) = casesB Q C g n (c :: H) := fun c =>
      casesW_eq hQ C g n fun x => by rw [hm]; exact Bool.eq_iff_iff.mpr (by simp)
    simp only [casesW, casesB, resolveW_eq C hm, h1]
    simp only [groupBy_getD, leafW_eq hm, hc, hQ, hb,
      List.any_filter, Option.some.injEq]

/-- `pairsOf`, looking the sides of the conclusions up in tables. -/
def pairsOfTab (form : SmtTerm → SmtTerm) (Q as es : List SmtTerm) : List SmtTerm :=
  let ends := Q.filterMap fun x => match conclOf x with
    | .eq a b => some (a, b)
    | _ => none
  let read := fun (S : Std.HashSet SmtTerm) (ts : List SmtTerm) => ts.filterMap fun t =>
    let u := form t
    let open_ := (condOf u).isSome
    if open_ || S.contains u then some (t, u, open_) else none
  let es := read (.ofList (ends.map Prod.snd)) es
  let by1 := groupBy (fun p => some p.1) ends
  (read (.ofList (ends.map Prod.fst)) as).flatMap fun (a, u, oa) =>
    let vs := if oa then [] else by1.getD u []
    es.filterMap fun (e, v, oe) =>
      if oa || oe || vs.any fun p => p.2 == v then some (.eq a e) else none

theorem pairsOf_eq_tab : @pairsOf = @pairsOfTab := by
  funext form Q as es
  have hS : ∀ (side : SmtTerm × SmtTerm → SmtTerm) (ends : List (SmtTerm × SmtTerm)) (u : SmtTerm),
      (Std.HashSet.ofList (ends.map side)).contains u = ends.any fun p => decide (side p = u) := by
    intro side ends u
    rw [Std.HashSet.contains_ofList, Bool.eq_iff_iff]
    simp
  simp only [pairsOf, pairsOfTab, hS]
  congr 1
  funext ⟨a, u, oa⟩
  congr 1
  funext ⟨e, v, oe⟩
  cases oa
  · simp only [Bool.false_or, Bool.false_eq_true, ite_false, groupBy_getD, List.any_filter, Option.some.injEq]
    congr 3
    congr 1
    funext p
    rw [Bool.and_comm]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp)
  · simp

/-- `caseClauses`, looking the clauses up in tables. -/
def caseClausesTab (norm : SmtTerm → SmtTerm) (T U Q C : List SmtTerm) : List SmtTerm :=
  let (C, es, as, cs) := caseTerms T Q C
  let Cs := groupBy defKey C
  let Us := Std.HashSet.ofList U
  let Qs := Std.HashSet.ofList Q
  let Qc := groupBy (some <| conclOf ·) Q
  (pairsOfTab (fun t => resolveW (Cs.getD · []) Us.contains 15 (norm t)) Q as es ++ cs).filter fun g =>
    !Qs.contains g && casesW Qs.contains (Qc.getD · []) (Cs.getD · []) (norm g) 6 Us.contains

@[csimp] theorem caseClauses_eq_tab : @caseClauses = @caseClausesTab := by
  funext norm T U Q C
  have hS : ∀ (Q : List SmtTerm) (x), (Std.HashSet.ofList Q).contains x = decide (x ∈ Q) := fun Q x => by
    rw [Std.HashSet.contains_ofList, Bool.eq_iff_iff]
    simp
  have hc : ∀ x, @List.contains _ instBEqOfDecidableEq Q x = decide (x ∈ Q) := fun x => by simp
  rw [caseClauses_terms]
  simp only [caseClausesTab, casesW_eq (hS Q) _ _ _ (hS U), resolveW_eq _ (hS U), ← pairsOf_eq_tab, hc, hS]

end Tables

end Inox.Certify
