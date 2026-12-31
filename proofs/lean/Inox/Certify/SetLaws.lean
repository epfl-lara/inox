/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.MemberLaws
public import Inox.RuleSteps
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
# The laws of sets

`setLaws ts` are formulas about the sets of the terms `ts` that hold in every model (`setLaws_hold`),
whatever the sort of the elements:

- a member of a set that is built is one of its parts, as `memT` says;
- equal elements have the same membership in a set (`set_member` congruence);
- equal sets have the same members, for the elements that the terms name;
- two sets are equal where they agree on the element `map_diff a b`, at which they differ if they do;
- a set is a subset of another when the intersection of the two is the first.

What follows from the algebra of sets then follows from these formulas by propositional reasoning and
equality.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Joined

def dedupByAux {α : Type} (eq : α → α → Bool) : List α → List α → List α
  | [], acc => acc.reverse
  | x :: xs, acc => dedupByAux eq xs (if acc.any (eq x) then acc else x :: acc)

theorem mem_dedupByAux {α : Type} (eq : α → α → Bool) :
    ∀ {xs acc : List α} {x : α}, x ∈ dedupByAux eq xs acc → x ∈ xs ∨ x ∈ acc
  | [], acc, _, h => .inr (List.mem_reverse.mp h)
  | y :: ys, acc, x, h => by
    simp only [dedupByAux] at h
    split at h
    · rcases mem_dedupByAux eq h with h | h
      · exact .inl (.tail _ h)
      · exact .inr h
    · rcases mem_dedupByAux eq h with h | h
      · exact .inl (.tail _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl (.head _)
        · exact .inr h

/-- Remove duplicate entries under `eq`, preserving first occurrence order. -/
def dedupBy {α : Type} (eq : α → α → Bool) (xs : List α) : List α := dedupByAux eq xs []

theorem mem_of_mem_dedupBy {α : Type} {eq : α → α → Bool} {xs : List α} {x : α}
    (h : x ∈ dedupBy eq xs) : x ∈ xs :=
  (mem_dedupByAux eq h).resolve_right List.not_mem_nil

/-- The sort of the elements of a set `a`, if it is a valid sort. -/
def setElemSort (a : SmtTerm) : Option SmtType :=
  match __smtx_typeof a with
  | .Set T => if T ≠ .None ∧ T ≠ .RegLan then some T else none
  | _ => none

/-- The sort of the elements of the sets `a` and `b`, if they are sets of the same sort. -/
def setSort (a b : SmtTerm) : Option SmtType :=
  match __smtx_typeof a with
  | .Set T => if __smtx_typeof b = .Set T ∧ T ≠ .None ∧ T ≠ .RegLan then some T else none
  | _ => none

/-- The sets that an atom of `ts` compares, with the sort of their elements: `a` is a subset of `b` when
the intersection of both is `a`. -/
def setPairs (ts : List SmtTerm) : List (SmtTerm × SmtTerm × SmtType) :=
  dedupBy (fun p q => p.1 == q.1 && p.2.1 == q.2.1 && native_Teq p.2.2 q.2.2) <| ts.flatMap fun
    | .eq a b => (setSort a b).toList.map fun T => (a, b, T)
    | .set_subset a b => (setSort (.set_inter a b) a).toList.map fun T => (.set_inter a b, a, T)
    | _ => []

/-- The elements that the terms `ts` name, including map keys and values and `map_diff` witnesses. -/
def setElems (ts : List SmtTerm) : List SmtTerm :=
  (ts.flatMap fun
    | .set_singleton x | .set_member x _ | .select _ x => [x]
    | .store _ x v => [x, v]
    | t@(.map_diff _ _) => [t]
    | _ => []).eraseDups

/-- Non-reflexive equalities occurring in `ts`, deduplicated. -/
def termEqs (ts : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  dedupBy (fun p q => p.1 == q.1 && p.2 == q.2) <| ts.filterMap fun
    | .eq u v => if u != v then some (u, v) else none
    | _ => none

/-- The laws of the sets of the terms `ts`, for the elements that these name. -/
def setLawsAt (ts : List SmtTerm) : List SmtTerm :=
  let ps := setPairs ts
  let xs := (setElems ts ++ ps.map fun p => SmtTerm.map_diff p.1 p.2.1).eraseDups
  let eqs := termEqs ts
  ts.filterMap (fun
    | .set_subset a b => some (.eq (.set_subset a b) (.eq (.set_inter a b) a))
    | .set_member x A => (setElemSort A).bind fun T =>
        if __smtx_typeof x = T then some (.eq (.set_member x A) (memT x A)) else none
    | _ => none) ++
  (ts.flatMap fun
    | .set_member x A => (setElemSort A).toList.flatMap fun T =>
        if __smtx_typeof x = T then
          eqs.flatMap fun (u, v) =>
            (if u == x && decide (__smtx_typeof v = T) then
              [.imp (.eq u v) (.eq (.set_member u A) (.set_member v A))] else []) ++
            (if v == x && decide (__smtx_typeof u = T) then
              [.imp (.eq u v) (.eq (.set_member u A) (.set_member v A))] else [])
        else []
    | _ => []) ++
  ps.flatMap fun (a, b, T) =>
    let d := SmtTerm.map_diff a b
    (if __smtx_typeof d = T then [.imp (.eq (memT d a) (memT d b)) (.eq a b)] else []) ++
      (xs.filter fun x => decide (__smtx_typeof x = T)).map fun x =>
        .imp (.eq a b) (.eq (memT x a) (memT x b))

/-- The terms `ts` with those of their laws, `n` times: elements that are sets are compared too. -/
def withLaws : Nat → List SmtTerm → List SmtTerm
  | 0, ts => ts
  | n + 1, ts => withLaws n (ts ++ (setLawsAt ts).flatMap subterms).eraseDups

/-- The laws of the sets of the terms `ts`, and of the sets that these laws compare. -/
def setLaws (ts : List SmtTerm) : List SmtTerm := setLawsAt (withLaws 2 ts)

theorem setElemSort_spec {a : SmtTerm} {T : SmtType} (h : setElemSort a = some T) :
    __smtx_typeof a = .Set T ∧ T ≠ .None ∧ T ≠ .RegLan := by
  unfold setElemSort at h
  split at h
  · next ha =>
    split at h
    · next hNR => cases h; exact ⟨ha, hNR⟩
    · cases h
  · cases h

theorem setSort_spec {a b : SmtTerm} {T : SmtType} (h : setSort a b = some T) :
    __smtx_typeof a = .Set T ∧ __smtx_typeof b = .Set T ∧ T ≠ .None ∧ T ≠ .RegLan := by
  unfold setSort at h
  split at h
  · next ha =>
    split at h
    · next hb => cases h; exact ⟨ha, hb⟩
    · cases h
  · cases h

theorem setPairs_spec {ts : List SmtTerm} {a b : SmtTerm} {T : SmtType} (h : (a, b, T) ∈ setPairs ts) :
    __smtx_typeof a = .Set T ∧ __smtx_typeof b = .Set T ∧ T ≠ .None ∧ T ≠ .RegLan := by
  obtain ⟨t, -, h⟩ := List.mem_flatMap.mp (mem_of_mem_dedupBy h)
  split at h
  · obtain ⟨U, hU, e⟩ := List.mem_map.mp h
    cases e
    exact setSort_spec (Option.mem_toList.mp hU)
  · obtain ⟨U, hU, e⟩ := List.mem_map.mp h
    cases e
    exact setSort_spec (Option.mem_toList.mp hU)
  · cases h

section
variable (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)

theorem eval_eqT (x y : SmtTerm) :
    ∃ c, __smtx_model_eval M (.eq x y) = .Boolean c := by
  simp only [__smtx_model_eval]
  unfold __smtx_model_eval_eq; split <;> exact ⟨_, rfl⟩

/-- An implication holds where its conclusion does if its premise does. -/
theorem imp_holds {x y : SmtTerm} {b c : Bool} (hx : __smtx_model_eval M x = .Boolean b)
    (hy : __smtx_model_eval M y = .Boolean c) (h : b = true → c = true) :
    __smtx_model_eval M (.imp x y) = .Boolean true := by
  simp only [__smtx_model_eval, hx, hy]
  cases b
  · cases c <;> rfl
  · rw [h rfl]; rfl

/-- Where two terms have the same Boolean, they are equal. -/
theorem eq_bool {x y : SmtTerm} {b c : Bool} (hx : __smtx_model_eval M x = .Boolean b)
    (hy : __smtx_model_eval M y = .Boolean c) :
    __smtx_model_eval M (.eq x y) = .Boolean (decide (b = c)) := by
  simp only [__smtx_model_eval, hx, hy]
  cases b <;> cases c <;> rfl

include hty hw

/-- The members of two sets of a sort, at the value of an element of that sort. -/
theorem memT_vals {a x : SmtTerm} {T : SmtType} (ha : __smtx_typeof a = .Set T) (hT : T ≠ .None)
    (hR : T ≠ .RegLan) (hx : __smtx_typeof x = T) {m : SmtMap} (hm : __smtx_model_eval M a = .Set m) :
    __smtx_model_eval M (memT x a) = __smtx_map_lookup m (__smtx_model_eval M x) := by
  rw [eval_memT hty hw hx hT hR a ha]
  simp only [__smtx_model_eval, hm, __smtx_model_eval_set_member, __smtx_map_select]

/-- Sets that agree on the element at which they differ, if they do, are equal. -/
theorem diff_law {a b : SmtTerm} {T : SmtType} (ha : __smtx_typeof a = .Set T)
    (hb : __smtx_typeof b = .Set T) (hT : T ≠ .None) (hR : T ≠ .RegLan)
    (hd : __smtx_typeof (.map_diff a b) = T) :
    __smtx_model_eval M (.imp (.eq (memT (.map_diff a b) a) (memT (.map_diff a b) b)) (.eq a b)) =
      .Boolean true := by
  obtain ⟨m1, h1, t1, c1, d1, l1⟩ := set_val hty hw ha
  obtain ⟨m2, h2, t2, c2, d2, l2⟩ := set_val hty hw hb
  have e1 := memT_vals hty hw ha hT hR hd h1
  have e2 := memT_vals hty hw hb hT hR hd h2
  obtain ⟨b1, hb1⟩ := l1 (__smtx_model_eval M (.map_diff a b))
  obtain ⟨b2, hb2⟩ := l2 (__smtx_model_eval M (.map_diff a b))
  rw [hb1] at e1
  rw [hb2] at e2
  refine imp_holds (c := decide (m1 = m2)) (eq_bool e1 e2) ?_ fun h => ?_
  · simp only [__smtx_model_eval, h1, h2, __smtx_model_eval_eq, native_veq, SmtValue.Set.injEq]
  · by_contra hne
    have hf : __smtx_model_eval_eq (__smtx_map_lookup m1 (__smtx_model_eval M (.map_diff a b)))
        (__smtx_map_lookup m2 (__smtx_model_eval M (.map_diff a b))) = .Boolean false := by
      have := Inox.Bridge.SetMaps.map_diff_selects_model_eval_eq_false_of_default_eq hw.2.2.2
        m1 m2 T .Bool t1 t2 c1 c2 (d1.trans d2.symm) (by decide)
        (by simpa [__smtx_model_eval_eq, native_veq] using hne)
      simp only [__smtx_model_eval, h1, h2, __smtx_map_diff]
      exact this
    rw [hb1, hb2, of_decide_eq_true h] at hf
    cases b2 <;> simp [__smtx_model_eval_eq, native_veq] at hf

/-- Equal sets have the same members. -/
theorem members_law {a b x : SmtTerm} {T : SmtType} (ha : __smtx_typeof a = .Set T)
    (hb : __smtx_typeof b = .Set T) (hT : T ≠ .None) (hR : T ≠ .RegLan) (hx : __smtx_typeof x = T) :
    __smtx_model_eval M (.imp (.eq a b) (.eq (memT x a) (memT x b))) = .Boolean true := by
  obtain ⟨m1, h1, -, -, -, l1⟩ := set_val hty hw ha
  obtain ⟨m2, h2, -, -, -, l2⟩ := set_val hty hw hb
  obtain ⟨b1, hb1⟩ := l1 (__smtx_model_eval M x)
  obtain ⟨b2, hb2⟩ := l2 (__smtx_model_eval M x)
  have e1 := (memT_vals hty hw ha hT hR hx h1).trans hb1
  have e2 := (memT_vals hty hw hb hT hR hx h2).trans hb2
  refine imp_holds (b := decide (m1 = m2)) ?_ (eq_bool e1 e2) fun h => ?_
  · simp only [__smtx_model_eval, h1, h2, __smtx_model_eval_eq, native_veq, SmtValue.Set.injEq]
  · rw [of_decide_eq_true h, hb2] at hb1
    simpa using hb1.symm

omit hty hw in
theorem eval_eq_veq_left {a b : SmtValue} (h : __smtx_typeof_value a ≠ .RegLan) :
    __smtx_model_eval_eq a b = .Boolean (native_veq a b) := by
  unfold __smtx_model_eval_eq
  split
  · simp [__smtx_typeof_value] at h
  · rfl

/-- Equal elements have the same membership in a set. -/
theorem set_member_cong_law {A x y : SmtTerm} {T : SmtType} (hA : __smtx_typeof A = .Set T)
    (hT : T ≠ .None) (hR : T ≠ .RegLan) (hx : __smtx_typeof x = T) :
    __smtx_model_eval M (.imp (.eq x y) (.eq (.set_member x A) (.set_member y A))) =
      .Boolean true := by
  obtain ⟨m, hm, -, -, -, l⟩ := set_val hty hw hA
  obtain ⟨bx, hbx⟩ := l (__smtx_model_eval M x)
  obtain ⟨by_, hby⟩ := l (__smtx_model_eval M y)
  have ex : __smtx_model_eval M (.set_member x A) = .Boolean bx := by
    simp only [__smtx_model_eval, hm, __smtx_model_eval_set_member, __smtx_map_select, hbx]
  have ey : __smtx_model_eval M (.set_member y A) = .Boolean by_ := by
    simp only [__smtx_model_eval, hm, __smtx_model_eval_set_member, __smtx_map_select, hby]
  obtain ⟨htx, -⟩ := hty.1 M x hw (by rw [hx]; exact hT)
  rw [hx] at htx
  have he : __smtx_model_eval M (.eq x y) =
      .Boolean (native_veq (__smtx_model_eval M x) (__smtx_model_eval M y)) := by
    simp only [__smtx_model_eval]
    exact eval_eq_veq_left (by rw [htx]; exact hR)
  refine imp_holds he (eq_bool ex ey) fun h => ?_
  rw [Smtm.eq_of_native_veq_true h, hby] at hbx
  simpa using hbx.symm

/-- Every law of the sets of `ts` holds in every model. -/
theorem setLawsAt_hold (ts : List SmtTerm) :
    ∀ c ∈ setLawsAt ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨t, -, hc⟩ := List.mem_filterMap.mp hc
      split at hc
      · next a b =>
        cases hc
        obtain ⟨v, hv⟩ := eval_eqT (M := M) (.set_inter a b) a
        have hs : __smtx_model_eval M (.set_subset a b) = .Boolean v := by
          rw [← hv]; simp only [__smtx_model_eval, __smtx_model_eval_set_subset]
        rw [eq_bool hs hv]; simp
      · next x A =>
        obtain ⟨T, hT, hc⟩ := Option.bind_eq_some_iff.mp hc
        split at hc
        · next hx =>
          cases hc
          obtain ⟨hA, hN, hR⟩ := setElemSort_spec hT
          obtain ⟨m, hm, -, -, -, l⟩ := set_val hty hw hA
          obtain ⟨v, hv⟩ := l (__smtx_model_eval M x)
          have h1 := (memT_vals hty hw hA hN hR hx hm).trans hv
          rw [eq_bool ((eval_memT hty hw hx hN hR A hA).symm.trans h1) h1]; simp
        · cases hc
      · cases hc
    · obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp hc
      split at hc
      · next x A =>
        obtain ⟨T, hT, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨hA, hN, hR⟩ := setElemSort_spec (Option.mem_toList.mp hT)
        split at hc
        · next hx =>
          obtain ⟨⟨u, v⟩, -, hc⟩ := List.mem_flatMap.mp hc
          rcases List.mem_append.mp hc with hc | hc
          · split at hc
            · next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              rw [List.mem_singleton.mp hc]
              exact set_member_cong_law hty hw hA hN hR (hcond.1 ▸ hx)
            · cases hc
          · split at hc
            · next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              rw [List.mem_singleton.mp hc]
              exact set_member_cong_law hty hw hA hN hR hcond.2
            · cases hc
        · cases hc
      · cases hc
  · obtain ⟨⟨a, b, T⟩, hp, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨ha, hb, hN, hR⟩ := setPairs_spec hp
    rcases List.mem_append.mp hc with hc | hc
    · split at hc
      · next hd => rw [List.mem_singleton.mp hc]; exact diff_law hty hw ha hb hN hR hd
      · cases hc
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact members_law hty hw ha hb hN hR (of_decide_eq_true (List.mem_filter.mp hx).2)

/-- The laws of sets hold in every model. -/
theorem setLaws_hold (ts : List SmtTerm) :
    ∀ c ∈ setLaws ts, __smtx_model_eval M c = .Boolean true := setLawsAt_hold hty hw _

end

end Inox.Certify
