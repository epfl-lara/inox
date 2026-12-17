/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Justified

/-!
# The members of the sets of refined elements of the input

A variable of the input of a set of refined elements, `(Set (! B :var y :restrict p))`, is read as
a set of the base sort with the constraint `(forall ((y B)) (=> (member y x) p))` on its members
(`refinedVars` in `Joined.readInput`). The typing of the set in the certificate unfolds it one
element at a time, as the element that Logos chooses of it and the others, where the typing of the
rest is `true`: its facts state `p` of these elements, which hold of the values of a solution of
the input but not in every model of the script, where the set is a set of the base sort.

In the models that agree with the values of a solution of the input, the members of the set of a
variable of the query that such a variable of the input is lowered to satisfy `p`
(`SetPredsHold`). The clauses that `setClauses` makes then hold there (`setClauses_sound`): of each
element `c` that Logos chooses of a set `S` that is the set of the variable or the others of such an
element, down to it through `set.minus`, `(or (= S empty) p[c])`; of each member `a` of such a set,
`(or (not (member a S)) p[a])`; and, of any set that is not empty, that it is not the others of the
element that Logos chooses of it, `(or (= S empty) (not (= (minus S {c}) S)))`. A fact that follows
from the clauses before it with these (`setCovers`) holds in these models.
-/

namespace Inox.SetRefs

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

/-! ## The clauses -/

/-- The elements `(map_diff S (set_empty T))` that Logos chooses of sets in `t`. -/
def chooses : SmtTerm → List SmtTerm
  | .map_diff s (.set_empty T) => .map_diff s (.set_empty T) :: chooses s
  | .ite a b c => chooses a ++ chooses b ++ chooses c
  | .not a => chooses a
  | .or a b => chooses a ++ chooses b
  | .and a b => chooses a ++ chooses b
  | .imp a b => chooses a ++ chooses b
  | .eq a b => chooses a ++ chooses b
  | .gt a b => chooses a ++ chooses b
  | .lt a b => chooses a ++ chooses b
  | .geq a b => chooses a ++ chooses b
  | .leq a b => chooses a ++ chooses b
  | .set_minus a b => chooses a ++ chooses b
  | .set_union a b => chooses a ++ chooses b
  | .set_member a b => chooses a ++ chooses b
  | .set_singleton a => chooses a
  | _ => []

/-- The memberships `(set_member a S)` in `t`, as the pairs `(a, S)`. -/
def members : SmtTerm → List (SmtTerm × SmtTerm)
  | .set_member a b => (a, b) :: (members a ++ members b)
  | .ite a b c => members a ++ members b ++ members c
  | .not a => members a
  | .or a b => members a ++ members b
  | .and a b => members a ++ members b
  | .imp a b => members a ++ members b
  | .eq a b => members a ++ members b
  | .gt a b => members a ++ members b
  | .lt a b => members a ++ members b
  | .geq a b => members a ++ members b
  | .leq a b => members a ++ members b
  | .set_minus a b => members a ++ members b
  | .set_union a b => members a ++ members b
  | .set_singleton a => members a
  | _ => []

/-- The definitions `(= c d)` of constants among the clauses `C`. -/
def constDefs (C : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  C.filterMap fun t => match t with
    | .eq (.UConst s T) d => some (.UConst s T, d)
    | _ => none

/-- The sort of the elements of a sort of sets. -/
def elemTy : SmtType → SmtType
  | .Set A => A
  | _ => .None

/-- `S`, of the sort of `z`, is `z`, or the others `(set_minus S' (set_singleton c))` of the
element `c` that Logos chooses of such a set `S'`, or a constant that one of the definitions
`defs` defines as such a set, with `n` steps. -/
def chainB (defs : List (SmtTerm × SmtTerm)) (z : SmtTerm) : Nat → SmtTerm → Bool
  | 0, S => decide (S = z)
  | n + 1, S =>
    decide (S = z) ||
      decide (__smtx_typeof S = __smtx_typeof z) &&
      ((match S with
        | .set_minus s (.set_singleton (.map_diff s' (.set_empty T))) =>
          decide (s' = s) && decide (__smtx_typeof s = __smtx_typeof z) &&
            decide (__smtx_typeof (.map_diff s (.set_empty T)) = elemTy (__smtx_typeof z)) &&
            decide (elemTy (__smtx_typeof z) ≠ .None) && chainB defs z n s
        | _ => false) ||
       defs.any fun (c, d) => decide (c = S) && chainB defs z n d)

/-- The clauses that hold where the members of the sets `zs` satisfy their predicates
(`SetPredsHold`), of the elements that Logos chooses of the sets in the clauses `C` and of the
members of sets in them. -/
def setClauses (C scan : List SmtTerm) (zs : List (SmtTerm × Id × Expr)) : List SmtTerm :=
  let defs := constDefs C
  let n := defs.length + C.length + 1
  let cs := (scan.flatMap chooses).eraseDups
  let ms := (scan.flatMap members).eraseDups
  (zs.flatMap fun (z, y, e) =>
    (cs.filterMap fun t => match t with
      | .map_diff S (.set_empty T) =>
        let c := SmtTerm.or (.eq S (.set_empty T)) (trP [(y, t)] e)
        if decide (__smtx_typeof S = .Set T) && decide (__smtx_typeof c = .Bool) &&
          chainB defs z n S then some c else none
      | _ => none) ++
    (ms.filterMap fun (a, S) =>
      let c := SmtTerm.or (.not (.set_member a S)) (trP [(y, a)] e)
      if decide (__smtx_typeof S = .Set (__smtx_typeof a)) && decide (__smtx_typeof c = .Bool) &&
        chainB defs z n S then some c else none)) ++
  cs.filterMap fun t => match t with
    | .map_diff S (.set_empty T) =>
      let c := SmtTerm.or (.eq S (.set_empty T)) (.not (.eq (.set_minus S (.set_singleton t)) S))
      if decide (__smtx_typeof S = .Set T) && decide (__smtx_typeof t = T) && decide (T ≠ .None) &&
        decide (__smtx_typeof c = .Bool) then some c else none
    | _ => none

/-! ## The values of sets -/

theorem set_of_term (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {S : SmtTerm}
    {A : SmtType} (h : __smtx_typeof S = .Set A) :
    ∃ m, __smtx_model_eval M S = .Set m ∧ __smtx_typeof_value (.Set m) = .Set A ∧
      __smtx_value_canonical M.usortDom (.Set m) = true := by
  obtain ⟨hvt, hvc⟩ := hty.1 M S hwf (by rw [h]; simp)
  rw [h] at hvt
  obtain ⟨m, hm⟩ := set_value_canonical hvt
  rw [hm] at hvt hvc
  exact ⟨m, hm, hvt, hvc⟩

/-- The others of an element of a set are members of the set, and not that element. -/
theorem minus_sub (uc : SmtUSortDom) {A : SmtType} {m : SmtMap} {x : SmtValue}
    (ht : __smtx_typeof_value (.Set m) = .Set A) (hc : __smtx_value_canonical uc (.Set m) = true)
    (hxt : __smtx_typeof_value x = A) (hxc : __smtx_value_canonical uc x = true) :
    ∃ m', __smtx_model_eval_set_minus (.Set m) (__smtx_model_eval_set_singleton x) = .Set m' ∧
      (∀ d, __smtx_map_lookup m' d = .Boolean true → __smtx_map_lookup m d = .Boolean true) ∧
      __smtx_map_lookup m' x ≠ .Boolean true := by
  obtain ⟨hm, hks⟩ := set_inv uc ht hc
  have hk : ∀ w ∈ keys m, __smtx_value_canonical uc w = true ∧ __smtx_typeof_value w = A :=
    fun w hw => ⟨(hks w hw).2.1, (hks w hw).1⟩
  have h1 : ∀ w ∈ [x], __smtx_value_canonical uc w = true ∧ __smtx_typeof_value w = A := by
    intro w hw; rw [List.mem_singleton.mp hw]; exact ⟨hxc, hxt⟩
  have hf : ∀ w ∈ (keys m).filter (fun w => !decide (w ∈ [x])),
      __smtx_value_canonical uc w = true := fun w hw => (hk w (List.mem_filter.mp hw).1).1
  refine ⟨setOf A ((keys m).filter fun w => !decide (w ∈ [x])), ?_, fun d hd => ?_, ?_⟩
  · rw [singleton_eq, hxt]
    conv => lhs; arg 1; rw [hm]
    exact minus_eq uc A hk h1
  · rw [setOf_lookup uc A _ d hf] at hd
    rw [hm, setOf_lookup uc A _ d fun w hw => (hk w hw).1]
    simp only [SmtValue.Boolean.injEq, decide_eq_true_eq, List.mem_filter] at hd ⊢
    exact hd.1
  · rw [setOf_lookup uc A _ x hf]
    simp

/-- The sets down a chain from `z` (`chainB`) have members of `z` only, where the definitions of
the chain hold. -/
theorem chain_sub (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {defs : List (SmtTerm × SmtTerm)}
    (hdefs : ∀ p ∈ defs, __smtx_model_eval_eq (__smtx_model_eval M p.1) (__smtx_model_eval M p.2) =
      .Boolean true) {z : SmtTerm} :
    ∀ n S, chainB defs z n S = true → ∀ m mz, __smtx_model_eval M S = .Set m →
      __smtx_model_eval M z = .Set mz →
      ∀ d, __smtx_map_lookup m d = .Boolean true → __smtx_map_lookup mz d = .Boolean true
  | 0, S, h, m, mz, hm, hmz, d, hd => by
    simp only [chainB, decide_eq_true_eq] at h
    subst h
    rw [hm] at hmz; cases hmz; exact hd
  | n + 1, S, h, m, mz, hm, hmz, d, hd => by
    simp only [chainB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with h | ⟨hTS, h | ⟨⟨c, d0⟩, hmem, hc, hch⟩⟩
    · subst h
      rw [hm] at hmz; cases hmz; exact hd
    · split at h
      · next s s' T =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hs, hsT⟩, hcT⟩, hA⟩, hch⟩ := h
        rw [hs] at hm
        obtain ⟨A, hzA⟩ : ∃ A, __smtx_typeof z = .Set A := by
          revert hA
          cases __smtx_typeof z <;> simp [elemTy]
        rw [hzA] at hsT hcT hA
        simp only [elemTy] at hcT hA
        obtain ⟨ms, hms, hmst, hmsc⟩ := set_of_term hty hwf hsT
        obtain ⟨hxt, hxc⟩ := hty.1 M _ hwf (by rw [hcT]; exact hA)
        rw [hcT] at hxt
        obtain ⟨m', hm', hsub, -⟩ := minus_sub M.usortDom hmst hmsc hxt hxc
        have : __smtx_model_eval M (.set_minus s (.set_singleton (.map_diff s (.set_empty T)))) =
            .Set m' := by
          rw [__smtx_model_eval.eq_def]
          simp only
          rw [hms]
          conv => lhs; arg 2; rw [__smtx_model_eval.eq_def]
          exact hm'
        rw [hm] at this; cases this
        exact chain_sub hty hwf hdefs n s hch ms mz hms hmz d (hsub d hd)
      · cases h
    · simp only at hc
      subst hc
      have he := hdefs _ hmem
      simp only at he
      rw [hm] at he
      have he' : __smtx_model_eval M d0 = .Set m := by
        simp only [__smtx_model_eval_eq, native_veq, SmtValue.Boolean.injEq,
          decide_eq_true_eq] at he
        exact he.symm
      exact chain_sub hty hwf hdefs n d0 hch m mz he' hmz d hd

/-! ## The clauses hold -/

/-- The members of the sets `zs`, in `M`, satisfy their predicates: each is the value of an
integer of the input whose predicate holds. -/
def SetPredsHold (M : SmtModel) (zs : List (SmtTerm × Id × Expr)) : Prop :=
  ∀ z y e, (z, y, e) ∈ zs → ∃ mz, __smtx_model_eval M z = .Set mz ∧
    ∀ d, __smtx_map_lookup mz d = .Boolean true →
      ∃ w, d = trV [] w ∧ pevalE [(y, w)] e = some (.BoolV true)

theorem typeof_or_bool {x y : SmtTerm} (h : __smtx_typeof (SmtTerm.or x y) = SmtType.Bool) :
    __smtx_typeof x = SmtType.Bool ∧ __smtx_typeof y = SmtType.Bool := by
  simp only [__smtx_typeof, native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.Bool <;> by_cases h2 : __smtx_typeof y = SmtType.Bool <;>
    simp_all

theorem typeof_not_bool {x : SmtTerm} (h : __smtx_typeof (SmtTerm.not x) = SmtType.Bool) :
    __smtx_typeof x = SmtType.Bool := by
  simp only [__smtx_typeof, native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.Bool <;> simp_all

/-- A disjunction of Booleans holds where one of its operands does. -/
theorem or_true (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {a b : SmtTerm}
    (htb : __smtx_typeof (.or a b) = .Bool)
    (h : __smtx_model_eval M a = .Boolean true ∨ __smtx_model_eval M b = .Boolean true) :
    __smtx_model_eval M (.or a b) = .Boolean true := by
  obtain ⟨ha, hb⟩ := typeof_or_bool htb
  obtain ⟨x, hx⟩ := eval_bool hty hwf ha
  obtain ⟨y, hy⟩ := eval_bool hty hwf hb
  show __smtx_model_eval_or _ _ = _
  rw [hx, hy]
  rw [hx, hy] at h
  cases x <;> cases y <;> simp_all [__smtx_model_eval_or, native_or]

/-- The element that Logos chooses of a set. -/
theorem eval_choose {M : SmtModel} {S : SmtTerm} {T : SmtType} {m : SmtMap}
    (hm : __smtx_model_eval M S = .Set m) :
    __smtx_model_eval M (.map_diff S (.set_empty T)) =
      native_eval_map_diff M m (.default T (.Boolean false)) := by
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [hm]
  have hE : __smtx_model_eval M (SmtTerm.set_empty T) =
      SmtValue.Set (SmtMap.default T (SmtValue.Boolean false)) := by
    rw [__smtx_model_eval.eq_def]
  rw [hE]
  rfl

/-- The predicate of a member of the sets `zs` holds of it. -/
theorem pred_of_member (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {zs : List (SmtTerm × Id × Expr)} (hP : SetPredsHold M zs) {z : SmtTerm} {y : Id} {e : Expr}
    (hz : (z, y, e) ∈ zs) {defs : List (SmtTerm × SmtTerm)}
    (hdefs : ∀ p ∈ defs, __smtx_model_eval_eq (__smtx_model_eval M p.1) (__smtx_model_eval M p.2) =
      .Boolean true) {n : Nat} {S : SmtTerm} (hch : chainB defs z n S = true) {m : SmtMap}
    (hm : __smtx_model_eval M S = .Set m) {a : SmtTerm}
    (ha : __smtx_map_lookup m (__smtx_model_eval M a) = .Boolean true) :
    __smtx_model_eval M (trP [(y, a)] e) = .Boolean true := by
  obtain ⟨mz, hmz, hpz⟩ := hP z y e hz
  obtain ⟨w, hw, hp⟩ := hpz _ (chain_sub hty hwf hdefs n S hch m mz hm hmz _ ha)
  have := eval_trP (M := M) (D := []) (ρ := [(y, w)]) (σ := [(y, a)]) (fun x w' hx => by
    simp only [List.lookup] at hx ⊢
    split at hx
    · next hxy =>
      cases hx
      exact ⟨a, by simp, hw⟩
    · cases hx) e hp
  rw [this]
  rfl

theorem defs_hold {M : SmtModel} {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = .Boolean true) :
    ∀ p ∈ constDefs C, __smtx_model_eval_eq (__smtx_model_eval M p.1) (__smtx_model_eval M p.2) =
      .Boolean true := by
  intro p hp
  simp only [constDefs, List.mem_filterMap] at hp
  obtain ⟨t, ht, hp⟩ := hp
  split at hp
  · next s T d =>
    cases hp
    exact hC _ ht
  · cases hp

/-- The clauses of `setClauses` hold where the clauses `C` hold and the members of the sets `zs`
satisfy their predicates. -/
theorem setClauses_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {C : List SmtTerm} (hC : ∀ c ∈ C, __smtx_model_eval M c = .Boolean true)
    {zs : List (SmtTerm × Id × Expr)} (hP : SetPredsHold M zs) (scan : List SmtTerm) :
    ∀ c ∈ setClauses C scan zs, __smtx_model_eval M c = .Boolean true := by
  have hdefs := defs_hold hC
  intro c hc
  simp only [setClauses, List.mem_append, List.mem_flatMap, List.mem_filterMap] at hc
  rcases hc with ⟨⟨z, y, e⟩, hz, hc | hc⟩ | ⟨t, -, hc⟩
  · obtain ⟨t, -, hc⟩ := hc
    split at hc
    · next S T =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      split at hc
      · next hg =>
        cases hc
        obtain ⟨⟨hST, htb⟩, hch⟩ := hg
        obtain ⟨m, hm, hmt, hmc⟩ := set_of_term hty hwf hST
        refine or_true hty hwf htb ?_
        by_cases hne : m = .default T (.Boolean false)
        · left
          show __smtx_model_eval_eq _ _ = _
          rw [hm, hne]
          have hE : __smtx_model_eval M (SmtTerm.set_empty T) =
              SmtValue.Set (SmtMap.default T (SmtValue.Boolean false)) := by
            rw [__smtx_model_eval.eq_def]
          rw [hE]
          exact Inox.Fresh.eval_eq_self _
        · right
          have hmem0 := choose_mem hwf.2.2.2 hmt hmc hne
          have hmem : __smtx_map_lookup m (__smtx_model_eval M (.map_diff S (.set_empty T))) =
              .Boolean true := by rw [eval_choose hm]; exact hmem0
          exact pred_of_member hty hwf hP hz hdefs hch hm hmem
      · cases hc
    · cases hc
  · obtain ⟨⟨a, S⟩, -, hc⟩ := hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    split at hc
    · next hg =>
      cases hc
      obtain ⟨⟨hST, htb⟩, hch⟩ := hg
      refine or_true hty hwf htb ?_
      obtain ⟨hnb, -⟩ := typeof_or_bool htb
      have hmb := typeof_not_bool hnb
      obtain ⟨b, hb⟩ := eval_bool hty hwf hmb
      cases b
      · left
        show __smtx_model_eval_not _ = _
        rw [hb]; rfl
      · right
        have hb' := hb
        rw [__smtx_model_eval.eq_def] at hb'
        simp only [__smtx_model_eval_set_member] at hb'
        obtain ⟨m, hm, -, -⟩ := set_of_term hty hwf hST
        rw [hm] at hb'
        exact pred_of_member hty hwf hP hz hdefs hch hm hb'
    · cases hc
  · split at hc
    · next S T =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      split at hc
      · next hg =>
        cases hc
        obtain ⟨⟨⟨hST, htT⟩, hTN⟩, htb⟩ := hg
        obtain ⟨m, hm, hmt, hmc⟩ := set_of_term hty hwf hST
        refine or_true hty hwf htb ?_
        have hE : __smtx_model_eval M (SmtTerm.set_empty T) =
            SmtValue.Set (SmtMap.default T (SmtValue.Boolean false)) := by
          rw [__smtx_model_eval.eq_def]
        by_cases hne : m = .default T (.Boolean false)
        · left
          show __smtx_model_eval_eq _ _ = _
          rw [hm, hne, hE]
          exact Inox.Fresh.eval_eq_self _
        · right
          have hmem0 := choose_mem hwf.2.2.2 hmt hmc hne
          have hmem : __smtx_map_lookup m (__smtx_model_eval M (.map_diff S (.set_empty T))) =
              .Boolean true := by rw [eval_choose hm]; exact hmem0
          obtain ⟨hxt, hxc⟩ := hty.1 M (.map_diff S (.set_empty T)) hwf
            (by rw [htT]; exact hTN)
          rw [htT] at hxt
          obtain ⟨m', hm', -, hnot⟩ := minus_sub M.usortDom hmt hmc hxt hxc
          show __smtx_model_eval_not (__smtx_model_eval_eq _ _) = _
          have hmin : __smtx_model_eval M
              (.set_minus S (.set_singleton (.map_diff S (.set_empty T)))) = .Set m' := by
            rw [__smtx_model_eval.eq_def]
            simp only
            rw [hm]
            conv => lhs; arg 2; rw [__smtx_model_eval.eq_def]
            exact hm'
          rw [hmin, hm]
          have : SmtValue.Set m' ≠ SmtValue.Set m := by
            intro h; cases h; exact hnot hmem
          simp [__smtx_model_eval_eq, native_veq, this, __smtx_model_eval_not, native_not]
      · cases hc
    · cases hc

/-! ## The facts that follow from them -/

/-- `t` follows from the clauses `A` and the clauses of `setClauses` of them, or `(=> g φ)` where
`φ` follows from them and the literals of `g`. -/
def setCoveredBy (zs : List (SmtTerm × Id × Expr)) (A : List Term) (t : Term) : Bool :=
  let C := A.map __eo_to_smt
  let C' := C ++ setClauses C (C ++ [__eo_to_smt t]) zs
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    (entailedBy [] C' [] (__eo_to_smt t) ||
    match t with
    | .Apply (.Apply (.UOp .imp) g) φ =>
      entailedBy [] C' (lits (__eo_to_smt g) true) (__eo_to_smt φ)
    | _ => false)

/-- What `setCoveredBy` decides holds where the clauses `A` hold and the members of the sets `zs`
satisfy their predicates. -/
theorem setCoveredBy_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {zs : List (SmtTerm × Id × Expr)} (hP : SetPredsHold M zs) {A : List Term}
    (hA : ∀ a ∈ A, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) {t : Term}
    (h : setCoveredBy zs A t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [setCoveredBy, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htb, h⟩ := h
  have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
  have hK : KSound M [] := fun _ hp => absurd hp List.not_mem_nil
  have hC0 : ∀ x ∈ A.map __eo_to_smt, __smtx_model_eval M x = SmtValue.Boolean true := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hA a ha
  have hC : ∀ x ∈ A.map __eo_to_smt ++ setClauses (A.map __eo_to_smt)
      (A.map __eo_to_smt ++ [__eo_to_smt t]) zs, __smtx_model_eval M x = SmtValue.Boolean true := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hC0 x hx
    · exact setClauses_sound hty hwf hC0 hP _ x hx
  simp only [Bool.or_eq_true] at h
  rcases h with he | h
  · exact entailedBy_sound hty hgood hwf hC hK he
  · split at h
    · next g φ =>
      obtain ⟨hgb, hφb⟩ := typeof_imp_bool (x := __eo_to_smt g) (y := __eo_to_smt φ) htb
      show __smtx_model_eval_imp _ _ = _
      obtain ⟨b, hb⟩ := eval_bool hty hwf hgb
      cases b
      · rw [hb]
        exact Inox.Justified.imp_false_left (eval_bool hty hwf hφb)
      · rw [entailedBy_sound hty hgood hwf hC (lits_sound _ true hb) h]
        exact Inox.Justified.imp_true_right (eval_bool hty hwf hgb)
    · exact absurd h (by simp)

/-- The facts that `covered` covers, or that `setCoveredBy` covers from the clauses and the facts
before them, from their first occurrence. -/
def setJustCovered (r : TermSteps) (zs : List (SmtTerm × Id × Expr)) (covered : Term → Bool)
    (t : Term) : Bool :=
  covered t ||
    setCoveredBy zs (extend r.base r.fresh ++ r.facts.takeWhile fun x => !decide (x = t)) t

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

/-- Where the members of the sets `zs` satisfy their predicates in the models that agree with the
values `bs`, the facts that `setJustCovered` doesn't cover hold there as those that `covered`
doesn't. -/
theorem factsHold_of_setJustified (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps} {covered : Term → Bool}
    {bs : List Binding} {zs : List (SmtTerm × Id × Expr)}
    (hP : ∀ M, Agrees G O P D S Γ (Env.Env [] bs) M → model_wf M → SetPredsHold M zs)
    (h : FactsHoldExcept (Inox.Rules.RulesGood G O P D S Γ (Env.Env [] bs) r) (setJustCovered r zs covered) (extend r.base r.fresh) r.facts) :
    FactsHoldExcept (Inox.Rules.RulesGood G O P D S Γ (Env.Env [] bs) r) covered (extend r.base r.fresh) r.facts := by
  have := Inox.Justified.factsHoldExcept_weaken (cov1 := covered)
    (cov2 := setJustCovered r zs covered)
    (base := extend r.base r.fresh) (L := r.facts)
    (Good := Inox.Rules.RulesGood G O P D S Γ (Env.Env [] bs) r)
    (fun t ht => by
      simp only [setJustCovered, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact .inl ht
      · refine .inr fun assums hsub M hG hsat => ?_
        exact setCoveredBy_sound hty hsat.1 (hP M hG.1 hsat.1)
          (fun a ha => hsat.2 a (hsub a ha)) ht)
    [] r.facts (by simp) (by simpa using h)
  simpa using this

/-- The clauses of the sets of refined integers of the input that the link matches with
variables of the query (`Joined.setQs`): the constants of those variables, with the variable
and the predicate of their members. -/
def setZs (R : Joined.InputRead) (Γt : List (Id × Ty)) (L : Joined.Link) :
    List (SmtTerm × Id × Expr) :=
  (Joined.setQs R Γt L).map fun (q, y, e) => (.UConst (nm q) (.Set .Int), y, e)

/-- In a model that agrees with values whose sets of `Joined.setQs` have members that satisfy
their predicates (`Joined.SetBsOk`), the sets of the constants of `setZs` do too. -/
theorem setPredsHold_of {D : List Data} {Γ : List (Id × Ty)} {bs : List Binding} {M : SmtModel}
    {R : Joined.InputRead} {L : Joined.Link} (hV : VarsOk D Γ (Env.Env [] bs) M)
    (hset : Joined.SetBsOk bs (Joined.setQs R Γ L)) : SetPredsHold M (setZs R Γ L) := by
  intro z y e hz
  obtain ⟨⟨q, y', e'⟩, hm, heq⟩ := List.mem_map.mp hz
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  obtain ⟨ws, hl, hws⟩ := hset q y' e' hm
  obtain ⟨x, -, -, hΓ⟩ := Joined.setQs_spec hm
  have hv := hV q _ hΓ _ (by simpa only [env_vars] using hl)
  simp only [trT, trV] at hv
  refine ⟨_, hv, fun d hd => ?_⟩
  have hcan : ∀ w ∈ trVl D ws, __smtx_value_canonical (fun _ => ∅) w = true := by
    intro w hw
    rw [trVl_eq] at hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    obtain ⟨⟨i, rfl⟩, -⟩ := hws u hu
    simp [trV, __smtx_value_canonical]
  rw [Inox.Bridge.setOf_lookup _ _ _ _ hcan] at hd
  simp only [SmtValue.Boolean.injEq, decide_eq_true_eq, trVl_eq] at hd
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
  obtain ⟨⟨i, rfl⟩, hp⟩ := hws u hu
  exact ⟨.IntV i, by simp [trV], hp⟩

/-- `Joined.InputTrusted`, the trust of `Joined.no_input_solution_tr`, from the trust of the facts
that neither the check nor the clauses of the sets of refined integers of the input
(`setJustCovered`) cover. -/
theorem inputTrusted_of_sets (hty : LogosTyping) {O : Oracle} {R : Joined.InputRead}
    {r : TermSteps} {L0 : Joined.Link}
    (h : ∀ L, Joined.linkCheckAt R r L = true →
      TrustedFacts (Joined.appGraph (fun _ => Joined.lamCode O R.program) O R L (Joined.codesT fun _ => Joined.lamCode O R.program) (dataOf r)) O
        (Joined.linkProgram R r L0) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
        (setJustCovered r (setZs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L0)
          (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (Joined.resultRefsOf R r L0) L0.fnT.isEmpty
            (Joined.appRefsOf R r L0) [] [] (Joined.witFlag R r L0) (Joined.typedVarsX R r L0))))) :
    Joined.InputTrusted O R r L0 :=
  fun L hL bs _ hset => factsHold_of_setJustified hty
    (fun _ hA _ => setPredsHold_of hA.2.1 hset) (h L hL bs)

/-- `inputTrusted_of_sets`, where the facts may also follow where the counterexamples are ones
(`Inox.Justified.justCovered`, with `Inox.Justified.cxCheck`). -/
theorem inputTrusted_of_setsCx (hty : LogosTyping) {O : Oracle} {R : Joined.InputRead}
    {r : TermSteps} {L0 : Joined.Link} (hcx : Inox.Justified.cxCheck R r L0 = true)
    (h : ∀ L, Joined.linkCheckAt R r L = true →
      TrustedFacts (Joined.appGraph (fun _ => Joined.lamCode O R.program) O R L (Joined.codesT fun _ => Joined.lamCode O R.program) (dataOf r)) O
        (Joined.linkProgram R r L0) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
        (setJustCovered r (setZs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L0)
          (Inox.Justified.justCovered r
            (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (Joined.resultRefsOf R r L0) L0.fnT.isEmpty
              (Joined.appRefsOf R r L0) [] [] (Joined.witFlag R r L0) (Joined.typedVarsX R r L0)))))) :
    Joined.InputTrusted O R r L0 :=
  fun L hL bs hfree hset => Inox.Justified.factsHold_of_justified hty
    (fun _ hA hwf => Inox.Justified.cxOk_of_free hty hcx hfree hwf hA)
    (factsHold_of_setJustified hty (fun _ hA _ => setPredsHold_of hA.2.1 hset) (h L hL bs))

/-- `Joined.no_input_solution`, where each fact is covered by the check, or follows from the
clauses of the sets of refined integers of the input (`setJustCovered`), or where the
counterexamples are ones (`Inox.Justified.justCovered`, with `Inox.Justified.cxCheck`). -/
theorem no_input_solution_sets {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : Joined.InputRead} (L : Joined.Link)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    (hall : r.facts.all (setJustCovered r
      (setZs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L)
      (Inox.Justified.justCovered r (Inox.Rules.coveredMix r (reachedCoveredT r (L.refinements R)
        (Joined.resultRefsOf R r L) L.fnT.isEmpty (Joined.appRefsOf R r L) [] [] (Joined.witFlag R r L) (Joined.typedVarsX R r L))))) = true)
    (hcx : Inox.Justified.cxCheck R r L = true)
    {sk ms gd ps : Bool} (hR : Joined.readInput certificate sk ms gd ps = .ok R)
    (hlink : Joined.linkCheck R r L = true) (htyped : Joined.typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : Joined.fnTCheck R r L = true)
    (hTQ : O.TypingWF (Joined.linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), Joined.InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ Joined.InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  letI : Inox.Bridge.FunTyping := Joined.mkTyping (Joined.linkHs R r L)
  have e1 : L.refinements { R with interps := is } = L.refinements R := Joined.refs_interps R is L
  refine Joined.no_input_solution_tr sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc L hapart hplain hR hlink
    htyped hft hfnT rfl hTQ hgL is hit hTW (inputTrusted_of_setsCx hty hcx fun _ _ => trustedFacts_of_all ?_)
  rw [e1, Joined.witFlag_interps]
  exact hall

/-- `no_input_solution_sets`, without the facts that follow where the counterexamples are ones,
where `Inox.Justified.cxCheck` doesn't hold. -/
theorem no_input_solution_setsNoCx {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : Joined.InputRead} (L : Joined.Link)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    (hall : r.facts.all (setJustCovered r
      (setZs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L)
      (Inox.Rules.coveredMix r (reachedCoveredT r (L.refinements R)
        (Joined.resultRefsOf R r L) L.fnT.isEmpty (Joined.appRefsOf R r L) [] [] (Joined.witFlag R r L) (Joined.typedVarsX R r L)))) = true)
    {sk ms gd ps : Bool} (hR : Joined.readInput certificate sk ms gd ps = .ok R)
    (hlink : Joined.linkCheck R r L = true) (htyped : Joined.typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : Joined.fnTCheck R r L = true)
    (hTQ : O.TypingWF (Joined.linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), Joined.InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ Joined.InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  letI : Inox.Bridge.FunTyping := Joined.mkTyping (Joined.linkHs R r L)
  have e1 : L.refinements { R with interps := is } = L.refinements R := Joined.refs_interps R is L
  refine Joined.no_input_solution_tr sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc L hapart hplain hR hlink
    htyped hft hfnT rfl hTQ hgL is hit hTW (inputTrusted_of_sets hty fun _ _ => trustedFacts_of_all ?_)
  rw [e1, Joined.witFlag_interps]
  exact hall

end Inox.SetRefs
