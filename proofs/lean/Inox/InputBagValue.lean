/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputPrint
public import Inox.Bags
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputPrint
import all Inox.Input

@[expose] public section

/-!
# The value of the unions that Inox prints a bag as

Inox prints a bag of two or more pairs as unions of the empty bag with the singletons of its pairs,
each under the condition that none of the later keys that it compares the pair's key with equals it
(`unionsFrom`), and the reader reads such unions back as the bag of the pairs (`Input.readBag`),
whether they are the print of a bag or of an expression of the input that has their shape. This
module shows that the unions, read as the conditionals and unions that they are, have the value of
the bag (`chain_value`, and `unions_value` for those of `unionsFrom`).

The unions are given by their steps (`chainFrom`), each with the keys that its condition compares
its key with, as the reader reads them. Where the keys evaluate to elements on which the equality
of the program is an equivalence that doesn't get stuck (`Bags.KeyEq`), and the values to
integers, the unions keep the last pair of each key, as the bag does, when the condition of each
step finds a key equal to its own among the keys that it compares it with exactly when one of the
later keys is (`ChainOk`). That holds when the condition compares the key with later keys only, and
with each later key but those that differ from it, such as literals of one type that differ
(`Compares`, `chainOk_of`, as `bagStepsOk` checks of the print). The entries of the bags are then
the same, and so are the bags.
-/

namespace Inox.InputBagValue
open Inox.Semantics Inox.Bags Inox.InputPrint

variable {E : Value → Value → Bool}

/-- Two lists whose elements are related one by one. -/
inductive Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Rel2 R [] []
  | cons {a b as bs} : R a b → Rel2 R as bs → Rel2 R (a :: as) (b :: bs)

/-- The union of `bag` with the pair of `k` and `v` where none of the keys `cs` equals `k`. -/
def chainStep {α : Type} (o : UnionOps α) (bag k v : α) (cs : List α) : α :=
  let added := o.union bag (o.single k v)
  match cs.map (o.eq · k) with
  | [] => added
  | [x] => o.ite x bag added
  | xs => o.ite (o.or xs) bag added

/-- The unions of `bag` with the pairs of the steps, each with the keys that its condition compares
its key with: the pair is added where none of them equals its key. -/
def chainFrom {α : Type} (o : UnionOps α) (bag : α) : List (List α × α × α) → α
  | [] => bag
  | (cs, k, v) :: ps => chainFrom o (chainStep o bag k v cs) ps

/-- The steps of the unions of `unionsFrom`: each key is compared with the later keys of its mask. -/
def chainSteps {α : Type} : List (List Bool × α × α) → List (List α × α × α)
  | [] => []
  | (m, k, v) :: ps => (select m (ps.map (·.2.1)), k, v) :: chainSteps ps

theorem unionsFrom_eq_chainFrom {α : Type} (o : UnionOps α) :
    ∀ (bag : α) (xs : List (List Bool × α × α)), unionsFrom o bag xs = chainFrom o bag (chainSteps xs)
  | _, [] => rfl
  | _, (_, _, _) :: xs => by
    simp only [unionsFrom, chainSteps, chainFrom]
    exact unionsFrom_eq_chainFrom o _ xs

/-! ## The entries of the bags -/

/-- The element of an entry. -/
def ekey : BagEntry → Value
  | .BagEntry x _ => x

@[simp] theorem ekey_mk (x : Value) (n : Int) : ekey (.BagEntry x n) = x := rfl

/-- The entries that the pairs of a bag set, in order. -/
def setAll (E : Value → Value → Bool) (acc : List BagEntry) : List (List Value × Value × Int) →
    List BagEntry
  | [] => acc
  | (_, x, n) :: ps => setAll E (set E acc x n) ps

/-- The entries whose element none of `R` equals. -/
def without (E : Value → Value → Bool) (R : List Value) (xs : List BagEntry) : List BagEntry :=
  xs.filter fun z => !(R.any fun y => E y (ekey z))

/-- That the condition of each step finds a key equal to its own exactly when one of the later
keys is. -/
def ChainOk (E : Value → Value → Bool) : List (List Value × Value × Int) → Prop
  | [] => True
  | (ys, x, _) :: ps =>
    (ys.any fun y => E y x) = ((ps.map (·.2.1)).any fun y => E y x) ∧ ChainOk E ps

/-- That the condition of each step compares its key with later keys only, and with each later
key but those that differ from it, as `bagStepsOk` checks of the print. -/
def Compares (E : Value → Value → Bool) : List (List Value × Value × Int) → Prop
  | [] => True
  | (ys, x, _) :: ps =>
    (∀ y ∈ ys, y ∈ ps.map (·.2.1)) ∧ (∀ y ∈ ps.map (·.2.1), y ∈ ys ∨ E y x = false) ∧
      Compares E ps

theorem chainOk_of : ∀ {vals : List (List Value × Value × Int)}, Compares E vals → ChainOk E vals
  | [], _ => trivial
  | (ys, x, _) :: ps, ⟨h1, h2, h3⟩ => by
    refine ⟨?_, chainOk_of h3⟩
    cases ha : ys.any (fun y => E y x) <;> cases hb : (ps.map (·.2.1)).any (fun y => E y x) <;>
      try rfl
    · obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp hb
      rcases h2 y hy with hy' | hf
      · have : (ys.any fun y => E y x) = true := List.any_eq_true.mpr ⟨y, hy', hyx⟩
        rw [ha] at this; cases this
      · exact absurd hyx (by simp [hf])
    · obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp ha
      have : ((ps.map (·.2.1)).any fun y => E y x) = true := List.any_eq_true.mpr ⟨y, h1 y hy, hyx⟩
      rw [hb] at this; cases this

section Entries
variable {E : Value → Value → Bool} {O : Oracle} {P : Program} {K : Value → Prop}

theorem mult_absent {x : Value} : ∀ {xs : List BagEntry}, (∀ z ∈ xs, E (ekey z) x = false) →
    mult E xs x = 0
  | [], _ => rfl
  | .BagEntry y n :: rest, h => by
    have hy := h _ List.mem_cons_self
    simp only [ekey_mk] at hy
    simp only [mult, hy, Bool.false_eq_true, ite_false]
    exact mult_absent fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem remove_absent {x : Value} : ∀ {xs : List BagEntry}, (∀ z ∈ xs, E (ekey z) x = false) →
    remove E xs x = xs
  | [], _ => rfl
  | .BagEntry y n :: rest, h => by
    have hy := h _ List.mem_cons_self
    simp only [ekey_mk] at hy
    simp only [remove, hy, Bool.false_eq_true, ite_false]
    rw [remove_absent fun z hz => h z (List.mem_cons_of_mem _ hz)]

theorem absent_of_mult : ∀ {xs : List BagEntry}, Canon E K xs → ∀ {x : Value}, mult E xs x = 0 →
    ∀ z ∈ xs, E (ekey z) x = false
  | [], _, _, _, _, hz => absurd hz List.not_mem_nil
  | .BagEntry y n :: rest, ⟨_, hn, _, hrest⟩, x, h, z, hz => by
    simp only [mult] at h
    by_cases hyx : E y x = true
    · rw [ite_eq_left hyx] at h; omega
    · rw [ite_eq_right hyx] at h
      rcases List.mem_cons.mp hz with rfl | hz
      · simpa using hyx
      · exact absent_of_mult hrest h z hz

theorem canon_keys : ∀ {xs : List BagEntry}, Canon E K xs → ∀ z ∈ xs, K (ekey z)
  | [], _, _, hz => absurd hz List.not_mem_nil
  | .BagEntry y n :: rest, ⟨hy, _, _, hrest⟩, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact canon_keys hrest z hz

theorem remove_filter : ∀ {xs : List BagEntry}, Canon E K xs → ∀ {x : Value},
    K x → remove E xs x = xs.filter fun z => !E (ekey z) x
  | [], _, _, _ => rfl
  | .BagEntry y n :: rest, ⟨_, _, _, hrest⟩, x, hx => by
    simp only [remove, List.filter_cons, ekey_mk]
    by_cases hyx : E y x = true
    · simp only [hyx, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      exact remove_filter hrest hx
    · simp only [hyx, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      rw [remove_filter hrest hx]

theorem canon_filter : ∀ {xs : List BagEntry}, Canon E K xs → ∀ (p : BagEntry → Bool),
    Canon E K (xs.filter p)
  | [], _, _ => trivial
  | .BagEntry y n :: rest, ⟨hy, hn, hfresh, hrest⟩, p => by
    simp only [List.filter_cons]
    split
    · refine ⟨hy, hn, mult_absent fun z hz => ?_, canon_filter hrest p⟩
      exact absent_of_mult hrest hfresh z (List.mem_filter.mp hz).1
    · exact canon_filter hrest p

/-- The entries that a pair sets, but those of the elements of `R`, are its own where none of `R`
equals its element, followed by those of the bag that neither it nor `R` has. -/
theorem without_set (hE : KeyEq O P K E) {acc : List BagEntry} (hacc : Canon E K acc) {x : Value}
    (hx : K x) (R : List Value) (n : Int) :
    without E R (set E acc x n) =
      (if 0 < n ∧ (R.any fun y => E y x) = false then [.BagEntry x n] else []) ++
        without E (x :: R) acc := by
  have hrem : without E R (remove E acc x) = without E (x :: R) acc := by
    rw [remove_filter hacc hx, without, without, List.filter_filter]
    refine List.filter_congr fun z hz => ?_
    have hz' := canon_keys hacc z hz
    have hs : E (ekey z) x = E x (ekey z) := by
      cases h1 : E (ekey z) x <;> cases h2 : E x (ekey z) <;> try rfl
      · exact absurd (hE.symm _ _ hx hz' h2) (by simp [h1])
      · exact absurd (hE.symm _ _ hz' hx h1) (by simp [h2])
    simp only [List.any_cons, hs, Bool.not_or]
    exact Bool.and_comm _ _
  simp only [Bags.set]
  by_cases hn : 0 < n
  · rw [ite_eq_left hn, without, List.filter_cons, ← without, hrem]
    simp only [ekey_mk, hn, true_and]
    by_cases h : (R.any fun y => E y x) = true <;> simp [h]
  · rw [ite_eq_right hn, hrem]
    simp [hn]

theorem without_nil (xs : List BagEntry) : without E [] xs = xs := by
  simp [without]

theorem without_absent (hE : KeyEq O P K E) {acc : List BagEntry} (hacc : Canon E K acc) {x : Value}
    (hx : K x) (R : List Value) : ∀ z ∈ without E (x :: R) acc, E (ekey z) x = false := by
  intro z hz
  obtain ⟨hz, hp⟩ := List.mem_filter.mp hz
  simp only [List.any_cons, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at hp
  cases h : E (ekey z) x
  · rfl
  · exact absurd (hE.symm _ _ (canon_keys hacc z hz) hx h) (by simp [hp.1])

end Entries

/-! ## The evaluation of the unions -/

section Eval
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
  {K : Value → Prop} {E : Value → Value → Bool} {c : Inox.Input.Ctx}

variable (A G O P fuel env K) in
/-- A key that evaluates to an element, and that the reader doesn't take for a proposition. -/
def KeyEval (e : Expr) (y : Value) : Prop :=
  fevalA A G O P fuel env e = .Ok y ∧ K y ∧ Inox.Input.isProp e = false

variable (A G O P fuel env K) in
/-- A step whose keys evaluate to elements and whose value evaluates to an integer. -/
def StepEval (s : List Expr × Expr × Expr) (r : List Value × Value × Int) : Prop :=
  Rel2 (KeyEval A G O P fuel env K) s.1 r.1 ∧ KeyEval A G O P fuel env K s.2.1 r.2.1 ∧
    fevalA A G O P fuel env s.2.2 = .Ok (.IntV r.2.2)

theorem eval_equals (hA : KeyAll O P K E) {a k : Expr} {y x : Value}
    (ha : KeyEval A G O P fuel env K a y) (hk : KeyEval A G O P fuel env K k x) :
    fevalA A G O P fuel env ((readOps c).eq a k) = .Ok (.BoolV (E y x)) := by
  simp only [readOps, Inox.Input.mkEquals, ha.2.2, hk.2.2, Bool.or_false, Bool.false_eq_true,
    ite_false]
  rw [fevalA, ha.1]
  simp only
  rw [hk.1]
  simp only
  rw [hA _ _ _ ha.2.1 hk.2.1]

theorem eval_or (hE : KeyEq O P K E) (hA : KeyAll O P K E) {k : Expr} {x : Value}
    (hk : KeyEval A G O P fuel env K k x) : ∀ {cs : List Expr} {ys : List Value},
    Rel2 (KeyEval A G O P fuel env K) cs ys →
    feval_orA A G O P fuel env (cs.map ((readOps c).eq · k)) = .Ok (.BoolV (ys.any (E · x)))
  | _, _, .nil => by rw [List.map_nil, feval_orA.eq_def]; rfl
  | _, _, .cons ha hs => by
    rw [List.map_cons, feval_orA.eq_def]
    simp only
    rw [feval_boolA, eval_equals hA ha hk]
    simp only [List.any_cons]
    cases E _ x
    · simp only [Bool.false_eq_true, dite_false, Bool.false_or]
      exact eval_or hE hA hk hs
    · rfl

theorem isProp_eq {a k : Expr} (ha : Inox.Input.isProp a = false)
    (hk : Inox.Input.isProp k = false) : Inox.Input.isProp ((readOps c).eq a k) = false := by
  simp only [readOps, Inox.Input.mkEquals, ha, hk, Bool.or_false, Bool.false_eq_true, ite_false]
  rfl

theorem not_prop_eqs {k : Expr} (hk : Inox.Input.isProp k = false) :
    ∀ {cs : List Expr} {ys : List Value}, Rel2 (KeyEval A G O P fuel env K) cs ys →
      ((cs.map ((readOps c).eq · k)).any fun e => Inox.Input.isProp e) = false
  | _, _, .nil => rfl
  | _, _, .cons ha hs => by
    rw [List.map_cons, List.any_cons, isProp_eq ha.2.2 hk, not_prop_eqs hk hs]
    rfl

/-- The step of the unions has the value of the bag where none of the keys that its condition
compares its key with equals it, and that of the union otherwise. -/
theorem eval_step (hE : KeyEq O P K E) (hA : KeyAll O P K E) {b k v : Expr} {x : Value} {vb va : Value}
    (hk : KeyEval A G O P fuel env K k x) {cs : List Expr} {ys : List Value}
    (hs : Rel2 (KeyEval A G O P fuel env K) cs ys)
    (hb : fevalA A G O P fuel env b = .Ok vb)
    (ha : fevalA A G O P fuel env ((readOps c).union b ((readOps c).single k v)) = .Ok va) :
    fevalA A G O P fuel env (chainStep (readOps c) b k v cs) =
      .Ok (if ys.any (E · x) then vb else va) := by
  generalize hadd : (readOps c).union b ((readOps c).single k v) = added at ha
  unfold chainStep
  simp only [hadd]
  have hite : ∀ i, Inox.Input.isProp i = false →
      fevalA A G O P fuel env i = .Ok (.BoolV (ys.any (E · x))) →
      fevalA A G O P fuel env ((readOps c).ite i b added) =
        .Ok (if ys.any (E · x) then vb else va) := by
    intro i hi hv
    simp only [readOps, Inox.Input.mkIte, hi, Bool.false_eq_true, ite_false]
    rw [fevalA, feval_boolA, hv]
    simp only
    cases ys.any (E · x)
    · simp only [Bool.false_eq_true, dite_false, ite_false, ha]
    · simp only [dite_true, ite_true, hb]
  rcases hs with _ | ⟨h1, hs⟩
  · simp [ha]
  rcases hs with _ | ⟨h2, hs⟩
  · simp only [List.map_cons, List.map_nil]
    refine hite _ (isProp_eq h1.2.2 hk.2.2) ?_
    rw [eval_equals hA h1 hk]
    simp
  · have hn := not_prop_eqs (c := c) hk.2.2 (.cons h1 (.cons h2 hs))
    have hor : ∀ L : List Expr, (L.any fun e => Inox.Input.isProp e) = false →
        (readOps c).or L = .Or L := by
      intro L hL
      show Inox.Input.mkOr L = _
      rw [Inox.Input.mkOr, hL]
      rfl
    simp only [List.map_cons] at hn ⊢
    rw [hor _ hn]
    refine hite _ rfl ?_
    rw [fevalA]
    exact eval_or (c := c) hE hA hk (.cons h1 (.cons h2 hs))

/-- A singleton bag evaluates to the entries that its pair sets in the empty bag. -/
theorem eval_single (hE : KeyEq O P K E) (hA : KeyAll O P K E) {k v : Expr} {x : Value} {n : Int}
    (hk : KeyEval A G O P fuel env K k x) (hv : fevalA A G O P fuel env v = .Ok (.IntV n))
    (T : Ty) : fevalA A G O P fuel env (.FiniteBag [.ExprPair k v] T) =
      .Ok (.BagV (O.resolve (env_types env) T) (Bags.set E [] x n)) := by
  rw [fevalA, feval_bag_entriesA.eq_def]
  simp only
  rw [hk.1]
  simp only
  rw [feval_intA, hv]
  simp only
  rw [bag_set_eq hE hA (xs := []) (K := K) trivial hk.2.1]
  simp only
  rw [feval_bag_entriesA.eq_def]

/-- A union with a singleton bag evaluates to the sum of their entries. -/
theorem eval_union (hO : O.Sound) (hE : KeyEq O P K E) (hA : KeyAll O P K E) {b k v : Expr} {x : Value} {n : Int}
    {T : Ty} {acc : List BagEntry} (hacc : Canon E K acc)
    (hb : fevalA A G O P fuel env b = .Ok (.BagV T acc))
    (hk : KeyEval A G O P fuel env K k x) (hv : fevalA A G O P fuel env v = .Ok (.IntV n)) :
    fevalA A G O P fuel env ((readOps c).union b ((readOps c).single k v)) =
      .Ok (.BagV T (addAll E acc (Bags.set E [] x n))) := by
  show fevalA A G O P fuel env (.BagUnion b (.FiniteBag [.ExprPair k v] (bagElemTy c))) = _
  rw [fevalA, feval_bagA, hb]
  simp only
  rw [feval_bagA, eval_single hE hA hk hv]
  simp only [bag_entries]
  rw [bag_add_all_eq hO hE hA hacc (canon_set hE (xs := []) (K := K) trivial hk.2.1 n)]
  rfl

theorem keys_of : ∀ {steps : List (List Expr × Expr × Expr)} {vals : List (List Value × Value × Int)},
    Rel2 (StepEval A G O P fuel env K) steps vals → ∀ y ∈ vals.map (·.2.1), K y
  | _, _, .nil, _, hy => absurd hy List.not_mem_nil
  | _, _, .cons h hs, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.2.1.2.1
    · exact keys_of hs y hy

/-- The unions of the steps, from a bag of the entries of `acc` but those of the keys of the steps,
evaluate to the entries that the pairs of the steps set in `acc`. -/
theorem eval_chain (hO : O.Sound) (hE : KeyEq O P K E) (hA : KeyAll O P K E) (T : Ty) :
    ∀ {steps : List (List Expr × Expr × Expr)} {vals : List (List Value × Value × Int)},
      Rel2 (StepEval A G O P fuel env K) steps vals → ChainOk E vals →
      ∀ {b : Expr} {acc : List BagEntry}, Canon E K acc →
      fevalA A G O P fuel env b = .Ok (.BagV T (without E (vals.map (·.2.1)) acc)) →
      fevalA A G O P fuel env (chainFrom (readOps c) b steps) = .Ok (.BagV T (setAll E acc vals))
  | _, _, .nil, _, b, acc, _, hb => by
    simpa [chainFrom, setAll, without_nil] using hb
  | (cs, k, v) :: steps, (ys, x, n) :: vals, .cons ⟨hcs, hk, hv⟩ hs, ⟨hc, hok⟩, b, acc, hacc,
      hb => by
    simp only at hcs hk hv hc
    simp only [chainFrom, setAll]
    refine eval_chain hO hE hA T hs hok (canon_set hE hacc hk.2.1 n) ?_
    simp only [List.map_cons] at hb
    have hcan : Canon E K (without E (x :: vals.map (·.2.1)) acc) := canon_filter hacc _
    rw [eval_step hE hA hk hcs hb (eval_union hO hE hA hcan hb hk hv), hc,
      without_set hE hacc hk.2.1 _ n]
    by_cases hl : ((vals.map (·.2.1)).any fun y => E y x) = true
    · simp [hl]
    · have habs := without_absent (E := E) hE hacc hk.2.1 (vals.map (·.2.1))
      simp only [hl, Bool.false_eq_true, ite_false, and_true]
      simp only [Bags.set, remove]
      by_cases hn : 0 < n
      · simp only [hn, ite_true, addAll, mult_absent habs, Int.zero_add, List.singleton_append]
        rw [Bags.set, ite_eq_left hn, remove_absent habs]
      · simp only [hn, ite_false, addAll, List.nil_append]

/-- The entries of a bag of the pairs of the steps. -/
theorem eval_entries (hE : KeyEq O P K E) (hA : KeyAll O P K E) :
    ∀ {steps : List (List Expr × Expr × Expr)} {vals : List (List Value × Value × Int)},
      Rel2 (StepEval A G O P fuel env K) steps vals → ∀ {acc : List BagEntry}, Canon E K acc →
      feval_bag_entriesA A G O P fuel env acc (steps.map fun s => .ExprPair s.2.1 s.2.2) =
        .Ok (setAll E acc vals)
  | _, _, .nil, _, _ => by rw [List.map_nil, feval_bag_entriesA.eq_def]; rfl
  | (_, k, v) :: _, (_, x, n) :: _, .cons ⟨_, hk, hv⟩ hs, acc, hacc => by
    rw [List.map_cons, feval_bag_entriesA.eq_def]
    simp only
    rw [hk.1]
    simp only
    rw [feval_intA, hv]
    simp only
    rw [bag_set_eq hE hA hacc hk.2.1]
    simp only
    exact eval_entries hE hA hs (canon_set hE hacc hk.2.1 n)

/-- **The unions of the steps have the value of the bag of their pairs**: where the keys of the
steps, and those that their conditions compare them with, evaluate to elements on which the
equality of the program is an equivalence `E` with any fuel (`KeyAll`), and aren't propositions as the reader tells them,
where their values evaluate to integers, and where the condition of each step finds a key equal to
its own exactly when one of the later keys is (`ChainOk`). -/
theorem chain_value (hO : O.Sound) (hE : KeyEq O P K E) (hA : KeyAll O P K E) (T : Ty)
    {steps : List (List Expr × Expr × Expr)} {vals : List (List Value × Value × Int)}
    (hs : Rel2 (StepEval A G O P fuel env K) steps vals) (hok : ChainOk E vals) :
    fevalA A G O P fuel env (chainFrom (readOps c) (.FiniteBag [] T) steps) =
      fevalA A G O P fuel env (.FiniteBag (steps.map fun s => .ExprPair s.2.1 s.2.2) T) := by
  have hb : fevalA A G O P fuel env (.FiniteBag [] T) =
      .Ok (.BagV (O.resolve (env_types env) T) (without E (vals.map (·.2.1)) [])) := by
    rw [fevalA, feval_bag_entriesA.eq_def]; rfl
  rw [eval_chain hO hE hA _ hs hok (show Canon E K [] from trivial) hb]
  symm
  rw [fevalA, eval_entries hE hA hs (show Canon E K [] from trivial)]

theorem chainSteps_map {α β : Type} (g : α → α → β) : ∀ (xs : List (List Bool × α × α)),
    (chainSteps xs).map (fun s => g s.2.1 s.2.2) = xs.map fun x => g x.2.1 x.2.2
  | [] => rfl
  | (_, _, _) :: xs => by simp only [chainSteps, List.map_cons, chainSteps_map g xs]

/-- The unions of `unionsFrom` have the value of the bag of their pairs (`chain_value`), the keys
that each condition compares with being the later keys of its mask (`chainSteps`). -/
theorem unions_value (hO : O.Sound) (hE : KeyEq O P K E) (hA : KeyAll O P K E) (T : Ty)
    {xs : List (List Bool × Expr × Expr)} {vals : List (List Value × Value × Int)}
    (hs : Rel2 (StepEval A G O P fuel env K) (chainSteps xs) vals) (hok : ChainOk E vals) :
    fevalA A G O P fuel env (unionsFrom (readOps c) (.FiniteBag [] T) xs) =
      fevalA A G O P fuel env (.FiniteBag (xs.map fun x => .ExprPair x.2.1 x.2.2) T) := by
  rw [unionsFrom_eq_chainFrom, ← chainSteps_map ExprPair.ExprPair, chain_value hO hE hA T hs hok]

end Eval

/-! ## What the unions read back as

Where the reader reads the print of unions of the steps as the bag of their pairs, the read-back
form of the unions (`readBack`) is that bag, of the read-back forms of the keys and the values
(`readBack_chain`): each step reads back as a union or a conditional that adds the read-back pair
(`chainStep_readBack`), and the bag of the pairs is found in what it reads back as (`rbPairs`). -/

section ReadBack
variable (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx)

theorem readBack_single (k v : Expr) :
    readBack N c (.FiniteBag [.ExprPair k v] (bagElemTy c)) =
      .FiniteBag [.ExprPair (readBack N c k) (readBack N c v)] (bagElemTy c) := by
  simp only [readBack, readBackPairs]

theorem readBack_mkIte (i a b : Expr) :
    readBack N c (Inox.Input.mkIte i a b) = flatBag N (Inox.Input.mkIte i a b)
      (Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b)) := by
  have h1 : ∀ e, (e = .IfExpr i a b ∨ e = .PropIf i a b) → readBack N c e =
      flatBag N e (Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b)) := by
    rintro e (rfl | rfl) <;> rfl
  apply h1
  unfold Inox.Input.mkIte
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A step of the unions reads back as a union or a conditional whose bag of pairs is that of the
bag that it adds to, with the read-back pair of the step. -/
theorem chainStep_readBack {bag k v : Expr} {cs : List Expr} {T : Ty} {qs : List ExprPair}
    (h : rbPairs (readBack N c bag) = some (T, qs)) :
    ∃ r, readBack N c (chainStep (readOps c) bag k v cs) =
        flatBag N (chainStep (readOps c) bag k v cs) r ∧
      rbPairs r = some (T, qs ++ [.ExprPair (readBack N c k) (readBack N c v)]) := by
  have hadd : readBack N c (.BagUnion bag (.FiniteBag [.ExprPair k v] (bagElemTy c))) =
      flatBag N (.BagUnion bag (.FiniteBag [.ExprPair k v] (bagElemTy c)))
        (.BagUnion (readBack N c bag)
          (.FiniteBag [.ExprPair (readBack N c k) (readBack N c v)] (bagElemTy c))) := by
    show flatBag _ _ (.BagUnion _ _) = _
    rw [readBack_single]
  have hr : rbPairs (.BagUnion (readBack N c bag)
      (.FiniteBag [.ExprPair (readBack N c k) (readBack N c v)] (bagElemTy c))) =
      some (T, qs ++ [.ExprPair (readBack N c k) (readBack N c v)]) := by
    simp [rbPairs, h]
  have hla := lastPair_flatBag (N := N)
    (e := .BagUnion bag (.FiniteBag [.ExprPair k v] (bagElemTy c))) hr rfl
  rw [← hadd] at hla
  unfold chainStep
  split
  · exact ⟨_, hadd, hr⟩
  · exact ⟨_, readBack_mkIte N c _ _ _, by rw [rbPairs_mkIte]; simp [h, readOps, hla]⟩
  · exact ⟨_, readBack_mkIte N c _ _ _, by rw [rbPairs_mkIte]; simp [h, readOps, hla]⟩

theorem chainFrom_append {α : Type} (o : UnionOps α) : ∀ (bag : α) (xs ys : List (List α × α × α)),
    chainFrom o bag (xs ++ ys) = chainFrom o (chainFrom o bag xs) ys
  | _, [], _ => rfl
  | _, (_, _, _) :: xs, ys => chainFrom_append o _ xs ys

/-- The pair of a step, read back. -/
def rbPair (s : List Expr × Expr × Expr) : ExprPair :=
  .ExprPair (readBack N c s.2.1) (readBack N c s.2.2)

theorem rbPairs_chain : ∀ (steps : List (List Expr × Expr × Expr)) (bag : Expr) (T : Ty)
    (qs : List ExprPair), rbPairs (readBack N c bag) = some (T, qs) →
    rbPairs (readBack N c (chainFrom (readOps c) bag steps)) =
      some (T, qs ++ steps.map (rbPair N c))
  | [], _, _, _, h => by simpa [chainFrom] using h
  | (cs, k, v) :: steps, bag, T, qs, h => by
    obtain ⟨r, hr, hp⟩ := chainStep_readBack N c (k := k) (v := v) (cs := cs) h
    have := rbPairs_chain steps _ T _ (by rw [hr]; exact rbPairs_flatBag hp)
    simpa [chainFrom, rbPair] using this

/-- **The unions read back as the bag of their pairs**, where the reader reads their print as the
bag (`bagChain`). -/
theorem readBack_chain {T : Ty} {steps : List (List Expr × Expr × Expr)} {s : Logos.Sexp}
    {x : Logos.Sexp × List (Logos.Sexp × Logos.Sexp)}
    (hp : printExpr N (chainFrom (readOps c) (.FiniteBag [] T) steps) = some s)
    (hch : Inox.Input.bagChain s = some x) :
    readBack N c (chainFrom (readOps c) (.FiniteBag [] T) steps) =
      .FiniteBag (steps.map (rbPair N c)) T := by
  have h0 : rbPairs (readBack N c (.FiniteBag [] T)) = some (T, []) := rfl
  rcases List.eq_nil_or_concat steps with rfl | ⟨init, ⟨cs, k, v⟩, rfl⟩
  · rfl
  · rw [List.concat_eq_append, chainFrom_append] at hp ⊢
    obtain ⟨r, hr, hpr⟩ := chainStep_readBack N c (k := k) (v := v) (cs := cs)
      (rbPairs_chain N c init _ T [] h0)
    simp only [chainFrom] at hp ⊢
    rw [hr, flatBag_some hp hch hpr]
    simp [rbPair]

end ReadBack

end Inox.InputBagValue
