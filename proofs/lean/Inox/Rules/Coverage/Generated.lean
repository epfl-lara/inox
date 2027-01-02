/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Templates
public import Inox.Rules.Coverage.Chains
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

/-!
# The clauses that the template generator makes of the connectives, by their meanings

`Role` (`Instance.lean`) names the clauses of an instance by role, with the meanings of their
symbols in place, and premises (`Lits`) on what the literals of the guards make known. This
module states the clauses that the generator (`TemplateGenerator.mkExprClauses`) makes of the
connectives of an expression, `and`, `or` and `if-expr`, and of its local definitions (`let`, the
paths), as they read once the meanings of the `where` of the template are in place, and proves that
each has its role, from the literals of its guard alone.

The generator gives an expression `e` the symbol `e` with meaning `e`, and each path the blocker
`b` with meaning the conjunction of the path before it with the condition. With the meanings in
place:

* `if-expr`, `(ite c a b)` under the path `p`: `then` is `(=> (and p c) (= (ite c a b) a))` and
  `else` is `(=> (and p c') (= (ite c a b) b))`, where `c'` is the negation of `c` as the
  lowering states it (`(not c)` or the opposite comparison); `then-path` and `else-path` define the
  blockers, `(= g g)`.
* `and`, `(and x1 (and x2 … xn))` under `p`: the path of `xk` is `bk = (and b(k-1) xk)`;
  `last` is `(=> b(n-1) (= e xn))`, `short-circuit` is `(=> b(k-1) (=> (not bk) (not e)))`, and
  `path` defines `bk`. `or` is the same with the negations of the operands in the paths, and
  `(=> b(k-1) (=> (not bk) e))`.
* `let definition`, `(=> p (= v e))` with the meaning `e` of `v`: `(=> p (= e e))`.

What the theorems need of the literals is named, as in `Instance.lean`:

* `Consistent K`: no term has two values among the literals. A guard whose literals give a
  term both values holds in no model, so that its clauses hold; the checker reads the first.
* `GapUnknown K ts`: the literals give no value to the compound terms `ts` that the reduction goes
  through.
* `red K x = x`, of an operand whose negation a short circuit makes known: the reduction leaves it
  as it is, so that the literal of its negation is that of the operand.
* The Boolean typing of the clauses and of the reductions of the operands.
-/

@[expose] public section

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

set_option linter.internalConstructors false

/-! ## What the literals of a guard make known -/

/-- No term has two values among the literals `K`. -/
def Consistent (K : List (SmtTerm × Bool)) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, p.1 = q.1 → p.2 = q.2

theorem known_of_consistent {K : List (SmtTerm × Bool)} {t : SmtTerm} {b : Bool}
    (hK : Consistent K) (h : (t, b) ∈ K) : Inox.known K t = some b := by
  induction K with
  | nil => cases h
  | cons p ps ih =>
    unfold Inox.known
    by_cases heq : p.1 = t
    · rw [ite_eq_left heq, hK p List.mem_cons_self (t, b) h heq]
    · rw [ite_eq_right heq]
      rcases List.mem_cons.mp h with rfl | h'
      · exact absurd rfl heq
      · exact ih (fun p hp q hq => hK p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)) h'

/-- A term that consistent literals give a value reduces to it. -/
theorem red_of_mem {K : List (SmtTerm × Bool)} {t : SmtTerm} {b : Bool}
    (hK : Consistent K) (h : (t, b) ∈ K) : red K t = .Boolean b :=
  red_of_known (known_of_consistent hK h)

theorem mem_under_of_lits {K : List (SmtTerm × Bool)} {l : SmtTerm} {p : SmtTerm × Bool}
    (h : p ∈ lits l true) : p ∈ under K l := by
  simp only [under, withUnits, List.mem_append]
  exact Or.inr (Or.inl (Or.inr h))

theorem mem_under_of_red_lits {K : List (SmtTerm × Bool)} {l : SmtTerm} {p : SmtTerm × Bool}
    (h : p ∈ lits (red K l) true) : p ∈ under K l := by
  simp only [under, withUnits, List.mem_append]
  exact Or.inr (Or.inl (Or.inl h))

theorem mem_under_of_mem {K : List (SmtTerm × Bool)} {l : SmtTerm} {p : SmtTerm × Bool}
    (h : p ∈ K) : p ∈ under K l := by
  simp only [under, withUnits, List.mem_append]
  exact Or.inr (Or.inr h)

theorem mem_lits_not {x : SmtTerm} {b : Bool} {p : SmtTerm × Bool} (h : p ∈ lits x (!b)) :
    p ∈ lits (.not x) b := by
  unfold lits
  exact List.mem_cons_of_mem _ h

/-- The literals that a guard makes known: those of its operands, through its conjunctions,
under the literals before it. A path `(and (and p x1) x2)` makes its conditions known. -/
inductive Makes : SmtTerm → SmtTerm × Bool → Prop
  | self {g : SmtTerm} : Makes g (g, true)
  | andL {x y : SmtTerm} {p : SmtTerm × Bool} : Makes x p → Makes (.and x y) p
  | andR {x y : SmtTerm} {p : SmtTerm × Bool} : Makes y p → Makes (.and x y) p
  /-- the negation of a comparison as the lowering states it: `(> x y)` for `(not (<= x y))` -/
  | gt {x y : SmtTerm} : Makes (.gt x y) (.leq x y, false)
  | geq {x y : SmtTerm} : Makes (.geq x y) (.lt x y, false)
  | lt {x y : SmtTerm} : Makes (.lt x y) (.geq x y, false)
  | leq {x y : SmtTerm} : Makes (.leq x y) (.gt x y, false)
  /-- a negation makes its operand false -/
  | not {x : SmtTerm} : Makes (.not x) (x, false)

theorem Makes.mem : ∀ {g : SmtTerm} {p : SmtTerm × Bool}, Makes g p → p ∈ lits g true
  | _, _, .self => mem_lits_self _ _
  | _, _, .andL h => mem_lits_and_left h.mem
  | _, _, .andR h => mem_lits_and_right h.mem
  | _, _, .gt => by unfold lits; simp
  | _, _, .geq => by unfold lits; simp
  | _, _, .lt => by unfold lits; simp
  | _, _, .leq => by unfold lits; simp
  | _, _, .not => by
      unfold lits
      refine List.mem_cons_of_mem _ ?_
      exact mem_lits_self _ _

/-- What a guard makes known reduces to its value under the literals of the guard, where they
are consistent. -/
theorem red_under_of_makes {K : List (SmtTerm × Bool)} {g t : SmtTerm} {b : Bool}
    (hK : Consistent (under K g)) (h : Makes g (t, b)) : red (under K g) t = .Boolean b :=
  red_of_mem hK (mem_under_of_lits h.mem)

/-! ## Reductions of the connectives -/

theorem orR_false_left {y : SmtTerm} (hy : __smtx_typeof y = .Bool) :
    orR (.Boolean false) y = y := by
  unfold orR
  by_cases h : y = .Boolean true
  · subst h; simp [__smtx_typeof]
  · simp [h, hy]

theorem orR_true_left {y : SmtTerm} (hy : __smtx_typeof y = .Bool) :
    orR (.Boolean true) y = .Boolean true := by
  unfold orR; simp [hy]

theorem andR_false_left {y : SmtTerm} (hy : __smtx_typeof y = .Bool) :
    andR (.Boolean false) y = .Boolean false := by
  unfold andR; simp [hy]

theorem red_or_false_left {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hu : Inox.known K (.or x y) = none) (hx : red K x = .Boolean false)
    (hy : __smtx_typeof (red K y) = .Bool) : red K (.or x y) = red K y := by
  simp only [red, lookupOr, hu, hx, orR_false_left hy]

theorem red_or_true_left {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hu : Inox.known K (.or x y) = none) (hx : red K x = .Boolean true)
    (hy : __smtx_typeof (red K y) = .Bool) : red K (.or x y) = .Boolean true := by
  simp only [red, lookupOr, hu, hx, orR_true_left hy]

theorem red_and_false_left {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hu : Inox.known K (.and x y) = none) (hx : red K x = .Boolean false)
    (hy : __smtx_typeof (red K y) = .Bool) : red K (.and x y) = .Boolean false := by
  simp only [red, lookupOr, hu, hx, andR_false_left hy]

theorem red_not_of_false {K : List (SmtTerm × Bool)} {x : SmtTerm}
    (hu : Inox.known K (.not x) = none) (hx : red K x = .Boolean false) :
    red K (.not x) = .Boolean true := by
  simp only [red, lookupOr, hu, hx]; rfl

theorem orR_false_right {x : SmtTerm} (hx : __smtx_typeof x = .Bool) :
    orR x (.Boolean false) = x := by
  unfold orR
  by_cases h1 : x = .Boolean true
  · subst h1; simp [__smtx_typeof]
  by_cases h2 : x = .Boolean false
  · subst h2; simp [__smtx_typeof]
  · simp [h1, h2, hx]

theorem red_or_false_right {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hu : Inox.known K (.or x y) = none) (hy : red K y = .Boolean false)
    (hx : __smtx_typeof (red K x) = .Bool) : red K (.or x y) = red K x := by
  simp only [red, lookupOr, hu, hy, orR_false_right hx]

/-- A chain of conjunctions `(and x1 (and x2 … y))` reduces as `y` where the operands before it
reduce to true, also where the lowering ends the chain with `true`, `(and y true)`. -/
inductive AndTo (K : List (SmtTerm × Bool)) : SmtTerm → SmtTerm → Prop
  | refl {y : SmtTerm} : AndTo K y y
  | last {y e : SmtTerm} : Inox.known K (.and y e) = none → red K e = .Boolean true →
      __smtx_typeof (red K y) = .Bool → AndTo K (.and y e) y
  | step {x e y : SmtTerm} : Inox.known K (.and x e) = none → red K x = .Boolean true →
      __smtx_typeof (red K e) = .Bool → AndTo K e y → AndTo K (.and x e) y

theorem AndTo.red {K : List (SmtTerm × Bool)} : ∀ {e y : SmtTerm}, AndTo K e y → red K e = red K y
  | _, _, .refl => rfl
  | _, _, .last hu he hy => red_and_true_right hu he hy
  | _, _, .step hu hx he h => by rw [red_and_true_left hu hx he, h.red]

/-- A chain of disjunctions `(or x1 (or x2 … y))` reduces as `y` where the operands before it
reduce to false, also where the lowering ends the chain with `false`, `(or y false)`. -/
inductive OrTo (K : List (SmtTerm × Bool)) : SmtTerm → SmtTerm → Prop
  | refl {y : SmtTerm} : OrTo K y y
  | last {y e : SmtTerm} : Inox.known K (.or y e) = none → red K e = .Boolean false →
      __smtx_typeof (red K y) = .Bool → OrTo K (.or y e) y
  | step {x e y : SmtTerm} : Inox.known K (.or x e) = none → red K x = .Boolean false →
      __smtx_typeof (red K e) = .Bool → OrTo K e y → OrTo K (.or x e) y

theorem OrTo.red {K : List (SmtTerm × Bool)} : ∀ {e y : SmtTerm}, OrTo K e y → red K e = red K y
  | _, _, .refl => rfl
  | _, _, .last hu he hy => red_or_false_right hu he hy
  | _, _, .step hu hx he h => by rw [red_or_false_left hu hx he, h.red]

/-- A conjunction reduces to false where an operand reduces to false and those before it to
true. -/
theorem red_andTo_false {K : List (SmtTerm × Bool)} {e x y : SmtTerm} (h : AndTo K e (.and x y))
    (hu : Inox.known K (.and x y) = none) (hx : red K x = .Boolean false)
    (hy : __smtx_typeof (red K y) = .Bool) : red K e = .Boolean false := by
  rw [h.red, red_and_false_left hu hx hy]

/-- A disjunction reduces to true where an operand reduces to true and those before it to
false. -/
theorem red_orTo_true {K : List (SmtTerm × Bool)} {e x y : SmtTerm} (h : OrTo K e (.or x y))
    (hu : Inox.known K (.or x y) = none) (hx : red K x = .Boolean true)
    (hy : __smtx_typeof (red K y) = .Bool) : red K e = .Boolean true := by
  rw [h.red, red_or_true_left hu hx hy]

/-! ## What the roles read of the literals

A role reads a few terms under the literals of its guard: the condition of a conditional, the
operand of a conjunction that a short circuit makes false. That the literals give them their values
is what the theorems below assume (`Inox.known _ t = some b`): the first literal of the term is the
one that the guard implies. It follows where the guard makes the term known and the literals are
consistent (`known_under_of_makes`), or where the guard's negation makes it known
(`known_short_of_consistent`). -/

theorem known_under_of_makes {K : List (SmtTerm × Bool)} {g t : SmtTerm} {b : Bool}
    (hK : Consistent (under K g)) (h : Makes g (t, b)) : Inox.known (under K g) t = some b :=
  known_of_consistent hK (mem_under_of_lits h.mem)

/-- The negation of a term that reduces to a term that is no literal is the negation of that
term. -/
theorem red_not_of_red {K : List (SmtTerm × Bool)} {t x : SmtTerm}
    (hu : Inox.known K (.not t) = none) (ht : red K t = x) (hx : ∀ b, x ≠ .Boolean b) :
    red K (.not t) = .not x := by
  simp only [red, lookupOr, hu]
  rw [ht]
  cases x <;> first | exact absurd rfl (hx _) | rfl

/-- Under the guard `g`, where it is true, the negation of the path `(and g x)` makes the literals
of `x` being false known, where the reduction leaves `x` as it is. -/
theorem lits_false_under_short {K : List (SmtTerm × Bool)} {g x : SmtTerm}
    (hK : Consistent (under K g)) (hu : GapUnknown (under K g) [.and g x, .not (.and g x)])
    (hx : red (under K g) x = x) (hxb : ∀ b, x ≠ .Boolean b) (hxt : __smtx_typeof x = .Bool)
    {p : SmtTerm × Bool} (hp : p ∈ lits x false) :
    p ∈ under (under K g) (.not (.and g x)) := by
  have hg : red (under K g) g = .Boolean true := red_of_mem hK (mem_under_of_lits (mem_lits_self _ _))
  have han : red (under K g) (.and g x) = x := by
    rw [red_and_true_left (hu _ (by simp)) hg (by rw [hx]; exact hxt), hx]
  have hn : red (under K g) (.not (.and g x)) = .not x := red_not_of_red (hu _ (by simp)) han hxb
  refine mem_under_of_red_lits ?_
  rw [hn]
  exact mem_lits_not hp

/-- The operand `x` of the path `(and g x)` is false under its negation, where the literals are
consistent. -/
theorem known_short_of_consistent {K : List (SmtTerm × Bool)} {g x : SmtTerm}
    (hK : Consistent (under K g)) (hK' : Consistent (under (under K g) (.not (.and g x))))
    (hu : GapUnknown (under K g) [.and g x, .not (.and g x)])
    (hx : red (under K g) x = x) (hxb : ∀ b, x ≠ .Boolean b) (hxt : __smtx_typeof x = .Bool) :
    Inox.known (under (under K g) (.not (.and g x))) x = some false :=
  known_of_consistent hK' (lits_false_under_short hK hu hx hxb hxt (mem_lits_self _ _))


/-! ## The roles of the clauses of the connectives

A clause is guarded by a path `g`, a conjunction, or a disjunction of paths where the generator
merges calls. Each operand of the guard (`orLeaves g`) that the base literals refute, as the
blocker of an instance that they refute, has nothing to show; under the others, the role reads the
literals that the operand makes known. -/

section Roles

variable {K : List (SmtTerm × Bool)}

/-- What a clause under the guard `g` needs: each operand of `g` is refuted by the literals, or
`P` holds of those that it makes known. -/
def Guarded (K : List (SmtTerm × Bool)) (g : SmtTerm) (P : List (SmtTerm × Bool) → Prop) : Prop :=
  ∀ l ∈ orLeaves g, red K l = .Boolean false ∨ P (under K l)

theorem Guarded.lits {g : SmtTerm} {P : List (SmtTerm × Bool) → Prop} (h : Guarded K g P) :
    Lits K g P :=
  fun l hl hf => (h l hl).resolve_left hf

theorem Guarded.mono {g : SmtTerm} {P Q : List (SmtTerm × Bool) → Prop} (h : Guarded K g P)
    (hPQ : ∀ K', P K' → Q K') : Guarded K g Q :=
  fun l hl => (h l hl).imp_right (hPQ _)

/-- **`if-expr then`**: `(=> g (= (ite c a b) e))`, where the guard makes the condition true and
`e` is the then branch up to the reduction. -/
theorem role_then {g c a b e : SmtTerm}
    (hg : __smtx_typeof g = .Bool) (he : __smtx_typeof (.eq (.ite c a b) e) = .Bool)
    (h : Guarded K g fun K' => Inox.known K' c = some true ∧
      GapUnknown K' [.eq (.ite c a b) e, .ite c a b] ∧ red K' a = red K' e) :
    Role K (.imp g (.eq (.ite c a b) e)) :=
  .definitionRed hg he (Guarded.lits (h.mono fun _ ⟨hc, hu, ha⟩ =>
    ⟨fun t ht => hu t (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ht))),
      by rw [red_ite_true (hu _ (by simp)) (red_of_known hc), ha]⟩))

/-- **`if-expr else`**: `(=> g (= (ite c a b) e))`, where the guard makes the condition false and
`e` is the else branch up to the reduction. -/
theorem role_else {g c a b e : SmtTerm}
    (hg : __smtx_typeof g = .Bool) (he : __smtx_typeof (.eq (.ite c a b) e) = .Bool)
    (h : Guarded K g fun K' => Inox.known K' c = some false ∧
      GapUnknown K' [.eq (.ite c a b) e, .ite c a b] ∧ red K' b = red K' e) :
    Role K (.imp g (.eq (.ite c a b) e)) :=
  .definitionRed hg he (Guarded.lits (h.mono fun _ ⟨hc, hu, hb⟩ =>
    ⟨fun t ht => hu t (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ht))),
      by rw [red_ite_false (hu _ (by simp)) (red_of_known hc), hb]⟩))

/-- **`and last`**, **`or last`**: `(=> g (= e y))`, where `e` reduces as its last operand `y`
under the literals of the guard. -/
theorem role_last {g e y : SmtTerm}
    (hg : __smtx_typeof g = .Bool) (he : __smtx_typeof (.eq e y) = .Bool)
    (h : Guarded K g fun K' => GapUnknown K' [.eq e y] ∧ (AndTo K' e y ∨ OrTo K' e y)) :
    Role K (.imp g (.eq e y)) :=
  .definitionRed hg he (Guarded.lits (h.mono fun _ ⟨hu, hto⟩ =>
    ⟨hu, hto.elim AndTo.red OrTo.red⟩))

/-- **A definition up to the reduction**, `(=> g (= x y))` whose sides reduce to the same term
under the literals of the guard, as the `then` and `else` of a conditional (`role_then`,
`role_else`) and the `last` of a chain (`role_last`) do, and the definitions of merged calls. -/
theorem role_reduces {g x y : SmtTerm}
    (hg : __smtx_typeof g = .Bool) (he : __smtx_typeof (.eq x y) = .Bool)
    (h : Guarded K g fun K' => GapUnknown K' [.eq x y] ∧ red K' x = red K' y) :
    Role K (.imp g (.eq x y)) :=
  .definitionRed hg he h.lits

/-- **`failure`** of a selector, an assumption, a division, an error: the failure literal
`(and g (and (not c) true))` is `(not c)` under its path `g`. -/
theorem role_failure {g c : SmtTerm} (hg : __smtx_typeof g = .Bool)
    (he : __smtx_typeof (.eq (.and g (.and (.not c) (.Boolean true))) (.not c)) = .Bool)
    (h : Guarded K g fun K' => FailOk K' g c) :
    Role K (.imp g (.eq (.and g (.and (.not c) (.Boolean true))) (.not c))) :=
  .failure hg he h.lits

/-- **`holds`**: `(=> g m)`, whose conclusion reduces to true under the literals of the guard, as
`failure-path`, the `guarded` typings of sets and the `rank` of a call do. -/
theorem role_holds {g m : SmtTerm} (hg : __smtx_typeof g = .Bool) (hm : __smtx_typeof m = .Bool)
    (hmi : ∀ a q, m ≠ .imp a q) (h : Guarded K g fun K' => red K' m = .Boolean true) :
    Role K (.imp g m) :=
  .holds hg hm hmi h.lits

/-- **`holds`** of a conclusion `true`, as the typing of a value of a type without refinement. -/
theorem role_holds_true {g : SmtTerm} (hg : __smtx_typeof g = .Bool)
    (h : Guarded K g fun K' => Inox.known K' (.Boolean true) ≠ some false) :
    Role K (.imp g (.Boolean true)) :=
  role_holds hg (by simp [__smtx_typeof]) (fun _ _ e => by cases e) (h.mono fun _ => red_true)

/-- **The definitions**: `then-path`, `else-path`, `and path`, `or path`, `(= g g)`. -/
theorem role_path (g : SmtTerm) : Role K (.eq g g) := .definition

/-- **`let definition`**, `(=> p (= e e))`. -/
theorem role_let {p e : SmtTerm} (hp : __smtx_typeof p = .Bool)
    (he : __smtx_typeof (.eq e e) = .Bool) : Role K (.imp p (.eq e e)) :=
  .definitionGuarded hp he

/-! ### Short circuits

The `short-circuit` clause of the operand `xk` of a conjunction is `(=> g (=> (not n) (not e)))`,
where `g` is the path before `xk` and `n = (and g xk)` the path after it, or `g` where the
generator drops an operand `true`. Under `g`, the negation of `n` makes `xk` false. Of a
disjunction it is `(=> g (=> (not n) e))`, where `n = (and g xk')` and `xk'` is the negation of `xk`
as the lowering states it, which `(not n)` makes false, so that `xk` is true. Where the negation of
`n` is false under `g`, as where `n` is `g`, there is nothing to show. -/

/-- What a short circuit of a conjunction needs under the negation of the next path: its operand
`x` is false there, and `e` reduces as the conjunction `(and x z)` of `x` with what follows it. -/
def AndShort (K : List (SmtTerm × Bool)) (e : SmtTerm) : Prop :=
  ∃ x z, Inox.known K x = some false ∧ GapUnknown K [.not e, .and x z] ∧ AndTo K e (.and x z) ∧
    __smtx_typeof (red K z) = .Bool

/-- What a short circuit of a disjunction needs under the negation of the next path: its operand
`x` is true there, being known or the negation of a term that is known false, and `e` reduces as the
disjunction `(or x z)`. -/
def OrShort (K : List (SmtTerm × Bool)) (e : SmtTerm) : Prop :=
  ∃ x z, (Inox.known K x = some true ∨
      ∃ x', x = .not x' ∧ Inox.known K x = none ∧ Inox.known K x' = some false) ∧
    GapUnknown K [.or x z] ∧ OrTo K e (.or x z) ∧ __smtx_typeof (red K z) = .Bool

/-- `(not n)` is one operand, which the literals refute or under which `P` holds. -/
theorem not_guarded {K : List (SmtTerm × Bool)} {n : SmtTerm} {P : List (SmtTerm × Bool) → Prop}
    (h : red K (.not n) = .Boolean false ∨ P (under K (.not n))) : Guarded K (.not n) P := by
  intro l hl
  have hle : l = .not n := by simpa [orLeaves] using hl
  rw [hle]
  exact h

/-- **`and short-circuit`**: `(=> g (=> (not n) (not e)))`. -/
theorem role_and_short {g n e : SmtTerm}
    (hg : __smtx_typeof g = .Bool) (hi : __smtx_typeof (.imp (.not n) (.not e)) = .Bool)
    (hnt : __smtx_typeof (.not n) = .Bool) (het : __smtx_typeof (.not e) = .Bool)
    (h : Guarded K g fun K' => red K' (.not n) = .Boolean false ∨ AndShort (under K' (.not n)) e) :
    Role K (.imp g (.imp (.not n) (.not e))) :=
  .shortCircuit hg hi hnt het (Guarded.lits (h.mono fun _ h' => Guarded.lits (not_guarded
    (h'.imp_right fun ⟨_, _, hx, hu, hto, hz⟩ => red_not_of_false (hu _ (by simp))
      (red_andTo_false hto (hu _ (by simp)) (red_of_known hx) hz)))))

/-- **A short circuit up to the reduction**, `(=> g (=> (not n) m))` whose conclusion reduces to
true under the literals of the negation of the next path, as those of disjunctions do
(`role_or_short`). -/
theorem role_short {g n m : SmtTerm}
    (hg : __smtx_typeof g = .Bool) (hi : __smtx_typeof (.imp (.not n) m) = .Bool)
    (hnt : __smtx_typeof (.not n) = .Bool) (hmt : __smtx_typeof m = .Bool)
    (hmi : ∀ a q, m ≠ .imp a q)
    (h : Guarded K g fun K' => red K' (.not n) = .Boolean false ∨
      red (under K' (.not n)) m = .Boolean true) :
    Role K (.imp g (.imp (.not n) m)) :=
  .nested hg hi fun l hl hf => .holds hnt hmt hmi (Guarded.lits (not_guarded ((h l hl).resolve_left hf)))

/-- **`or short-circuit`**: `(=> g (=> (not n) e))`. -/
theorem role_or_short {g n e : SmtTerm}
    (hg : __smtx_typeof g = .Bool) (hi : __smtx_typeof (.imp (.not n) e) = .Bool)
    (hnt : __smtx_typeof (.not n) = .Bool) (het : __smtx_typeof e = .Bool)
    (hei : ∀ a q, e ≠ .imp a q)
    (h : Guarded K g fun K' => red K' (.not n) = .Boolean false ∨ OrShort (under K' (.not n)) e) :
    Role K (.imp g (.imp (.not n) e)) :=
  role_short hg hi hnt het hei (h.mono fun K' h' => h'.imp_right fun ⟨x, z, hx, hu, hto, hz⟩ => by
    have hxt : red (under K' (.not n)) x = .Boolean true := by
      rcases hx with hx | ⟨x', rfl, hn, hx'⟩
      · exact red_of_known hx
      · exact red_not_of_false hn (red_of_known hx')
    exact red_orTo_true hto (hu _ (by simp)) hxt hz)

end Roles

/-! ## The clauses of the templates, and their coverage -/

/-- The clauses that the generator makes of the connectives, the failures, the typings and the
local definitions of an expression, with the meanings of their symbols in place, under the
literals `K`, with what their roles read of the literals of their guards. -/
inductive GenClause : List (SmtTerm × Bool) → SmtTerm → Prop
  /-- `then-path`, `else-path`, `and path`, `or path`: the definition of a blocker -/
  | path {K : List (SmtTerm × Bool)} {g : SmtTerm} : GenClause K (.eq g g)
  /-- `let definition`, and the other guarded definitions -/
  | define {K : List (SmtTerm × Bool)} {p e : SmtTerm} : __smtx_typeof p = .Bool →
      __smtx_typeof (.eq e e) = .Bool → GenClause K (.imp p (.eq e e))
  /-- `if-expr then` -/
  | ifThen {K : List (SmtTerm × Bool)} {g c a b e : SmtTerm} :
      __smtx_typeof g = .Bool → __smtx_typeof (.eq (.ite c a b) e) = .Bool →
      Guarded K g (fun K' => Inox.known K' c = some true ∧
        GapUnknown K' [.eq (.ite c a b) e, .ite c a b] ∧ red K' a = red K' e) →
      GenClause K (.imp g (.eq (.ite c a b) e))
  /-- `if-expr else` -/
  | ifElse {K : List (SmtTerm × Bool)} {g c a b e : SmtTerm} :
      __smtx_typeof g = .Bool → __smtx_typeof (.eq (.ite c a b) e) = .Bool →
      Guarded K g (fun K' => Inox.known K' c = some false ∧
        GapUnknown K' [.eq (.ite c a b) e, .ite c a b] ∧ red K' b = red K' e) →
      GenClause K (.imp g (.eq (.ite c a b) e))
  /-- `and last`, `or last` -/
  | last {K : List (SmtTerm × Bool)} {g e y : SmtTerm} : __smtx_typeof g = .Bool →
      __smtx_typeof (.eq e y) = .Bool →
      Guarded K g (fun K' => GapUnknown K' [.eq e y] ∧ (AndTo K' e y ∨ OrTo K' e y)) →
      GenClause K (.imp g (.eq e y))
  /-- a definition up to the reduction, of which `ifThen`, `ifElse` and `last` are cases with the
  reasons spelled out: `merge-calls definition`, the `definition`s of the typings -/
  | reduces {K : List (SmtTerm × Bool)} {g x y : SmtTerm} : __smtx_typeof g = .Bool →
      __smtx_typeof (.eq x y) = .Bool →
      Guarded K g (fun K' => GapUnknown K' [.eq x y] ∧ red K' x = red K' y) →
      GenClause K (.imp g (.eq x y))
  /-- `failure` of a selector, an assumption, a division, an error -/
  | failure {K : List (SmtTerm × Bool)} {g c : SmtTerm} : __smtx_typeof g = .Bool →
      __smtx_typeof (.eq (.and g (.and (.not c) (.Boolean true))) (.not c)) = .Bool →
      Guarded K g (fun K' => FailOk K' g c) →
      GenClause K (.imp g (.eq (.and g (.and (.not c) (.Boolean true))) (.not c)))
  /-- `holds` of a conclusion that reduces to true under the guard: `failure-path`, `rank`, the
  `guarded` typings of sets, `typing holds` of a typing that the guard makes true -/
  | holds {K : List (SmtTerm × Bool)} {g m : SmtTerm} :
      __smtx_typeof g = .Bool → __smtx_typeof m = .Bool → (∀ a q, m ≠ .imp a q) →
      Guarded K g (fun K' => red K' m = .Boolean true) → GenClause K (.imp g m)
  /-- `and short-circuit` -/
  | andShort {K : List (SmtTerm × Bool)} {g n e : SmtTerm} :
      __smtx_typeof g = .Bool → __smtx_typeof (.imp (.not n) (.not e)) = .Bool →
      __smtx_typeof (.not n) = .Bool → __smtx_typeof (.not e) = .Bool →
      Guarded K g (fun K' => red K' (.not n) = .Boolean false ∨ AndShort (under K' (.not n)) e) →
      GenClause K (.imp g (.imp (.not n) (.not e)))
  /-- `or short-circuit` -/
  | orShort {K : List (SmtTerm × Bool)} {g n e : SmtTerm} :
      __smtx_typeof g = .Bool → __smtx_typeof (.imp (.not n) e) = .Bool →
      __smtx_typeof (.not n) = .Bool → __smtx_typeof e = .Bool → (∀ a q, e ≠ .imp a q) →
      Guarded K g (fun K' => red K' (.not n) = .Boolean false ∨ OrShort (under K' (.not n)) e) →
      GenClause K (.imp g (.imp (.not n) e))
  /-- a clause under a guard whose conclusion is a clause in turn, under the literals of each
  operand of the guard that the base literals don't refute: the short circuits up to the
  reduction, the `guarded` typings of constructors, the bodies of quantifiers -/
  | nested {K : List (SmtTerm × Bool)} {g φ : SmtTerm} :
      __smtx_typeof g = .Bool → __smtx_typeof φ = .Bool →
      (∀ l ∈ orLeaves g, red K l ≠ .Boolean false → GenClause (under K l) φ) →
      GenClause K (.imp g φ)

/-- **Every clause of the templates in `GenClause` has its role.** -/
theorem GenClause.role : ∀ {K : List (SmtTerm × Bool)} {φ : SmtTerm}, GenClause K φ → Role K φ
  | _, _, .path => role_path _
  | _, _, .define hp he => role_let hp he
  | _, _, .ifThen hg he h => role_then hg he h
  | _, _, .ifElse hg he h => role_else hg he h
  | _, _, .last hg he h => role_last hg he h
  | _, _, .reduces hg he h => role_reduces hg he h
  | _, _, .failure hg he h => role_failure hg he h
  | _, _, .holds hg hm hmi h => role_holds hg hm hmi h
  | _, _, .andShort hg hi hn he h => role_and_short hg hi hn he h
  | _, _, .orShort hg hi hn he hei h => role_or_short hg hi hn he hei h
  | _, _, .nested hg hφ h => .nested hg hφ fun l hl hf => (h l hl hf).role

/-- **Every clause of an instance in `GenClause` is covered**: the clause `c` of the instance with
the definitions `defs`, with no binder before and after the meanings are in place, that is in
`GenClause` once they are, under the base literals. -/
theorem coveredITX_genClause {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    (hg : GenClause r.baseLits (subst2 (instSubst r defs) (__eo_to_smt c))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_role hi hc hb hg.role

/-- **A clause that reduces to true is covered**, as `root no-failure`, `(not f)` of a failure
literal `f` that the base literals refute. -/
theorem coveredITX_genTrue {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    (hφ : ∀ a q, subst2 (instSubst r defs) (__eo_to_smt c) ≠ .imp a q)
    (h : red r.baseLits (subst2 (instSubst r defs) (__eo_to_smt c)) = .Boolean true) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_instance hi hc hb (.reduced hφ h)

/-- **The equations of the bodies**: `function body`, `merge-calls equation`, the `equation` of the
typings, `(=> g (= (f args) body))`, where the call of the instance gives a value under the guard,
so that it is an instance of the defining equation of `f` (`Sources.eqInstS`). -/
theorem coveredITX_genEquation {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {g lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp g (.eq lhs rhs))
    (hgt : __smtx_typeof (subst2 (instSubst r defs) g) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (h : Guarded r.baseLits (subst2 (instSubst r defs) g) fun K' =>
      Inox.Sources.eqInstS (Inox.Bridge.funEqs r)
        ((Inox.Sources.semStarts (Inox.Rules.startsI r) (instSubst r defs)).map
          fun q => (subst2 (instSubst r defs) q.1, subst2 (instSubst r defs) q.2))
        K' (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = true) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_eqInstS hi hc hb hcl hgt het h.lits

/-- **The equations of the bodies under a guard of their own**: `lambda body` and the bodies of the
calls that may fail, `(=> g (=> f (= (f args) body)))`, where `f` is the negation of the failure
of the call, under which the call gives a value. -/
theorem coveredITX_genEquationUnder {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {g f lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp g (.imp f (.eq lhs rhs)))
    (hgt : __smtx_typeof (subst2 (instSubst r defs) g) = .Bool)
    (hqt : __smtx_typeof (.imp (subst2 (instSubst r defs) f)
      (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs))) = .Bool)
    (hft : __smtx_typeof (subst2 (instSubst r defs) f) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (h : Guarded r.baseLits (subst2 (instSubst r defs) g) fun K' =>
      Guarded K' (subst2 (instSubst r defs) f) fun K'' =>
      Inox.Sources.eqInstS (Inox.Bridge.funEqs r)
        ((Inox.Sources.semStarts (Inox.Rules.startsI r) (instSubst r defs)).map
          fun q => (subst2 (instSubst r defs) q.1, subst2 (instSubst r defs) q.2))
        K'' (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = true) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_of_srcClause hi hc (by
    simp only [Inox.Sources.srcClauseB, hb, Bool.true_and]
    rw [hcl, subst2_imp, subst2_imp, subst2_eq]
    exact verifyS_imp hgt hqt fun l hl hf => verifyS_imp hft het fun l' hl' hf' =>
      verifyS_eqInstS (((h l hl).resolve_left hf) l' hl' |>.resolve_left hf'))

/-! ## Clauses that the clauses of the steps chain

An instance clause that the source check doesn't take, such as the body of a function at a call that
no start gives a value, or a clause under a blocker whose meaning is no step, is accepted where unit
propagation over clauses of `clausesOfIT` makes it true under its guard (`Chained`), whatever its
type and its tag: the premise is the same as that of the rules that introduce no symbol.
-/

/-- **An instance clause `(=> A φ)` that clauses of `clausesOfIT` chain is accepted**, of any tag
and on terms of any type; `φ` may itself be an implication, such as `(=> (not fails) (= call body))`. -/
theorem coveredITX_of_chained {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {C : List SmtTerm} {c A φ : Term} (hc : c = Inox.Extend.mkImp A φ)
    (hC : C ⊆ Inox.Rules.clausesOfIT r Rf typed X) (h : Chained C A φ)
    (hA : __smtx_typeof (__eo_to_smt A) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  subst hc
  simp only [Inox.Rules.coveredITX, clausesIT_of_chained hC h hA hφ, Bool.or_true]

/-- `coveredITX_of_chained` where the chain is over the clauses of steps of `r.fresh`, such as those
of the rules before the instance. -/
theorem coveredITX_of_chained_steps {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {sts : List Step} {c A φ : Term} (hc : c = Inox.Extend.mkImp A φ)
    (hsts : ∀ st ∈ sts, st ∈ r.fresh) (h : Chained (stepClauses sts) A φ)
    (hA : __smtx_typeof (__eo_to_smt A) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_of_chained hc (stepClauses_subset hsts) h hA hφ

end Inox.Rules.Coverage
