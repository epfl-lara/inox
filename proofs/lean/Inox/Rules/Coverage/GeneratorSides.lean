/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorExpand
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The branches that a guard takes, under the literals

A guard `g` takes the branch `u` of a conditional on `b1` (`Side`) when it goes through `b1`, or through the path on
the negated condition. Where the literals `K` make `g` hold, seen through the expanding view `v` of the rows, they
give `b1` that value (`side_true`, `side_false`), and where two guards take opposite branches of one conditional
(`Excl`), the literals that make both hold clash (`clashK_of_excl`): the check of merged calls accepts the case of a
merged blocker that the guard of the call excludes.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

section
variable {o : Ops} {c : Clauses} {K : List (SmtTerm × Bool)} {v : SmtTerm → SmtTerm}

/-- Where a conjunction holds, each of its operands as Logos reads them (`andParts`) does. -/
theorem holds_of_andParts_mem (hv : Homo v) {x q : SmtTerm} (h : Holds K (v x)) (hq : q ∈ andParts x) :
    Holds K (v q) := by
  cases x
  case and a y =>
    rw [hv.and] at h
    have hay : Holds K (v a) ∧ Holds K (v y) := by
      cases h with
      | lits h => exact ⟨.lits h.and.1, .lits h.and.2⟩
      | and ha hy => exact ⟨ha, hy⟩
    simp only [andParts, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hay.1
    · exact holds_of_andParts_mem hv hay.2 hq
  case Boolean bv =>
    cases bv
    · simp only [andParts, List.mem_singleton] at hq; subst hq; exact h
    · simp [andParts] at hq
  all_goals (simp only [andParts, List.mem_singleton] at hq; subst hq; exact h)

/-- **Where the literals make a guard hold, they make hold what it goes through**, seen through the view `v` that
expands each blocker to its row, where they make one blocker of each merged blocker that they make hold, hold. -/
theorem holds_of_through (hF : NoFalse K) (hv : Homo v)
    (hexp : ∀ b g x t, (b, g, x, t) ∈ c.paths → v b = v (andC [g, x]))
    (hm : ∀ bm bl t, (.eq (orC bl) bm, t) ∈ c.defs → Holds K (v bm) → ∃ b ∈ bl, Holds K (v b))
    {x g : SmtTerm} (h : Through c x g) (hg : Holds K (v g)) : Holds K (v x) := by
  induction h with
  | here => exact hg
  | row hr _ ih =>
    rw [hexp _ _ _ _ hr] at hg
    exact ih (holds_path hF hv hg).1
  | cond hr =>
    rw [hexp _ _ _ _ hr] at hg
    exact (holds_path hF hv hg).2
  | merge hd _ ih =>
    obtain ⟨b, hb, hh⟩ := hm _ _ _ hd hg
    exact ih b hb hh

/-- `b1` is a literal of what the generator made of the condition of a path (`Origin`), or negated. -/
def LitOf (o : Ops) (c : Clauses) (b1 : SmtTerm) : Prop :=
  ∃ b p x t ex u, (b, p, x, t) ∈ c.paths ∧ Origin o x ex ∧ ((b1, u) ∈ ex ∨ (notC b1, u) ∈ ex)

/-- The literals make `b1` hold, or give it the value true where it is a literal of a condition. -/
def PosV (o : Ops) (c : Clauses) (K : List (SmtTerm × Bool)) (v : SmtTerm → SmtTerm) (b1 : SmtTerm) : Prop :=
  Holds K (v b1) ∨ (Dec K (v b1) true ∧ LitOf o c b1)

/-- The literals give `b1` the value false, or the condition of its row. -/
def NegV (c : Clauses) (K : List (SmtTerm × Bool)) (v : SmtTerm → SmtTerm) (b1 : SmtTerm) : Prop :=
  Dec K (v b1) false ∨ ∃ p x t, (b1, p, x, t) ∈ c.paths ∧ Dec K (v x) false

/-- **The value of the condition of a branch that a guard takes, under the literals that make the guard hold**,
seen through `v`: where the negations that the generator builds give the negated conditions the value false
(`hneg`), and the literals that make a generated condition hold give its source literals their values (`hlit`,
`hlitn`, as `Linked` does). -/
theorem side_val (hF : NoFalse K) (hv : Homo v)
    (hexp : ∀ b g x t, (b, g, x, t) ∈ c.paths → v b = v (andC [g, x]))
    (hm : ∀ bm bl t, (.eq (orC bl) bm, t) ∈ c.defs → Holds K (v bm) → ∃ b ∈ bl, Holds K (v b))
    (hneg : ∀ y, Holds K (v (notC y)) → Dec K (v y) false)
    (hlit : ∀ x ex, Origin o x ex → Holds K (v x) → ∀ l ∈ ex, Dec K (v l.1) l.2)
    (hlitn : ∀ x ex, Origin o x ex → Holds K (v x) → ∀ y u, (notC y, u) ∈ ex → Dec K (v y) (!u))
    {g b1 : SmtTerm} {u : Bool} (hs : Side o c g b1 u) (hg : Holds K (v g)) :
    (u = true → PosV o c K v b1) ∧ (u = false → NegV c K v b1) := by
  have hT := fun {x g} (h : Through c x g) (hg : Holds K (v g)) => holds_of_through hF hv hexp hm h hg
  have hx : ∀ {b p x t}, (b, p, x, t) ∈ c.paths → Holds K (v b) → Holds K (v x) := fun hr hb => by
    rw [hexp _ _ _ _ hr] at hb; exact (holds_path hF hv hb).2
  cases hs with
  | pos h => exact ⟨fun _ => .inl (hT h hg), (fun hh => by cases hh)⟩
  | neg h1 h2 h =>
    refine ⟨(fun hh => by cases hh), fun _ => .inr ⟨_, _, _, h1, hneg _ (hx h2 (hT h hg))⟩⟩
  | negc h1 h => exact ⟨(fun hh => by cases hh), fun _ => .inl (hneg _ (hx h1 (hT h hg)))⟩
  | posp h1 hp h => exact ⟨fun _ => .inl (holds_of_andParts_mem hv (hx h1 (hT h hg)) hp), (fun hh => by cases hh)⟩
  | negp h1 hp h =>
    exact ⟨(fun hh => by cases hh), fun _ => .inl (hneg _ (holds_of_andParts_mem hv (hx h1 (hT h hg)) hp))⟩
  | @lit b p x ex t w h1 ho hl h =>
    have hd := hlit _ _ ho (hx h1 (hT h hg)) _ hl
    refine ⟨fun hw => .inr ⟨(by subst hw; exact hd), _, _, _, _, _, _, h1, ho, .inl hl⟩, fun hw => .inl ?_⟩
    subst hw; exact hd
  | @litn b p x ex t w h1 ho hl h =>
    have hd := hlitn _ _ ho (hx h1 (hT h hg)) _ _ hl
    refine ⟨fun hw => .inr ⟨(by rw [hw] at hd; exact hd), _, _, _, _, _, _, h1, ho, .inr hl⟩, fun hw => .inl ?_⟩
    rw [hw] at hd; exact hd

/-- **Literals that make two guards hold that take opposite branches of one conditional clash** (`Excl`), where a
literal of a condition is no blocker of a row (`hnr`: the blockers are fresh). -/
theorem clashK_of_excl (hv : Homo v)
    (hexp : ∀ b g x t, (b, g, x, t) ∈ c.paths → v b = v (andC [g, x]))
    (hm : ∀ bm bl t, (.eq (orC bl) bm, t) ∈ c.defs → Holds K (v bm) → ∃ b ∈ bl, Holds K (v b))
    (hneg : ∀ y, Holds K (v (notC y)) → Dec K (v y) false)
    (hlit : ∀ x ex, Origin o x ex → Holds K (v x) → ∀ l ∈ ex, Dec K (v l.1) l.2)
    (hlitn : ∀ x ex, Origin o x ex → Holds K (v x) → ∀ y u, (notC y, u) ∈ ex → Dec K (v y) (!u))
    (hnr : ∀ b1, LitOf o c b1 → ∀ p x t, (b1, p, x, t) ∉ c.paths)
    {g b : SmtTerm} (hg : Holds K (v g)) (hb : Holds K (v b)) (he : Excl o c g b) : clashK K = true := by
  by_contra hcl
  have hcl : clashK K = false := by simpa using hcl
  have hF := noFalse_of_clashK hcl
  have key : ∀ {g b b1}, Holds K (v g) → Holds K (v b) → Side o c g b1 true → Side o c b b1 false → False := by
    intro g b b1 hg hb h1 h2
    have hP := (side_val hF hv hexp hm hneg hlit hlitn h1 hg).1 rfl
    have hN := (side_val hF hv hexp hm hneg hlit hlitn h2 hb).2 rfl
    have ne : ∀ {t}, Dec K t true → Dec K t false → False := fun ht hf => by
      have := (red_of_dec_clash hcl ht).symm.trans (red_of_dec_clash hcl hf); cases this
    rcases hP with hP | ⟨hP, hl⟩ <;> rcases hN with hN | ⟨p, x, t, hr, hN⟩
    · exact ne hP.dec hN
    · rw [hexp _ _ _ _ hr] at hP
      exact ne (holds_path hF hv hP).2.dec hN
    · exact ne hP hN
    · exact hnr _ hl _ _ _ hr
  obtain ⟨b1, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ := he
  · exact key hg hb h1 h2
  · exact key hb hg h2 h1

end

end Sites

end Inox.Rules.Coverage.Gen
