/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Founded
import all Inox.Semantics

@[expose] public section

/-!
# A typing question that isn't well-founded, whatever the program

No program has every typing question well-founded, at any environment, value and type
(`not_all_typing_wf`), which is why `Oracle.TypingWF P` asks it only of the questions the oracle
answers `true`: a refinement can apply a
closure of its environment that gives a proposition which reads as itself. With `R` the closure
`fun y => ¬ y(y)`, the predicate `y(y)` evaluates, where `y` is `R`, to the proposition `¬ y(y)`
of the same environment, which holds when `y(y)` fails, which it does when `¬ y(y)` fails, which
it does when `y(y)` holds, which it does when `¬ y(y)` holds. The questions of this cycle consult
one another and no other (`cycle_not_det`), so none is determined, and neither is the typing of
`0` at the refinement of the integers by `y(y)`, which consults the first of them.
-/

namespace Inox.Semantics

variable {O : Oracle}

/-- Questions each of whose definition is the answer of another of them are never determined. -/
theorem cycle_not_det {S : Question → Prop}
    (h : ∀ q, S q → ∃ r, S r ∧ ∀ qa, O.rhsWith qa q = qa r) :
    ∀ {q : Question} {β : Bool}, S q → ¬ O.Det q β := by
  intro q β hq hd
  refine Oracle.Det.induct (fun q _ => ¬ S q) (fun q β ⟨E, hE, hf, hs⟩ hq => ?_) hd hq
  obtain ⟨r, hr, hrhs⟩ := h q hq
  open Classical in
  let qa : Bool → Question → Bool := fun b r' =>
    if r' = r then b else if h : ∃ γ, E r' γ then h.choose else false
  have hc : ∀ b, ∀ r' γ, E r' γ → qa b r' = γ := by
    intro b r' γ he
    have hne : r' ≠ r := fun e => hE r' γ he (e ▸ hr)
    have hex : ∃ γ, E r' γ := ⟨γ, he⟩
    simp only [qa, hne, ite_false, hex]
    exact hf _ _ _ hex.choose_spec he
  have h1 := hs (qa true) (hc true)
  have h2 := hs (qa false) (hc false)
  rw [hrhs] at h1 h2
  simp only [qa, ite_true] at h1 h2
  exact Bool.false_ne_true (h2.trans h1.symm)

namespace Unfounded

/-- The parameter of the closure. -/
def y : Id := "y"
/-- `y(y)`. -/
def A : Expr := .Application (.Variable y) [.Variable y]
/-- `¬ y(y)`. -/
def L : Expr := .PropNot A
/-- `fun y => ¬ y(y)`. -/
def R : Value := .ClosureV [.Param y .UnitType] L (.Env [] [])
/-- `y` is `R`. -/
def e0 : Env := .Env [] [.Binding y R]

end Unfounded

end Inox.Semantics

