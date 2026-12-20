/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bridge.Translation

/-!
# Typing symbols that agree with guards

A typing symbol of a refined type of integers, such as that of `{ x: { y: BigInt | y != 0 } |
pre(x) }`, is a function of Logos without equation: the intended model interprets it by the typing
of the type in the input (`typingGS`). `TypingGuards G O P D S Gd` says that each such symbol
`g` agrees with a guard: an expression `e` of Logos over its parameter `x`, the lowering of the
predicates of the refinements (`(and (not (= x 0)) (@u.29 x))`), wherever `e` has a value. The
entries `(g, x, e)` of `Gd` are what the checks of the instances of quantifiers over refined
domains read to relate the call of `g` to the unfolded guard of the script.
-/

namespace Inox.Rules

open Inox.Semantics
open Inox.Bridge

/-- Each typing symbol `q.1` of `Gd`, of the integer parameter `q.2.1`, is `true` where its guard
`q.2.2` evaluates to `true`, and `false` where it evaluates to `false`, in any environment of
types `tenv`. Its calls at integers always have Boolean values, with any fuel: the symbol never
fails, even where its guard is stuck (the symbol is then `false`). -/
def TypingGuards (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Gd : List (Id × Id × Expr)) : Prop :=
  ∀ q ∈ Gd, (∃ s ∈ S, s.name = q.1 ∧ s.params = [(q.2.1, .IntegerType)] ∧ s.ret = .BooleanType) ∧
    HasTy D S [(q.2.1, .IntegerType)] q.2.2 .BooleanType ∧
    ∀ (n : Int) (tenv : List TypeBinding),
      (∀ (tys : List TypeBinding) (vars : List Binding) (m : Int) (b : Bool),
        feval G O P m (.Env tys (.Binding q.2.1 (.IntV n) :: vars)) q.2.2 = .Ok (.BoolV b) →
        ∃ k, fcall G O P k q.1 [] tenv [.IntV n] = .Ok (.BoolV b)) ∧
      ∃ b : Bool, ∀ k : Int, 0 < k → fcall G O P k q.1 [] tenv [.IntV n] = .Ok (.BoolV b)

theorem typingGuards_nil {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig} :
    TypingGuards G O P D S [] := fun _ h => by cases h

end Inox.Rules
