/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Witnesses
import Inox.Joined.PropKinds
import Inox.Subst
import Inox.Joined.LamRen

/-!
# Negated quantifiers over propositions

A quantifier of the input that fails, whose body is a proposition with extensional equalities of
function values, is lowered to an expression of the query that doesn't hold in the reading `QF`
(`falseQ`): its parameters are the variables of the query that witness them (as `falseCheck`),
and its body is lowered as `plowN` lowers propositions that fail. Inside the quantifier, the
lambdas that capture its parameters are named by constants of the query that are functions of
the witnesses (`Link.la`, `fkCap`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The conjunct `e` of the query with the constants that name the closures of lambdas read as
calls, where `e` binds none of them, makes no closure and quantifies over nothing; otherwise `e`.
The graph answers these calls with the values that the query's variables have
(`Inox.Subst.feval_substC`). -/
def lamSub (L : Link) (e : Expr) : Expr :=
  if Inox.Subst.subOk (L.lmArgs) e then Inox.Subst.substC (L.lmArgs) e else e

/-- The variable `p.1` that a lambda captures is lowered, as an integer, to the variable `p.2` of
the query. -/
def capOk (Γ : Id → Option (Expr × LK)) (p : Id × Id) : Bool :=
  match Γ p.1 with
  | some (.Variable y, .int) => y == p.2
  | _ => false

theorem capOk_spec {Γ : Id → Option (Expr × LK)} {p : Id × Id} (h : capOk Γ p = true) :
    Γ p.1 = some (.Variable p.2, .int) := by
  unfold capOk at h
  split at h
  · next y hy => simp only [beq_iff_eq] at h; subst h; exact hy
  · cases h

/-- Whether the operand `a` of an extensional equality, lowered to `a'` at the kind `k`, is a
lambda that captures the variables of `Link.la`, each lowered, as an integer, to the variable of
the query that `Link.la` matches it with, and that the query names by the constant `a'`. -/
def fkCap (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γt : List (Id × Ty))
    (Γ : Id → Option (Expr × LK)) : Expr → Expr → LK → Bool
  | .Lambda ps b, .Variable c, .fn h n =>
    (match L.lm.lookup c, L.la.lookup c with
      | some (ps', b', h'), some as =>
        exprEq 1000 (.Lambda ps b) (.Lambda ps' b') && h == h' &&
          as.all (fun p => capOk Γ p && occurs_free p.1 (.Lambda ps b))
      | _, _ => false) &&
    n == ps.length && tysEqB (param_types ps) (kindTys R L (.fn h n)) &&
    arrowTyB (tyE D S Γt (.Variable c))
  | _, _, _ => false

theorem fkCap_spec {R : InputRead} {L : Link} {D : List Data} {S : List Sig}
    {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {a a' : Expr} {k : LK}
    (h : fkCap R L D S Γt Γ a a' k = true) :
    ∃ ps b c h as, a = .Lambda ps b ∧ a' = .Variable c ∧ k = .fn h ps.length ∧
      L.lm.lookup c = some (ps, b, h) ∧ L.la.lookup c = some as ∧
      (∀ p ∈ as, Γ p.1 = some (.Variable p.2, .int)) ∧
      (∀ p ∈ as, occurs_free p.1 (.Lambda ps b) = true) ∧
      param_types ps = kindTys R L k ∧ arrowTyB (tyE D S Γt a') = true := by
  match a, a', k, h with
  | .Lambda ps b, .Variable c, .fn g n, h =>
    simp only [fkCap, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hm, rfl⟩, hTs⟩, harr⟩ := h
    split at hm
    · next ps' b' h' as hl hla =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm
      obtain ⟨⟨he, rfl⟩, has⟩ := hm
      cases exprEq_eq _ _ _ he
      exact ⟨ps, b, c, g, as, rfl, rfl, rfl, hl, hla, fun p hp => capOk_spec (has p hp).1,
        fun p hp => (has p hp).2, tysEqB_eq hTs, harr⟩
    · cases hm

/-- `fkCap` for the lambdas whose closures' codes the link names (`Link.lc`), at the kind of the
codes of their dispatcher. -/
def fkCapC (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) : Expr → Expr → LK → Bool
  | .Lambda ps b, .Variable c, .code h =>
    (match L.lc.lookup c, L.la.lookup c with
      | some (ps', b', h'), some as =>
        (exprEq 1000 (.Lambda ps b) (.Lambda ps' b') || lamRen ps b ps' b') && h == h' &&
          as.all (fun p => capOk Γ p && occurs_free p.1 (.Lambda ps' b') &&
            (L.ψ.lookup p.1).isNone)
      | _, _ => false) &&
    tysEqB (param_types ps) (kindTys R L (.code h))
  | _, _, _ => false

theorem fkCapC_spec {R : InputRead} {L : Link} {Γ : Id → Option (Expr × LK)} {a a' : Expr}
    {k : LK} (h : fkCapC R L Γ a a' k = true) :
    ∃ ps b c h as ps' b', a = .Lambda ps b ∧ a' = .Variable c ∧ k = .code h ∧
      L.lc.lookup c = some (ps', b', h) ∧ (ps' = ps ∧ b' = b ∨ lamRen ps b ps' b' = true) ∧
      L.la.lookup c = some as ∧
      (∀ p ∈ as, Γ p.1 = some (.Variable p.2, .int)) ∧
      (∀ p ∈ as, occurs_free p.1 (.Lambda ps' b') = true) ∧
      param_types ps = kindTys R L k ∧ (∀ p ∈ as, L.ψ.lookup p.1 = none) := by
  match a, a', k, h with
  | .Lambda ps b, .Variable c, .code g, h =>
    simp only [fkCapC, Bool.and_eq_true] at h
    obtain ⟨hm, hTs⟩ := h
    split at hm
    · next ps' b' h' as hl hla =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hm
      obtain ⟨⟨he, rfl⟩, has⟩ := hm
      refine ⟨ps, b, c, g, as, ps', b', rfl, rfl, rfl, hl, ?_, hla,
        fun p hp => capOk_spec (has p hp).1.1, fun p hp => (has p hp).1.2, tysEqB_eq hTs,
        fun p hp => Option.isNone_iff_eq_none.mp (has p hp).2⟩
      rcases he with he | he
      · cases exprEq_eq _ _ _ he
        exact .inl ⟨rfl, rfl⟩
      · exact .inr he
    · cases hm

/-- The operands of extensional equalities inside quantifiers whose parameters are `X`: those of
`fkA`, where they don't refer to `X`, and the lambdas of `fkCap` and `fkCapC`. -/
def fkQ (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γt : List (Id × Ty))
    (Γ : Id → Option (Expr × LK)) (X : List Id) (a a' : Expr) (k : LK) : Bool :=
  (X.all fun x => !occurs_free x a) && fkA R L D S Γt a a' k || fkCap R L D S Γt Γ a a' k ||
    fkCapC R L Γ a a' k

/-- What the base check of `falseQ` lowers: a Boolean expression, or the negation of one, to
the expression of the query with the constants of lambdas read as calls. -/
def falseB (S : LSig) (L : Link) (Γ : Id → Option (Expr × LK)) (e b' : Expr) : Bool :=
  lowersCheck S 1000 Γ e (lamSub L b') .prim ||
  match e with
  | .PropNot p =>
    Inox.Simplified.boolShaped 1000 p && lowersCheck S 1000 Γ (.Not p) (lamSub L b') .prim
  | _ => false

/-- The conclusions of the implications of `e`, in turn: the propositions inside it whose
quantifiers `wits` gives witnesses of. -/
def wpath : Expr → List Expr
  | .PropImplies _ r => r :: wpath r
  | .PropOr ps => ps.attach.flatMap fun ⟨p, _⟩ => p :: wpath p
  | .PropAnd ps => ps.attach.flatMap fun ⟨p, _⟩ => p :: wpath p
  | _ => []

/-- Whether `e`, where it is false, is lowered to `b'`, which then doesn't hold in the reading
`QF`, where the parameters of its quantifiers are the variables of the query that witness them
(`ω`), and `X` are the parameters of the quantifiers around `e`. -/
def falseQ (S : LSig) (R : InputRead) (L : Link) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (cg : List (Ty × Id)) (ω : List (Id × Id)) :
    Nat → (Id → Option (Expr × LK)) → List Id → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, Γ, X, e, b' => falseB S L Γ e b' ||
    (match e with
    | .Forall ps body => falseQ S R L D Sq Γt cg ω n (wctx Γ cg ω ps) (param_ids ps ++ X) body b'
    | _ => false) ||
    (match b' with
    | .Implies (.BooleanLiteral true) b'' => falseQ S R L D Sq Γt cg ω n Γ X e b''
    | _ => false) ||
    plowN S Γ (fun e e' => lowersCheck S 1000 Γ e (lamSub L e') .prim)
      (fun e' b'' => falseB S L Γ e' b'' ||
        (wpath e).any (exprEq 1000 e') && falseQ S R L D Sq Γt cg ω n Γ X e' b'')
      (fun _ => false) (fkQ R L D Sq Γt Γ X) (fkQ R L D Sq Γt Γ X) 1000 e b'

end Inox.Joined
