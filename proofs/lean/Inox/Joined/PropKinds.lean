/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Names
import Inox.Joined.PropLink

/-!
# The kinds of function values whose extensional equalities the link lowers

`plowP` (`Inox/Joined/PropLink.lean`) lowers an extensional equality of two function values to
the equality of the expressions of the query that they are lowered to, where both are of kinds of
function values that the link compares by their integers. `fkL` says which: a variable of the
input of a type of function values from integers and Booleans to integers or Booleans, lowered to
the variable of the query that the link matches with it, at the kind of a dispatcher of
parameters of these types (`kindTys`). The query compares the closures of such a kind by their
integers (an equality of function values, `arrowTyB`), and the codes of the kind `.code` as
integers. The Boolean expressions under the propositions are those whose values are Booleans
(`boolE`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge

set_option linter.unusedSectionVars false

/-- Expressions whose values are Booleans. -/
def boolE : Expr → Bool
  | .And _ | .Or _ | .Not _ | .BooleanLiteral _ | .Equals _ _ | .LessThan _ _ | .GreaterThan _ _
  | .LessEquals _ _ | .GreaterEquals _ _ => true
  | _ => false

theorem boolE_bool {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env} {e : Expr}
    {v : Value} (hh : boolE e = true) (h : feval G O Q fuel env e = .Ok v) : ∃ b, v = .BoolV b := by
  cases e <;> simp only [boolE, Bool.false_eq_true] at hh
  case And | Or | Not | BooleanLiteral => exact boolHead_bool (by rfl) h
  all_goals
    simp only [fevalA] at h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> try cases h
    exact ⟨_, rfl⟩

/-- The type of the function values of the kind `k`: that of its dispatcher. -/
def kindTy (R : InputRead) (L : Link) : LK → Ty
  | .fn h _ | .code h => (L.appTy R h).getD .UnitType
  | _ => .UnitType

/-- The types of the parameters of the function values of the kind `k`: those of the parameters
of the type of its dispatcher. -/
def kindTys (R : InputRead) (L : Link) : LK → List Ty
  | .fn h _ | .code h => match L.appTy R h with
    | some (.FunctionType Ts _) => Ts
    | _ => []
  | _ => []

/-- Whether the operand `a` of an extensional equality, lowered to `a'` at the kind `k`, is a
variable of the input of a type of function values from integers and Booleans to integers or
Booleans, whose parameters are those of the dispatcher of `k`, lowered to the variable of the
query that the link matches with it: of a type of function values for the closures of the kind
`.fn`. -/
def fkL (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γt : List (Id × Ty)) :
    Expr → Expr → LK → Bool
  | .Variable x, .Variable y, k =>
    L.pre y == some x &&
    (match R.vars.lookup x with
      | some (.FunctionType Ts U) => tysEqB Ts (kindTys R L k) && Ts.all intOrBool && intOrBool U
      | _ => false) &&
    (match k with
      | .fn _ _ => arrowTyB (tyE D S Γt (.Variable y))
      | .code _ => true
      | _ => false)
  | _, _, _ => false

theorem fkL_spec {R : InputRead} {L : Link} {D : List Data} {S : List Sig} {Γt : List (Id × Ty)}
    {a a' : Expr} {k : LK} (h : fkL R L D S Γt a a' k = true) :
    ∃ x y Ts U, a = .Variable x ∧ a' = .Variable y ∧ L.pre y = some x ∧
      R.vars.lookup x = some (.FunctionType Ts U) ∧ Ts = kindTys R L k ∧
      (∀ T ∈ Ts, intOrBool T = true) ∧ intOrBool U = true ∧
      ((∃ h n, k = .fn h n ∧ arrowTyB (tyE D S Γt a') = true) ∨ ∃ g, k = .code g) := by
  cases a <;> cases a' <;> simp only [fkL, Bool.false_eq_true] at h
  rename_i x y
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hpre, hT⟩, hk⟩ := h
  split at hT
  · next Ts U hx =>
    simp only [Bool.and_eq_true, List.all_eq_true] at hT
    obtain ⟨⟨hTs, hib⟩, hU⟩ := hT
    refine ⟨x, y, Ts, U, rfl, rfl, hpre, hx, tysEqB_eq hTs, hib, hU, ?_⟩
    cases k <;> simp only [Bool.false_eq_true, reduceCtorEq] at hk
    · exact .inr ⟨_, rfl⟩
    · exact .inl ⟨_, _, rfl, hk⟩
  · cases hT

/-- Whether the operand `a` of an extensional equality, lowered to `a'` at the kind `k`, is a
lambda that the link names by the variable `a'` of the query (`Link.lm`), of a type of function
values of the query, at the kind of the function that applies its closures, whose parameters are
those of the lambda, of integers and Booleans. -/
def fkLam (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γt : List (Id × Ty)) :
    Expr → Expr → LK → Bool
  | .Lambda ps b, .Variable c, .fn h n =>
    (match L.lm.lookup c with
      | some (ps', b', h') => Inox.Lowered.exprEq 1000 (.Lambda ps b) (.Lambda ps' b') && h == h'
      | none => false) &&
    n == ps.length && tysEqB (param_types ps) (kindTys R L (.fn h n)) &&
    (param_types ps).all intOrBool && arrowTyB (tyE D S Γt (.Variable c)) &&
    (L.la.lookup c).isNone
  | _, _, _ => false

theorem fkLam_spec {R : InputRead} {L : Link} {D : List Data} {S : List Sig} {Γt : List (Id × Ty)}
    {a a' : Expr} {k : LK} (h : fkLam R L D S Γt a a' k = true) :
    ∃ ps b c h, a = .Lambda ps b ∧ a' = .Variable c ∧ k = .fn h ps.length ∧
      L.lm.lookup c = some (ps, b, h) ∧ param_types ps = kindTys R L k ∧
      (∀ T ∈ param_types ps, intOrBool T = true) ∧ arrowTyB (tyE D S Γt a') = true ∧
      L.la.lookup c = none := by
  match a, a', k, h with
  | .Lambda ps b, .Variable c, .fn g n, h =>
    simp only [fkLam, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨hm, rfl⟩, hTs⟩, hib⟩, harr⟩, hla⟩ := h
    split at hm
    · next ps' b' h' hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨he, rfl⟩ := hm
      cases Inox.Lowered.exprEq_eq _ _ _ he
      exact ⟨ps, b, c, g, rfl, rfl, rfl, hl, tysEqB_eq hTs, hib, harr, hla⟩
    · cases hm

/-- Whether the operand `a` of an extensional equality, lowered to `a'` at the kind `k`, is a
lambda whose closures' codes the link names by the variable `a'` of the query (`Link.lc`), at the
kind of the codes of its dispatcher, whose parameters are those of the lambda. -/
def fkLamC (R : InputRead) (L : Link) : Expr → Expr → LK → Bool
  | .Lambda ps b, .Variable c, .code h =>
    (match L.lc.lookup c with
      | some (ps', b', h') => Inox.Lowered.exprEq 1000 (.Lambda ps b) (.Lambda ps' b') && h == h'
      | none => false) &&
    tysEqB (param_types ps) (kindTys R L (.code h)) && (L.la.lookup c).isNone
  | _, _, _ => false

theorem fkLamC_spec {R : InputRead} {L : Link} {a a' : Expr} {k : LK}
    (h : fkLamC R L a a' k = true) :
    ∃ ps b c h, a = .Lambda ps b ∧ a' = .Variable c ∧ k = .code h ∧
      L.lc.lookup c = some (ps, b, h) ∧ param_types ps = kindTys R L k ∧
      L.la.lookup c = none := by
  match a, a', k, h with
  | .Lambda ps b, .Variable c, .code g, h =>
    simp only [fkLamC, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨hm, hTs⟩, hla⟩ := h
    split at hm
    · next ps' b' h' hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨he, rfl⟩ := hm
      cases Inox.Lowered.exprEq_eq _ _ _ he
      exact ⟨ps, b, c, g, rfl, rfl, rfl, hl, tysEqB_eq hTs, hla⟩
    · cases hm

/-- The operands of extensional equalities that the link lowers: the variables of `fkL` that
`lowersCheck` lowers, the lambdas of `fkLam`, and those of `fkLamC`. -/
def fkA (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γt : List (Id × Ty))
    (a a' : Expr) (k : LK) : Bool :=
  fkL R L D S Γt a a' k && Inox.Lowered.lowersCheck (L.sig R) 1000 (L.ctx R) a a' k ||
    fkLam R L D S Γt a a' k || fkLamC R L a a' k

/-- `fkA` where the input has extensional equalities of function values: where it hasn't, there
are none to lower. -/
def fkX (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γt : List (Id × Ty))
    (a a' : Expr) (k : LK) : Bool :=
  R.extEq && fkA R L D S Γt a a' k

end Inox.Joined
