/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.PropKinds

/-!
# The definitions of the query of whether two function values differ

Where the input says that two function values differ, the query has a variable `d` of its own,
defined as whether they differ at arguments `ws`, variables of its own too:
`d = ¬(a(ws) = b(ws))`. The values of the query that the theorem gives these variables make the
definition hold where the applications have values: the arguments are where the functions differ,
if they do anywhere, and `d` is whether their values differ there.

The check (`witDefOk`) takes such a definition where `a` and `b` are the variables of the query of
two variables of the input of a type of function values of Booleans to integers or Booleans
(`fkL`), which the input applies at every Boolean argument in the constraints that hold
(`appsT`), so that their applications have values at any arguments: where the functions differ,
they then differ at the values of two applications. The definition is the lowering of
`¬(f(ws) = g(ws))` where the arguments of the input are the variables of the query.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The names of a list of variables. -/
def varIdsE : List Expr → Option (List Id)
  | [] => some []
  | .Variable x :: es => (varIdsE es).map (x :: ·)
  | _ => none

theorem varIdsE_eq {es : List Expr} : ∀ {ws : List Id}, varIdsE es = some ws →
    es = ws.map .Variable := by
  induction es with
  | nil => intro ws h; simp only [varIdsE, Option.some.injEq] at h; subst h; rfl
  | cons e es ih =>
    intro ws h
    cases e <;> simp only [varIdsE, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨ws', h1, rfl⟩ := h
    rw [ih h1]; rfl

/-- The parts `(d, a, b, ws)` of a definition `d = ¬(a(ws) = b(ws))`. -/
def witDefParts : Expr → Option (Id × Id × Id × List Id)
  | .Equals (.Variable d) (.Not (.Equals (.Application (.Variable a) as)
      (.Application (.Variable b) bs))) =>
    match varIdsE as, varIdsE bs with
    | some ws, some ws' => if ws = ws' then some (d, a, b, ws) else none
    | _, _ => none
  | _ => none

/-- The applications of `a` and `b` at the variables `ws`, compared. -/
def witNe (a b : Id) (ws : List Id) : Expr :=
  .Not (.Equals (.Application (.Variable a) (ws.map .Variable))
    (.Application (.Variable b) (ws.map .Variable)))

theorem witDefParts_spec {q : Expr} {d a b : Id} {ws : List Id}
    (h : witDefParts q = some (d, a, b, ws)) : q = .Equals (.Variable d) (witNe a b ws) := by
  unfold witDefParts at h
  split at h
  · next d0 a0 as b0 bs =>
    split at h
    · next ws0 ws1 h1 h2 =>
      split at h
      · next he =>
        subst he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [varIdsE_eq h1, varIdsE_eq h2]; rfl
      · cases h
    · cases h
  · cases h

/-- `Γ` where the variables `ws` of the input are the variables of the query of the same names, of
the Booleans. -/
def witCtx (Γ : Id → Option (Expr × LK)) (ws : List Id) : Id → Option (Expr × LK) :=
  fun z => if z ∈ ws then some (.Variable z, .bool) else Γ z

/-- The Booleans of a list of literals. -/
def boolLits : List Expr → Option (List Bool)
  | [] => some []
  | .BooleanLiteral b :: es => (boolLits es).map (b :: ·)
  | _ => none

theorem boolLits_eq {es : List Expr} : ∀ {cs : List Bool}, boolLits es = some cs →
    es = cs.map .BooleanLiteral := by
  induction es with
  | nil => intro cs h; simp only [boolLits, Option.some.injEq] at h; subst h; rfl
  | cons e es ih =>
    intro cs h
    cases e <;> simp only [boolLits, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨cs', h1, rfl⟩ := h
    rw [ih h1]; rfl

/-- The applications of variables at Boolean literals that the evaluation of `e` evaluates,
where it has a value: those of its equalities. -/
def appsE : Expr → List (Id × List Bool)
  | .Equals a b => appsE a ++ appsE b
  | .Application (.Variable f) es => match boolLits es with
    | some cs => [(f, cs)]
    | none => []
  | _ => []

/-- The applications of variables at Boolean literals that hold where `e` holds: those of
`appsE` of its conjuncts. -/
def appsT : Expr → List (Id × List Bool)
  | .PropAnd es => es.attach.flatMap fun ⟨e, _⟩ => appsT e
  | e => appsE e

/-- The lists of `n` Booleans. -/
def boolVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolVecs n).flatMap fun cs => [false :: cs, true :: cs]

theorem mem_boolVecs : ∀ (cs : List Bool), cs ∈ boolVecs cs.length
  | [] => by simp [boolVecs]
  | c :: cs => by
    simp only [boolVecs, List.length_cons, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    exact ⟨cs, mem_boolVecs cs, by cases c <;> simp⟩

/-- The input applies `f` at all lists of `n` Booleans in the constraints that hold. -/
def totalIn (R : InputRead) (f : Id) (n : Nat) : Bool :=
  (boolVecs n).all fun cs => R.query.any fun q => (appsT q).contains (f, cs)

/-- The pairs of variables of function values that differ where `e` holds: those of the
conjuncts `¬(f = g)`. -/
def neqT : Expr → List (Id × Id)
  | .PropAnd es => es.attach.flatMap fun ⟨e, _⟩ => neqT e
  | .PropNot (.ExtEquals (.Variable f) (.Variable g)) => [(f, g)]
  | _ => []

/-- The input says that the function values of `f` and `g` differ. -/
def neqIn (R : InputRead) (f g : Id) : Bool :=
  R.query.any fun q => (neqT q).any fun p => p == (f, g) || p == (g, f)

/-- The variables of a definition of whether two function values differ. -/
def witDefVars (q : Expr) : List Id :=
  match witDefParts q with
  | some (d, _, _, ws) => d :: ws
  | none => []

/-- A variable of the input of a type of function values of Booleans to integers or Booleans,
of `n` parameters. -/
def boolFnVar (R : InputRead) (f : Id) (n : Nat) : Bool :=
  match R.vars.lookup f with
  | some (.FunctionType Ts U) => Ts.length == n && Ts.all (fun T => T matches .BooleanType) &&
    intOrBool U
  | _ => false

/-- Whether the results of the variable `f` of the input of a type of function values are the
Booleans, or the integers. -/
def fnResB (R : InputRead) (f : Id) : Option Bool :=
  match R.vars.lookup f with
  | some (.FunctionType _ .IntegerType) => some false
  | some (.FunctionType _ .BooleanType) => some true
  | _ => none

/-- A definition `d = ¬(a(ws) = b(ws))` of the query that the values of the query that the
theorem gives `d` and `ws` make true: `a` and `b` are the variables of the query of two variables
`f` and `g` of the input of a type of function values of Booleans to integers or Booleans
(`boolFnVar`), which the input applies at all lists of Booleans (`totalIn`) and says differ
(`neqIn`), of the same type; `d` and `ws` are Boolean variables of the query that are matched with no variable of
the input, nor witnesses of quantifiers, distinct, in no other such definition and not literals of
the query; and the definition is the lowering of `¬(f(ws) = g(ws))` where `ws` are the variables
of the query. -/
def witDefOk (R : InputRead) (L : Link) (W Γt : List (Id × Ty)) (Qt : List Expr) (q' : Expr) :
    Bool :=
  match witDefParts q' with
  | some (d, a, b, ws) =>
    match L.pre a, L.pre b with
    | some f, some g =>
      boolFnVar R f ws.length && boolFnVar R g ws.length && neqIn R f g &&
        (d :: ws).all (fun z => L.pre z == none && (W.lookup z).isNone &&
          (Γt.lookup z matches some .BooleanType) && z != f && z != g) &&
        decide (d :: ws).Nodup &&
        Qt.all (fun q => match q with
          | .Variable z | .Not (.Variable z) => !(d :: ws).contains z
          | q => witDefParts q == some (d, a, b, ws) ||
            (witDefVars q).all fun z => !(d :: ws).contains z) &&
        totalIn R f ws.length && totalIn R g ws.length &&
        lowersCheck (L.sig R) 1000 (witCtx (L.ctx R) ws) (witNe f g ws) (witNe a b ws) .prim &&
        decide (fnResB R f = fnResB R g)
    | _, _ => false
  | none => false

/-- The definition `q` that the check takes defines `d`. -/
def witDefines (R : InputRead) (L : Link) (W Γt : List (Id × Ty)) (Qt : List Expr) (d : Id)
    (q : Expr) : Bool :=
  R.extEq && witDefOk R L W Γt Qt q && match witDefParts q with
    | some (d', _, _, _) => d' == d
    | none => false

/-- The definition `q` that the check takes defines `d` as whether `a` and `b`, in either order,
differ at `ws`. -/
def witDefinesAt (R : InputRead) (L : Link) (W Γt : List (Id × Ty)) (Qt : List Expr)
    (a b d : Id) (ws : List Id) (q : Expr) : Bool :=
  R.extEq && witDefOk R L W Γt Qt q && match witDefParts q with
    | some (d', a', b', ws') => d' == d && ws' == ws &&
      ((a' == a && b' == b) || (a' == b && b' == a))
    | none => false

end Inox.Joined

