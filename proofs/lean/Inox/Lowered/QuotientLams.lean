/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Eval
public import Inox.NormalForm
import all Inox.Semantics

@[expose] public section


/-!
# The lambdas of the input next to quotients

A lambda of the input that the signature names by a constant (`LSig.NamesLam`) is lowered to a call of
the constant, with arguments that stand for the values of the variables that it captures. The closures
that it gives in different environments may differ, and with quotients several values of the captured
variables have one lowering. The graph `lamsBy` answers the constants with the lowering that all these
closures share, where they share one (`LamsAgree`), and then gives what the lowering asks of the graph
of the query (`lamOk_lamsBy`), with any graph `Gs` that the input is read with.

The query may also create a lambda where a variable that it captures stands for no value of the input, as
for the result of an application that has none. The constant is then `-1` (`deadFill`), which is the code of no
function value, so nothing is asked of its applications.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The value `v` is a closure of a lambda that the constant `c` names, or of its lambda of `LSig.lams`
where no type is bound, in an environment where the variables that it captures have values that are lowered
to `ws`. -/
def LamAt (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (Gs : Graph) (O : Oracle) (Ps : Program)
    (c : Id) (ws : List Value) (v : Value) : Prop :=
  ∃ e k env fuel, ((∃ Θ, (S.at Θ).NamesLam c e k ∧ TyOk O Θ env) ∨
      env_types env = [] ∧ ∃ ps b, S.lams c = some (ps, b, k) ∧ e = letsE (S.lamDefs c) (.Lambda ps b)) ∧
    List.Forall₂ (fun p w' => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧ LamArgV CT S C Cd c p.1 w w')
      (S.lamArgs c) ws ∧
    feval Gs O Ps fuel env e = .Ok v

open Classical in
/-- The function that the constant `c` of a lambda of the kind `k` is on the graph of the query: the
lowering that the closures of the lambda share, and nothing where they share none or where the
lambda has no closure at these arguments. -/
noncomputable def lamBy (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (Gs : Graph) (O : Oracle)
    (Ps : Program) (c : Id) (k : LK) (ws : List Value) : Result Value :=
  if h : (∃ v', ∀ v, LamAt CT S C Cd Gs O Ps c ws v → VK S.cmap C k v v' CT) ∧
    ∃ v, LamAt CT S C Cd Gs O Ps c ws v then .Ok h.1.choose
  else .Stuck

open Classical in
/-- The function `f` that has the integer `-1` where it has no value: neither at `ws` nor at arguments that `T`
accepts with the canonical forms of `ws`, whose value it has there. -/
noncomputable def deadFill (T : List Value → Prop) (f : List Value → Result Value) (ws : List Value) : Result Value :=
  if ∃ v, f ws = .Ok v then f ws
  else if h : ∃ us, T us ∧ canonDs us = canonDs ws ∧ ∃ v, f us = .Ok v then f h.choose
  else .Ok (.IntV (-1))

theorem deadFill_ok {T : List Value → Prop} {f : List Value → Result Value} {ws : List Value} {v : Value}
    (h : f ws = .Ok v) : deadFill T f ws = .Ok v := by
  unfold deadFill
  rw [ite_eq_left ⟨v, h⟩, h]

/-- The value of `deadFill T f` at `ws` is one of `f` at arguments with the canonical forms of `ws`, or `-1`
where it has none at those that `T` accepts. -/
theorem deadFill_cases {T : List Value → Prop} {f : List Value → Result Value} {ws : List Value} {v : Value}
    (h : deadFill T f ws = .Ok v) : (∃ us, (us = ws ∨ T us) ∧ canonDs us = canonDs ws ∧ f us = .Ok v) ∨
      v = .IntV (-1) ∧ (¬ ∃ v, f ws = .Ok v) ∧ ¬ ∃ us, T us ∧ canonDs us = canonDs ws ∧ ∃ v, f us = .Ok v := by
  unfold deadFill at h
  split at h
  · exact .inl ⟨ws, .inl rfl, rfl, h⟩
  · next h1 =>
    split at h
    · next h2 => exact .inl ⟨_, .inr h2.choose_spec.1, h2.choose_spec.2.1, h⟩
    · next h2 => cases h; exact .inr ⟨rfl, h1, h2⟩

theorem deadFill_dead {T : List Value → Prop} {f : List Value → Result Value} {ws : List Value} (h1 : T ws)
    (h : ¬ ∃ us, T us ∧ canonDs us = canonDs ws ∧ ∃ v, f us = .Ok v) : deadFill T f ws = .Ok (.IntV (-1)) := by
  unfold deadFill
  rw [ite_eq_right fun ⟨v, hv⟩ => h ⟨ws, h1, rfl, v, hv⟩, dite_eq_right h]

/-- The graph that answers the constants of the lambdas of `S` with the lowerings of their closures, and with
`-1` where there is none (`deadFill`, at the arguments that `T` accepts), and the other functions as `G`. -/
noncomputable def lamsBy (T : Id → List Value → Prop) (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (Gs : Graph) (O : Oracle)
    (Ps : Program) (G : Graph) : Graph where
  call c := match S.lams c with
  | some (_, _, k) => some (deadFill (T c) (lamBy CT S C Cd Gs O Ps c k))
  | none => G c
  app := G.app
  sel := G.sel

variable {T : Id → List Value → Prop} {Gs G : Graph} {O : Oracle} {Ps : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}

instance [h : G.Unfolds] : (lamsBy T CT S C Cd Gs O Ps G).Unfolds := ⟨h.app, fun _ _ => rfl, fun _ => rfl⟩

instance [h : G.Reads] : (lamsBy T CT S C Cd Gs O Ps G).Reads := ⟨h.sel⟩

theorem lamsBy_lam {c : Id} {ps : List Param} {b : Expr} {k : LK} (h : S.lams c = some (ps, b, k)) :
    lamsBy T CT S C Cd Gs O Ps G c = some (deadFill (T c) (lamBy CT S C Cd Gs O Ps c k)) := by
  simp only [lamsBy, h]

theorem lamsBy_none {c : Id} (h : S.lams c = none) : lamsBy T CT S C Cd Gs O Ps G c = G c := by
  simp only [lamsBy, h]

/-- The closures of a lambda that a constant names are of its kind, and those on arguments of one
lowering have one lowering. -/
structure LamsAgree (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (Gs : Graph) (O : Oracle)
    (Ps : Program) : Prop where
  has : ∀ c ps b k, S.lams c = some (ps, b, k) → ∀ ws v, LamAt CT S C Cd Gs O Ps c ws v →
    Has S.kinds Cd k v
  one : ∀ c ps b k, S.lams c = some (ps, b, k) → ∀ ws v, LamAt CT S C Cd Gs O Ps c ws v →
    ∃ v', ∀ u, LamAt CT S C Cd Gs O Ps c ws u → VK S.cmap C k u v' CT

/-- **The graph answers the constants of the lambdas with the lowerings of their closures**, on any graph
`G` that answers them as `lamsBy` does. -/
theorem lamOk_lamsBy (hA : LamsAgree CT S C Cd Gs O Ps)
    (hG : ∀ c ps b k, S.lams c = some (ps, b, k) →
      G c = some (deadFill (T c) (lamBy CT S C Cd Gs O Ps c k))) :
    LamOk CT S C Cd Gs G O Ps := by
  intro Θ c e k hl env hTy ws hws fuel v hv
  obtain ⟨ps0, b0, hl0, -⟩ := id hl
  have hat : LamAt CT S C Cd Gs O Ps c ws v := ⟨e, k, env, fuel, .inl ⟨Θ, hl, hTy⟩, hws, hv⟩
  have h : ∃ v', ∀ u, LamAt CT S C Cd Gs O Ps c ws u → VK S.cmap C k u v' CT :=
    hA.one c ps0 b0 k hl0 ws v hat
  exact ⟨hA.has c ps0 b0 k hl0 ws v hat, h.choose, h.choose_spec v hat,
    _, hG c ps0 b0 k hl0, deadFill_ok (by rw [lamBy, dite_eq_left ⟨h, v, hat⟩])⟩

/-- What the graph answers for the constant of a lambda is the lowering of a closure of it. -/
theorem lamBy_some {c : Id} {k : LK} {ws : List Value} {v' : Value}
    (h : lamBy CT S C Cd Gs O Ps c k ws = .Ok v') :
    (∀ v, LamAt CT S C Cd Gs O Ps c ws v → VK S.cmap C k v v' CT) ∧
      ∃ v, LamAt CT S C Cd Gs O Ps c ws v := by
  unfold lamBy at h
  split at h
  · next h1 => cases h; exact ⟨h1.1.choose_spec, h1.2⟩
  · cases h

end Inox.Lowered
